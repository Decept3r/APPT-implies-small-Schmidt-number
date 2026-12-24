import SN2.SlotCounts
import SN2.Spectral
import Mathlib.Algebra.BigOperators.Intervals

/-! Concrete nested-interval slots from a descending, normalized spectrum.
The last spectral value is reserved for the distinguished witness direction. -/
open Finset
noncomputable section
namespace SN2.ChainSlots
set_option maxHeartbeats 900000

def valAt {D : ℕ} (a : Fin D → ℝ) (c : ℝ) (j : ℕ) : ℝ :=
  if hj : j < D then c * a ⟨j,hj⟩ else 0

@[simp] theorem valAt_fin {D : ℕ} (a : Fin D → ℝ) (c : ℝ) (j : Fin D) :
    valAt a c j.val = c * a j := by simp [valAt,j.isLt]

theorem valAt_anti {D : ℕ} {a : Fin D → ℝ} {c : ℝ} (ha : Antitone a) (hc : 0 ≤ c)
    {i j : ℕ} (hij : i ≤ j) (hj : j < D) : valAt a c j ≤ valAt a c i := by
  have hi := lt_of_le_of_lt hij hj
  simp only [valAt,dite_eq_left hj,dite_eq_left hi]
  exact mul_le_mul_of_nonneg_left (ha (show (⟨i,hi⟩ : Fin D) ≤ ⟨j,hj⟩ from hij)) hc

def y (s : ℕ → ℝ) (D : ℕ) {h : ℕ} (i : Fin h) := s i.val - s (D-2-i.val)
def g (s : ℕ → ℝ) (D h : ℕ) {e : ℕ} (j : Fin e) := s (h+j.val) - s (D-2-(h+j.val))
def d (s : ℕ → ℝ) (D r : ℕ) {h : ℕ} (i : Fin h) := s (D-2-(r+i.val))

abbrev Labels (h e : ℕ) := (Fin h ⊕ Fin e) ⊕ Fin h

def slot {h e : ℕ} : Labels h e → ℕ :=
  Sum.elim (Sum.elim Fin.val (fun j => h+j.val)) (fun i => (h+e)+i.val)

theorem slot_lt {h e : ℕ} (j : Labels h e) : slot j < (h+e)+h := by
  rcases j with (i|j)|i
  · simp only [slot,Sum.elim_inl]; omega
  · simp only [slot,Sum.elim_inl,Sum.elim_inr]; omega
  · simp only [slot,Sum.elim_inr]; omega

theorem sum_slots {h e : ℕ} (f : ℕ → ℝ) :
    (∑ j : Labels h e, f (slot j)) = ∑ t ∈ range ((h+e)+h), f t := by
  simp only [Labels,Fintype.sum_sum_type,slot,Sum.elim_inl,Sum.elim_inr]
  rw [sum_range_add, sum_range_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (Fin.sum_univ_eq_sum_range f h)
    (Fin.sum_univ_eq_sum_range (fun x => f (h+x)) e))
    (Fin.sum_univ_eq_sum_range (fun x => f (h+e+x)) h)

theorem tail_sum {D : ℕ} (k : Fin D) (hk : k.val=0) (s : ℕ → ℝ) :
    (∑ i : Tail k, s i.val.rev.val) = ∑ i ∈ range (D-1), s i := by
  let F : Tail k ≃ Fin (D-1) := {
    toFun := fun i => ⟨i.val.rev.val,by
      have hi : i.val.val ≠ 0 := fun h => i.property (Fin.ext (h.trans hk.symm))
      simp only [Fin.val_rev]; omega⟩
    invFun := fun i => ⟨(⟨i.val,by omega⟩ : Fin D).rev,by
      intro e
      have he := congrArg Fin.val e
      simp only [Fin.val_rev] at he
      omega⟩
    left_inv := by intro i; apply Subtype.ext; apply Fin.ext; simp [Fin.val_rev]; omega
    right_inv := by intro i; apply Fin.ext; simp }
  calc
    _ = ∑ i : Fin (D-1), s i.val := F.sum_comp (fun i => s i.val)
    _ = _ := Fin.sum_univ_eq_sum_range _ _

/-- The central part contributes exactly zero. Counts all genuine copies,
also when the sorted list has equal entries. -/
theorem range_cover {D h e : ℕ} {s : ℕ → ℝ} (hh : 0 < h)
    (hD : 2*(h+e)+h+1 ≤ D)
    (hs : ∀ {i j : ℕ}, i ≤ j → j < D → s j ≤ s i)
    (h1 : s (D-((h+e)+h+1))=1)
    (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hz : ∀ t, 1 ≤ t → t ≤ s (h+e-1) → f t=0) :
    (∑ j ∈ range (D-1), f (s j)) ≤ ∑ t ∈ range ((h+e)+h),
      (f (s (D-2-t)) + f (s (min t (h+e-1)))) := by
  let r := h+e
  let L := r+h
  let M := D-1-L-r
  have ht : (r+M)+L=D-1 := by dsimp [r,M,L]; omega
  have hc : (∑ j ∈ range M, f (s (r+j))) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    apply hz
    · rw [← h1]
      apply hs <;> dsimp [r,M,L] at * <;> omega
    · apply hs <;> dsimp [r,M,L] at * <;> omega
  have hr : (∑ j ∈ range L, f (s ((r+M)+j))) = ∑ j ∈ range L, f (s (D-2-j)) := by
    rw [← sum_range_reflect (fun j => f (s ((r+M)+j))) L]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    congr 2
    dsimp [r,L,M] at *
    omega
  have hx : (∑ j ∈ range r, f (s j)) ≤ ∑ j ∈ range L, f (s (min j (r-1))) := by
    calc
      _ = ∑ j ∈ range r, f (s (min j (r-1))) := by
        apply sum_congr rfl
        intro j hj
        rw [min_eq_left (by have h := mem_range.mp hj; omega)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by dsimp [L]; omega))
        (fun _ _ _ => hf _)
  change _ ≤ ∑ t ∈ range L, (f (s (D-2-t)) + f (s (min t (r-1))))
  rw [sum_add_distrib, ← ht, sum_range_add, sum_range_add, hc,add_zero,hr]
  linarith

/-- Zero-based Appendix A endpoints in their true multiplicities. -/
def ofNormalized {D h e : ℕ} (a : Fin D → ℝ) (c : ℝ) (k : Fin D)
    (hk : k.val=0) (hh : 0<h) (hD : 2*(h+e)+h+1 ≤ D)
    (ha : Antitone a) (hc : 0≤c)
    (h1 : valAt a c (D-((h+e)+h+1))=1) :
    Chain (valAt a c (h+e-1)) (fun i : Tail k => c*a i.val.rev)
      (Sum.elim (Sum.elim (y (valAt a c) D) (g (valAt a c) D h))
        (fun i : Fin h => valAt a c (h+e-1) - d (valAt a c) D (h+e) i)
        : Labels h e → ℝ) := by
  let s := valAt a c
  have hs : ∀ {i j : ℕ}, i ≤ j → j < D → s j ≤ s i := fun h₁ h₂ => valAt_anti ha hc h₁ h₂
  refine ⟨fun j => s (D-2-slot j), fun j => s (min (slot j) (h+e-1)), ?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [←h1]; exact hs (by have hj := slot_lt j; omega) (by omega)
  · intro j; exact hs (min_le_right _ _) (by omega)
  · intro j
    rcases j with (i|j)|i
    · simp only [slot,Sum.elim_inl,y]; rw [min_eq_left (by omega)]
    · simp only [slot,Sum.elim_inl,Sum.elim_inr,g]; rw [min_eq_left (by omega)]
    · simp only [slot,Sum.elim_inr,d]; rw [min_eq_right (by omega)]
  · intro i j
    rcases le_total (slot i) (slot j) with hij|hij
    · exact Or.inl ⟨hs (by omega) (by omega),hs (min_le_min_right _ hij) (by omega)⟩
    · exact Or.inr ⟨hs (by omega) (by omega),hs (min_le_min_right _ hij) (by omega)⟩
  · intro f hf hz
    calc
      _ = ∑ i : Tail k, f (s i.val.rev.val) := by
        apply sum_congr rfl
        intro i _
        exact congrArg f (valAt_fin a c i.val.rev).symm
      _ = _ := tail_sum k hk (fun j => f (s j))
      _ ≤ _ := range_cover hh hD hs h1 f hf hz
      _ = _ := (sum_slots (fun t => f (s (D-2-t)) + f (s (min t (h+e-1))))).symm

def last (s : ℕ → ℝ) (D h : ℕ) := s (h-1) - s (D-2-(h-1))

theorem split_count {m : ℕ} (hm : 0 < m) :
    m.choose 2 = (m-1)+(m-1).choose 2 := by
  cases m with
  | zero => omega
  | succ k => simpa only [Nat.succ_sub_one,Nat.choose_one_right] using Nat.choose_succ_succ k 1

abbrev VSize (m : ℕ) := m-1
abbrev ESize (m : ℕ) := (m-1).choose 2
abbrev DSize (m n : ℕ) := Fintype.card (Space m n)
abbrev PVal {D : ℕ} (a : Fin D → ℝ) (c : ℝ) (m : ℕ) := valAt a c (m.choose 2-1)
abbrev Y {D : ℕ} (a : Fin D → ℝ) (c : ℝ) (m : ℕ) : Fin (VSize m) → ℝ := y (valAt a c) D
abbrev G {D : ℕ} (a : Fin D → ℝ) (c : ℝ) (m : ℕ) : Fin (ESize m) → ℝ := g (valAt a c) D (m-1)
abbrev Sqr {D : ℕ} (a : Fin D → ℝ) (c : ℝ) (m : ℕ) : Fin (VSize m) → ℝ := d (valAt a c) D (m.choose 2)
abbrev LastVal {D : ℕ} (a : Fin D → ℝ) (c : ℝ) (m : ℕ) := last (valAt a c) D (m-1)

/-- All of Lemma 16's normalized state data except the width-dependent
permutation of genuine partial-transpose prices. In particular the nested
cover, endpoint multiplicities, and all monotonicity guards are proved. -/
structure Frame {D : ℕ} (a : Fin D → ℝ) (c : ℝ) (k : Fin D) (m : ℕ) where
  unitPivot : valAt a c (D-(m.choose 2+m)) = 1
  bottom : ∀ i : Tail k, c*a k.rev ≤ c*a i.val.rev
  pivot : 1 ≤ PVal a c m
  uniform : ((m:ℝ)-1)*(PVal a c m-1) ≤ 2
  square : ∀ i, Sqr a c m i ≤ 1
  gaps : ∀ j, 0 ≤ G a c m j
  nested : Chain (PVal a c m) (fun i : Tail k => c*a i.val.rev)
    (Sum.elim (Sum.elim (Y a c m) (G a c m)) (fun i => PVal a c m-Sqr a c m i))
  head : ∀ i, LastVal a c m ≤ Y a c m i
  tail : ∀ j, G a c m j ≤ LastVal a c m
  rest : ∀ i, PVal a c m-Sqr a c m i ≤ LastVal a c m
  base : PVal a c m-1 ≤ LastVal a c m

theorem ofBasisTests {m n : ℕ} {a : Index (Space m n) → ℝ}
    (hm : 4 ≤ m) (hn : m ≤ n)
    (ha : Antitone a) (h0 : ∀ i, 0 ≤ a i) (hp : ∃ i, 0 < a i)
    (hb : BasisTests m n a) (k : Index (Space m n)) (hk : k.val=0) :
    ∃ c : ℝ, 0<c ∧ Nonempty (Frame a c k m) := by
  obtain ⟨i,j,c,hi,hj,hc,hj1,hi1,hwidth⟩ := flat_normalization hm hn ha h0 hp hb
  let D := DSize m n
  let h := m-1
  let e := h.choose 2
  let r := m.choose 2
  let s := valAt a c
  have heq : r=h+e := split_count (by omega)
  have hD : 2*r+m ≤ D := head_budget hn
  have hhm : h+1=m := by dsimp [h]; omega
  have hh : 0<h := by omega
  have H : 2*(h+e)+h+1 ≤ D := by omega
  have hj' : s (D-(r+m))=1 := by
    change valAt a c _ = 1
    rw [←hj]
    exact (valAt_fin a c j).trans hj1
  have hi' : s (r-1)=c*a i := by
    change valAt a c _ = _
    rw [←hi]
    exact valAt_fin a c i
  have hs : ∀ {i j : ℕ}, i ≤ j → j < D → s j ≤ s i := fun h₁ h₂ => valAt_anti ha hc.le h₁ h₂
  refine ⟨c,hc,⟨⟨hj',?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro t
    apply mul_le_mul_of_nonneg_left (ha ?_) hc.le
    change t.val.rev.val ≤ k.rev.val
    simp only [Fin.val_rev,hk]; omega
  · change 1 ≤ s (r-1); rwa [hi']
  · change ((m:ℝ)-1)*(s (r-1)-1) ≤ 2; rwa [hi']
  · intro t
    change s (D-2-(r+t.val)) ≤ 1
    rw [←hj']; have ht : t.val < h := t.isLt
    exact hs (by omega) (by omega)
  · intro t
    change 0 ≤ s (h+t.val)-s (D-2-(h+t.val))
    have ht : t.val < e := t.isLt
    exact sub_nonneg.mpr (hs (by omega) (by omega))
  · have hv : D-(h+e+h+1) = D-(r+m) := by omega
    have C := ofNormalized a c k hk hh H ha hc.le (hv ▸ hj' : s (D-(h+e+h+1))=1)
    rw [←heq] at C
    exact C
  · intro t
    change s (h-1)-s (D-2-(h-1)) ≤ s t.val - s (D-2-t.val)
    have ht : t.val < h := t.isLt
    exact sub_le_sub (hs (by omega) (by omega)) (hs (by omega) (by omega))
  · intro t
    change s (h+t.val)-s (D-2-(h+t.val)) ≤ s (h-1)-s (D-2-(h-1))
    have ht : t.val < e := t.isLt
    exact sub_le_sub (hs (by omega) (by omega)) (hs (by omega) (by omega))
  · intro t
    change s (r-1)-s (D-2-(r+t.val)) ≤ s (h-1)-s (D-2-(h-1))
    have ht : t.val < h := t.isLt
    exact sub_le_sub (hs (by omega) (by omega)) (hs (by omega) (by omega))
  · change s (r-1)-1 ≤ s (h-1)-s (D-2-(h-1))
    rw [←hj']
    exact sub_le_sub (hs (by omega) (by omega)) (hs (by omega) (by omega))

/-- The remaining input is exactly the APPT price assignment plus clique
selection, with all spectral arguments fixed canonically. -/
def CliqueTests {D : ℕ} (a : Fin D → ℝ) (c : ℝ) (k : Fin D) (m : ℕ) : Prop :=
  ∀ w : ℝ, PVal a c m-1 ≤ w → w ≤ LastVal a c m →
    ∃ (s : Finset (Fin (VSize m))) (l b : Fin (ESize m) → Fin (VSize m)),
      ((s.card : ℝ)-2)^2 ≤ 2*((univ.filter fun j => w < G a c m j).card : ℝ) ∧
      (∀ j, w < G a c m j → l j ∈ s ∧ b j ∈ s) ∧
      (∀ i, w < PVal a c m-Sqr a c m i → i ∈ s) ∧
      Probe (c*a k.rev) (Y a c m) (Sqr a c m) (G a c m) l b

def Frame.toStateData {D : ℕ} {a : Fin D → ℝ} {c : ℝ} {k : Fin D} {m : ℕ}
    (F : Frame a c k m) (hm : 1 ≤ m) (H : CliqueTests a c k m) :
    StateData (Fin (VSize m)) (Fin (ESize m)) m (c*a k.rev)
      (fun i : Tail k => c*a i.val.rev) where
  p := PVal a c m
  y := Y a c m
  d := Sqr a c m
  g := G a c m
  dim := by simp [VSize,Nat.cast_sub hm]
  bottom := F.bottom
  pivot := F.pivot
  uniform := F.uniform
  square := F.square
  gaps := F.gaps
  nested := F.nested
  last := LastVal a c m
  head := F.head
  tail := F.tail
  rest := F.rest
  base := F.base
  tests := H

end SN2.ChainSlots
