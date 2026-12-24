import SN2.PTTests
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic

/-! Cardinalities for the equal-Schmidt-coefficient test. -/
open Finset Matrix
noncomputable section
namespace SN2
set_option maxHeartbeats 1000000
variable {m n : ℕ}

def headEmbed (hm : m ≤ n) : Fin m × Fin m ↪ Space m n where
  toFun p := (p.1,Fin.castLE hm p.2)
  inj' := by
    intro a b h
    exact Prod.ext (congrArg (fun p : Space m n => p.1) h)
      (Fin.ext (congrArg (fun p : Space m n => p.2.val) h))

def minusSlots (m n : ℕ) : Finset (Space m n) :=
  univ.filter fun p => p.2.val < p.1.val

def plusSlots (m n : ℕ) : Finset (Space m n) :=
  univ.filter fun p => p.2.val < m ∧ p.1.val ≤ p.2.val

theorem minusSlots_card (hm : m ≤ n) :
    (minusSlots m n).card = m.choose 2 := by
  let s : Finset (Fin m × Fin m) := (univ ×ˢ univ).filter fun p => p.1 < p.2
  have hs : s.card = m.choose 2 := by
    simpa [s] using (card_product_filter_lt (s := (univ : Finset (Fin m))))
  have hE : minusSlots m n = (s.map (Equiv.prodComm (Fin m) (Fin m)).toEmbedding).map (headEmbed hm) := by
    ext p
    simp only [minusSlots,mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro h
      let q : Fin m := ⟨p.2.val,lt_trans h p.1.isLt⟩
      refine ⟨(p.1,q),⟨(q,p.1),?_,rfl⟩,?_⟩
      · apply mem_filter.mpr
        exact ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,h⟩
      · exact Prod.ext rfl (Fin.ext rfl)
    · rintro ⟨x,⟨y,hy,rfl⟩,rfl⟩
      exact (mem_filter.mp hy).2
  rw [hE,card_map,card_map,hs]

theorem headSlots_card (hm : m ≤ n) :
    (univ.filter fun p : Space m n => p.2.val < m).card = m*m := by
  have hE : (univ.filter fun p : Space m n => p.2.val < m) =
      (univ : Finset (Fin m × Fin m)).map (headEmbed hm) := by
    ext p
    simp only [mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro h
      exact ⟨(p.1,⟨p.2.val,h⟩),Prod.ext rfl (Fin.ext rfl)⟩
    · rintro ⟨x,rfl⟩
      exact x.2.isLt
  rw [hE,card_map,card_univ,Fintype.card_prod,Fintype.card_fin]

theorem minus_plus_disjoint : Disjoint (minusSlots m n) (plusSlots m n) := by
  apply disjoint_left.mpr
  intro p hp hq
  simp only [minusSlots,plusSlots,mem_filter,mem_univ,true_and] at hp hq
  omega

theorem plusSlots_card (hm : m ≤ n) :
    (plusSlots m n).card = m.choose 2 + m := by
  have he : minusSlots m n ∪ plusSlots m n =
      univ.filter fun p : Space m n => p.2.val < m := by
    ext p
    simp only [minusSlots,plusSlots,mem_union,mem_filter,mem_univ,true_and]
    have h := p.1.isLt
    omega
  have hcard := congrArg Finset.card he
  rw [card_union_of_disjoint minus_plus_disjoint,minusSlots_card hm,headSlots_card hm] at hcard
  have hdim : 2*m.choose 2 + m = m*m := by
    rw [Nat.choose_two_right,mul_comm 2]
    rw [Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self m)]
    cases m <;> simp [Nat.mul_succ,Nat.succ_mul] <;> omega
  omega

theorem ptPrice_ones (hm : m ≤ n) (p : Space m n) :
    ptPrice hm (fun _ => 1) p =
      if p ∈ minusSlots m n then -1 else if p ∈ plusSlots m n then 1 else 0 := by
  by_cases h : p.2.val < m
  · rcases lt_trichotomy p.1.val p.2.val with a | a | a
    · have hflip : headFlip hm p ≠ p := by intro e; have hf := (headFlip_fixed hm p).mp e; omega
      simp [ptPrice,headWeight,h,hflip,minusSlots,plusSlots,a,not_lt_of_gt a,a.le]
    · have hflip : headFlip hm p = p := (headFlip_fixed hm p).2 (Or.inr a)
      simp [ptPrice,headWeight,h,hflip,minusSlots,plusSlots,a]
    · have hflip : headFlip hm p ≠ p := by intro e; have hf := (headFlip_fixed hm p).mp e; omega
      simp [ptPrice,headWeight,h,hflip,minusSlots,plusSlots,a,not_lt_of_gt a]
  · have hflip : headFlip hm p = p := (headFlip_fixed hm p).2 (Or.inl h)
    have a : ¬ p.2.val < p.1.val := by have h' := p.1.isLt; omega
    simp [ptPrice,headWeight,h,hflip,minusSlots,plusSlots,a]


/-- Assign two disjoint classes of slots of prescribed sizes; the
unassigned labels are filled by a true bijection. -/
theorem assignTwo {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Nonempty β] (S T : Finset α) (s t : Finset β)
    (hn : Fintype.card α = Fintype.card β) (hs : S.card = s.card)
    (ht : T.card = t.card) (hST : Disjoint S T) (hst : Disjoint s t) :
    ∃ f : α ≃ β, (∀ i, f i ∈ s ↔ i ∈ S) ∧ (∀ i, f i ∈ t ↔ i ∈ T) := by
  classical
  let e : S ≃ s := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hs)
  let g : T ≃ t := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using ht)
  let f₀ (i : α) : β :=
    if h : i ∈ S then e ⟨i,h⟩ else if h' : i ∈ T then g ⟨i,h'⟩ else Classical.arbitrary β
  have hS (i : α) (h : i ∈ S) : f₀ i = e ⟨i,h⟩ := by simp [f₀,h]
  have hT (i : α) (h : i ∈ T) : f₀ i = g ⟨i,h⟩ := by
    have hn : i ∉ S := fun h' => (disjoint_left.mp hST) h' h
    simp [f₀,hn,h]
  have hInj : Set.InjOn f₀ (↑(S ∪ T) : Set α) := by
    intro i hi j hj hij
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · rw [hS i hi,hS j hj] at hij
      exact congrArg Subtype.val (e.injective (Subtype.ext hij))
    · rw [hS i hi,hT j hj] at hij
      exact False.elim ((disjoint_left.mp hst) (e ⟨i,hi⟩).property (by rw [hij]; exact (g ⟨j,hj⟩).property))
    · rw [hT i hi,hS j hj] at hij
      exact False.elim ((disjoint_left.mp hst.symm) (g ⟨i,hi⟩).property (by rw [hij]; exact (e ⟨j,hj⟩).property))
    · rw [hT i hi,hT j hj] at hij
      exact congrArg Subtype.val (g.injective (Subtype.ext hij))
  obtain ⟨F,hF⟩ := exists_equiv_extend_of_card_eq (t := (univ : Finset β))
    (s := S ∪ T) (f := f₀) (by simpa using hn) (subset_univ _) hInj
  let f : α ≃ β := F.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x))
  have fe (i : α) (h : i ∈ S) : f i = e ⟨i,h⟩ := (hF i (mem_union_left T h)).trans (hS i h)
  have fg (i : α) (h : i ∈ T) : f i = g ⟨i,h⟩ := (hF i (mem_union_right S h)).trans (hT i h)
  refine ⟨f,?_,?_⟩
  · intro i
    constructor
    · intro h
      let j := e.symm (⟨f i,h⟩ : s)
      have hj := fe j.val j.property
      have heq : f j.val = f i := hj.trans (congrArg Subtype.val (e.apply_symm_apply _))
      exact (f.injective heq) ▸ j.property
    · intro h
      rw [fe i h]
      exact (e ⟨i,h⟩).property
  · intro i
    constructor
    · intro h
      let j := g.symm (⟨f i,h⟩ : t)
      have hj := fg j.val j.property
      have heq : f j.val = f i := hj.trans (congrArg Subtype.val (g.apply_symm_apply _))
      exact (f.injective heq) ▸ j.property
    · intro h
      rw [fg i h]
      exact (g ⟨i,h⟩).property

/-- The true equal-coefficient APPT test for any selected disjoint sets
of spectral indices of cardinalities binomial(m,2) and binomial(m,2)+m. -/
theorem balanced_slots {a : Index (Space m n) → ℝ} (hm : m ≤ n) (hm0 : 0 < m)
    (h : BasisTests m n a) (S T : Finset (Index (Space m n))) (hST : Disjoint S T)
    (hs : S.card = m.choose 2) (ht : T.card = m.choose 2 + m) :
    ∑ i ∈ S, a i ≤ ∑ i ∈ T, a i := by
  letI : Nonempty (Space m n) := ⟨(⟨0,hm0⟩,⟨0,hm0.trans_le hm⟩)⟩
  obtain ⟨f,hS,hT⟩ := assignTwo S T (minusSlots m n) (plusSlots m n)
    (Fintype.card_fin _) (hs.trans (minusSlots_card hm).symm)
    (ht.trans (plusSlots_card hm).symm) hST minus_plus_disjoint
  have hb := basisTests_ptPrice hm h (fun _ => 1) f
  simp_rw [ptPrice_ones hm,hS,hT] at hb
  have hEq (i : Index (Space m n)) :
      a i * (if i ∈ S then -1 else if i ∈ T then 1 else 0) =
        (if i ∈ T then a i else 0) - (if i ∈ S then a i else 0) := by
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T
    · exact False.elim ((disjoint_left.mp hST) h1 h2)
    all_goals simp [h1,h2]
  simp_rw [hEq] at hb
  rw [sum_sub_distrib,← sum_filter,← sum_filter] at hb
  have hfilter (R : Finset (Index (Space m n))) : (univ.filter (fun i => i ∈ R)) = R := by
    ext i
    simp
  rw [hfilter,hfilter] at hb
  linarith


/-- The two specific spectral blocks used in the flat Schmidt test. -/
def topBlock (m n : ℕ) : Finset (Index (Space m n)) :=
  univ.filter fun i => i.val < m.choose 2

def bottomBlock (m n : ℕ) : Finset (Index (Space m n)) :=
  univ.filter fun i => Fintype.card (Space m n) - (m.choose 2 + m) ≤ i.val

theorem head_budget (hm : m ≤ n) :
    2*m.choose 2 + m ≤ Fintype.card (Space m n) := by
  have hdim : 2*m.choose 2 + m = m*m := by
    rw [Nat.choose_two_right,mul_comm 2]
    rw [Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self m)]
    cases m <;> simp [Nat.mul_succ,Nat.succ_mul] <;> omega
  rw [hdim,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul_left m hm

theorem topBlock_card (hm : m ≤ n) : (topBlock m n).card = m.choose 2 := by
  have hh := head_budget hm
  rw [topBlock,Fin.card_filter_val_lt,min_eq_right (by omega)]

theorem bottomBlock_card (hm : m ≤ n) : (bottomBlock m n).card = m.choose 2 + m := by
  let D := Fintype.card (Space m n)
  let p := m.choose 2 + m
  have hh := head_budget hm
  have hP : p ≤ D := by dsimp [p,D]; omega
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin D)))
    (fun i => i.val < D-p)
  rw [Fin.card_filter_val_lt,min_eq_right (Nat.sub_le _ _),card_univ,Fintype.card_fin] at h
  have e : (univ.filter fun i : Fin D => ¬ i.val < D-p) = bottomBlock m n := by
    ext i
    simp [bottomBlock,D,p]
  rw [e] at h
  omega

theorem top_bottom_disjoint (hm : m ≤ n) : Disjoint (topBlock m n) (bottomBlock m n) := by
  apply disjoint_left.mpr
  intro i hi hj
  simp only [topBlock,bottomBlock,mem_filter,mem_univ,true_and] at hi hj
  have h := head_budget hm
  omega

theorem balanced_sorted {a : Index (Space m n) → ℝ} (hm : m ≤ n) (hm0 : 0 < m)
    (h : BasisTests m n a) :
    ∑ i ∈ topBlock m n, a i ≤ ∑ i ∈ bottomBlock m n, a i :=
  balanced_slots hm hm0 h _ _ (top_bottom_disjoint hm) (topBlock_card hm) (bottomBlock_card hm)

/-- A nonzero descending nonnegative spectrum passing the flat test admits
the normalization at the pivot used in Appendix A. The upper eigenvalue
of the central band obeys exactly the required uniform width bound. -/
theorem flat_normalization {a : Index (Space m n) → ℝ} (hm : 4 ≤ m) (hn : m ≤ n)
    (ha : Antitone a) (h0 : ∀ i, 0 ≤ a i) (hpos : ∃ i, 0 < a i)
    (h : BasisTests m n a) :
    ∃ (i j : Index (Space m n)) (c : ℝ),
      i.val = m.choose 2 - 1 ∧
      j.val = Fintype.card (Space m n) - (m.choose 2 + m) ∧
      0 < c ∧ c*a j = 1 ∧ 1 ≤ c*a i ∧
      ((m:ℝ)-1)*(c*a i-1) ≤ 2 := by
  let D := Fintype.card (Space m n)
  let p := m.choose 2
  have hP : 0 < p := Nat.choose_pos (by omega)
  have H : 2*p+m ≤ D := head_budget hn
  let i : Index (Space m n) := ⟨p-1,by omega⟩
  let j : Index (Space m n) := ⟨D-(p+m),by omega⟩
  have hS : ∀ k ∈ topBlock m n, a i ≤ a k := by
    intro k hk
    have hk' : k.val < p := (mem_filter.mp hk).2
    exact ha (show k ≤ i by change k.val ≤ p-1; omega)
  have hT : ∀ k ∈ bottomBlock m n, a k ≤ a j := by
    intro k hk
    have hk' : D-(p+m) ≤ k.val := (mem_filter.mp hk).2
    exact ha (show j ≤ k by exact hk')
  have hS' := sum_le_sum (s := topBlock m n) hS
  have hT' := sum_le_sum (s := bottomBlock m n) hT
  rw [sum_const,nsmul_eq_mul,topBlock_card hn] at hS'
  rw [sum_const,nsmul_eq_mul,bottomBlock_card hn] at hT'
  have hbound : (p:ℝ)*a i ≤ ((p:ℝ)+m)*a j := by
    have hb := balanced_sorted hn (by omega) h
    exact hS'.trans (hb.trans (by simpa only [Nat.cast_add] using hT'))
  have hj : 0 < a j := by
    obtain ⟨k,hk⟩ := hpos
    let k0 : Index (Space m n) := ⟨0,by omega⟩
    have hm0 : k0 ∈ topBlock m n := by simp [topBlock,k0,hP,p]
    have hv : 0 < a k0 := hk.trans_le (ha (show k0 ≤ k by exact Nat.zero_le _))
    have hsum : 0 < ∑ t ∈ topBlock m n, a t :=
      hv.trans_le (single_le_sum (fun t _ => h0 t) hm0)
    have hw := hsum.trans_le ((balanced_sorted hn (by omega) h).trans hT')
    have hq : 0 < ((p+m:ℕ):ℝ) := by positivity
    exact pos_of_mul_pos_right hw hq.le
  let c := (a j)⁻¹
  have hc : 0 < c := inv_pos.mpr hj
  have hj1 : c*a j = 1 := inv_mul_cancel₀ hj.ne'
  have hjtop : 1 ≤ c*a i := by
    have hji : a j ≤ a i := ha (show i ≤ j by change p-1 ≤ D-(p+m); omega)
    linarith only [mul_le_mul_of_nonneg_left hji hc.le,hj1]
  have hpEq : 2*(p:ℝ) = (m:ℝ)*((m:ℝ)-1) := by
    have e : p*2 = m*(m-1) := by
      dsimp [p]
      rw [Nat.choose_two_right,Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self m)]
    have e' := congrArg (fun t : ℕ => (t:ℝ)) e
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at e'
    linarith only [e']
  have hscaled := mul_le_mul_of_nonneg_left hbound hc.le
  have hwidth : ((m:ℝ)-1)*(c*a i-1) ≤ 2 := by
    have hf : (m:ℝ)*((m:ℝ)-1)*(c*a i-1) ≤ 2*(m:ℝ) := by
      nlinarith only [hscaled, congrArg (fun t => ((p:ℝ)+m)*t) hj1,
        hpEq,congrArg (fun t => t*(c*a i)) hpEq]
    have hh : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    apply le_of_mul_le_mul_left _ hh
    linarith only [hf]
  exact ⟨i,j,c,rfl,rfl,hc,hj1,hjtop,hwidth⟩

end SN2
