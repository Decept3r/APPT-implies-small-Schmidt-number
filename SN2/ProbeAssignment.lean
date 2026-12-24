import SN2.CliqueAssignment
import SN2.Probe
import Mathlib.Logic.Equiv.Fintype
open Finset Matrix
noncomputable section
namespace SN2.ProbeAssignment
set_option maxHeartbeats 1500000
open CliqueAssignment

abbrev Atom (h e : ℕ) := Unit ⊕ (Fin h ⊕ (Fin h ⊕ (Fin h ⊕ (Fin e ⊕ Fin e))))
private abbrev square {h e} (i : Fin h) : Atom h e := .inr (.inl i)
private abbrev hubMinus {h e} (i : Fin h) : Atom h e := .inr (.inr (.inl i))
private abbrev hubPlus {h e} (i : Fin h) : Atom h e := .inr (.inr (.inr (.inl i)))
private abbrev edgeMinus {h e} (j : Fin e) : Atom h e := .inr (.inr (.inr (.inr (.inl j))))
private abbrev edgePlus {h e} (j : Fin e) : Atom h e := .inr (.inr (.inr (.inr (.inr j))))

private def coord {h e : ℕ} (g : Fin e ≃ Edge h) : Atom h e → Fin (h+1) × Fin (h+1)
  | .inl _ => (0,0)
  | .inr (.inl i) => (i.succ,i.succ)
  | .inr (.inr (.inl i)) => (i.succ,0)
  | .inr (.inr (.inr (.inl i))) => (0,i.succ)
  | .inr (.inr (.inr (.inr (.inl j)))) => ((g j).1.2.succ,(g j).1.1.succ)
  | .inr (.inr (.inr (.inr (.inr j)))) => ((g j).1.1.succ,(g j).1.2.succ)

private def decode {h e : ℕ} (g : Fin e ≃ Edge h) (p : Fin (h+1) × Fin (h+1)) : Atom h e :=
  Fin.cases (Fin.cases (.inl ()) hubPlus p.2) (fun i =>
    Fin.cases (hubMinus i) (fun j =>
      if h : i < j then edgePlus (g.symm ⟨(i,j),h⟩)
      else if h' : j < i then edgeMinus (g.symm ⟨(j,i),h'⟩) else square i) p.2) p.1

private theorem coord_bij {h e : ℕ} (g : Fin e ≃ Edge h) : Function.Bijective (coord g) := by
  constructor
  · apply Function.LeftInverse.injective (g := decode g)
    rintro (u|i|i|i|j|j)
    · cases u; rfl
    · simp [decode,coord,square]
    · rfl
    · rfl
    · have hh := (g j).property
      simp [coord,decode,not_lt_of_gt hh,hh,edgeMinus]
    · have hh := (g j).property
      simp [coord,decode,hh,edgePlus]
  · rintro ⟨a,b⟩
    refine ⟨decode g (a,b),?_⟩
    induction a using Fin.cases with
    | zero => induction b using Fin.cases <;> rfl
    | succ i =>
      induction b using Fin.cases with
      | zero => rfl
      | succ j =>
        rcases lt_trichotomy i j with hij|hij|hij
        · simp [decode,hij,edgePlus,coord]
        · subst j; simp [decode,square,coord]
        · simp [decode,hij,not_lt_of_gt hij,edgeMinus,coord]

private def address {h e : ℕ} (D : ℕ) : Atom h e → ℕ
  | .inl _ => D-1
  | .inr (.inl i) => D-2-(h+e+i.val)
  | .inr (.inr (.inl i)) => i.val
  | .inr (.inr (.inr (.inl i))) => D-2-i.val
  | .inr (.inr (.inr (.inr (.inl j)))) => h+j.val
  | .inr (.inr (.inr (.inr (.inr j)))) => D-2-(h+j.val)

private theorem address_lt {h e D : ℕ} (hb : 2*(h+e)+h+1 ≤ D) (j : Atom h e) :
    address D j < D := by
  rcases j with u|i|i|i|j|j <;> simp only [address] <;> omega

private theorem address_inj {h e D : ℕ} (hb : 2*(h+e)+h+1 ≤ D) :
    Function.Injective (address (h:=h) (e:=e) D) := by
  rintro (u|i|i|i|j|j) (v|k|k|k|l|l) he <;> simp [address] at he ⊢ <;>
    first | contradiction | omega

/-- Genuine partial-transpose values on a physical ordered pair in the head. -/
theorem ptPrice_pair {m n : ℕ} (hn : m ≤ n) (z : Fin m → ℝ) (p : Fin m × Fin m) :
    ptPrice hn z (headEmbed hn p) =
      if p.2 < p.1 then -(z p.1*z p.2) else z p.1*z p.2 := by
  rcases p with ⟨i,j⟩
  have inside : (headEmbed hn (i,j)).2.val < m := j.isLt
  have hWeight : headWeight hn z (headEmbed hn (i,j)) = z i*z j := by
    rw [headWeight,dif_pos inside]; rfl
  rw [ptPrice,hWeight]
  rcases lt_trichotomy i j with h|h|h
  · have hn' : headFlip hn (headEmbed hn (i,j)) ≠ headEmbed hn (i,j) :=
      fun e => ((headFlip_fixed hn _).1 e).elim (fun h' => h' inside) (fun h' => (ne_of_lt (show i.val < j.val from h)) h')
    rw [if_neg hn',if_pos (show (headEmbed hn (i,j)).1.val < (headEmbed hn (i,j)).2.val from h),if_neg (not_lt_of_gt h)]
  · subst j
    rw [if_pos ((headFlip_fixed hn _).2 (Or.inr rfl)),if_neg (lt_irrefl i)]
  · have hn' : headFlip hn (headEmbed hn (i,j)) ≠ headEmbed hn (i,j) :=
      fun e => ((headFlip_fixed hn _).1 e).elim (fun h' => h' inside) (fun h' => (ne_of_gt (show j.val < i.val from h)) h')
    rw [if_neg hn',if_neg (show ¬(headEmbed hn (i,j)).1.val < (headEmbed hn (i,j)).2.val from not_lt_of_gt h),if_pos h]

/-- Extending the entire paid head bijection to all actual spectral slots.
Every unassigned coordinate is an authentic zero-price exterior. -/
theorem paid_sum {h e n : ℕ} (hn : h+1 ≤ n) (g : Fin e ≃ Edge h)
    {a : Index (Space (h+1) n) → ℝ} (ha : BasisTests (h+1) n a)
    (hb : 2*(h+e)+h+1 ≤ Fintype.card (Space (h+1) n))
    {c : ℝ} (hc : 0 ≤ c) (s : ℕ → ℝ) (hs : ∀ i, s i.val = c*a i)
    (z : Fin (h+1) → ℝ) :
    0 ≤ ∑ j : Atom h e, s (address (Fintype.card (Space (h+1) n)) j) *
        (if (coord g j).2 < (coord g j).1 then -(z (coord g j).1*z (coord g j).2)
         else z (coord g j).1*z (coord g j).2) := by
  classical
  let D := Fintype.card (Space (h+1) n)
  let q : Atom h e ↪ Fin D := ⟨fun j => ⟨address D j,address_lt hb j⟩,fun _ _ h => address_inj hb (congrArg Fin.val h)⟩
  let r : Atom h e ↪ Space (h+1) n := (⟨coord g,(coord_bij g).injective⟩ : Atom h e ↪ _).trans (headEmbed hn)
  let f := Fintype.equivOfCardEq (Fintype.card_fin D : Fintype.card (Fin D) = Fintype.card (Space (h+1) n))
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (fun j => f (q j)) r
    (f.injective.comp q.injective) r.injective
  let F := f.trans π
  have hk (j) : F (q j) = r j := hπ j
  let v (i : Fin D) := a i * ptPrice hn z (F i)
  have ha' : 0 ≤ ∑ i, v i := basisTests_ptPrice hn ha z F
  have hzero (i : Fin D) (hi : i ∉ univ.map q) : v i = 0 := by
    have hh : ¬(F i).2.val < h+1 := by
      intro hin
      obtain ⟨j,hj⟩ := (coord_bij g).surjective ((F i).1,⟨(F i).2.val,hin⟩)
      have hr : r j = F i := by
        change headEmbed hn (coord g j) = _
        rw [hj]; exact Prod.ext rfl (Fin.ext rfl)
      have eq := F.injective ((hk j).trans hr)
      exact hi (mem_map.mpr ⟨j,mem_univ _,eq⟩)
    have hf := (headFlip_fixed hn (F i)).2 (Or.inl hh)
    unfold v
    rw [ptPrice,if_pos hf,headWeight,dif_neg hh] <;> simp
  have hsum : ∑ j : Atom h e, v (q j) = ∑ i, v i := by
    rw [← sum_map]; exact sum_subset (subset_univ _) (fun i _ hi => hzero i hi)
  have H := mul_nonneg hc ha'
  rw [← hsum,Finset.mul_sum] at H
  apply le_trans H
  apply le_of_eq
  apply sum_congr rfl
  intro j _
  have hh := hs (q j)
  change s (address D j) = c*a (q j) at hh
  rw [hh]; simp only [v,hk,mul_assoc]
  rw [show r j = headEmbed hn (coord g j) from rfl,ptPrice_pair]

/-- Full physical spectral probe at Schmidt coefficients (2,z₁,…,z_h).
Unrestricted choices of the edge permutation are permitted. -/
theorem actual_probe {h e n : ℕ} (hn : h+1 ≤ n) (g : Fin e ≃ Edge h)
    {a : Index (Space (h+1) n) → ℝ} (ha : BasisTests (h+1) n a)
    (hb : 2*(h+e)+h+1 ≤ Fintype.card (Space (h+1) n))
    {c : ℝ} (hc : 0 ≤ c) (s : ℕ → ℝ) (hs : ∀ i, s i.val = c*a i) :
    let D := Fintype.card (Space (h+1) n)
    Probe (s (D-1)) (fun i : Fin h => s i.val-s (D-2-i.val))
      (fun i : Fin h => s (D-2-(h+e+i.val)))
      (fun j : Fin e => s (h+j.val)-s (D-2-(h+j.val)))
      (fun j => (g j).1.1) (fun j => (g j).1.2) := by
  intro D z _
  have H := paid_sum hn g ha hb hc s hs (Fin.cases 2 z)
  have hg (j : Fin e) : (g j).1.1.succ < (g j).1.2.succ := Fin.succ_lt_succ_iff.mpr (g j).2
  have hg' (j : Fin e) : ¬(g j).1.2.succ < (g j).1.1.succ := not_lt_of_gt (hg j)
  simp only [Atom,Fintype.sum_sum_type,coord,address,Fin.cases_zero,Fin.cases_succ,
    Fintype.sum_unique,lt_irrefl,Fin.succ_pos,Fin.not_lt_zero,hg,hg',
    ↓reduceIte] at H
  simp only [← (show D = Fintype.card (Space (h+1) n) from rfl)] at H
  have hcomm (j : Fin e) : z (g j).1.2 * z (g j).1.1 = z (g j).1.1 * z (g j).1.2 := mul_comm _ _
  simp only [hcomm] at H
  simp only [sub_mul,Finset.sum_sub_distrib,pow_two]
  ring_nf at H ⊢
  simp only [sum_sub_distrib,sum_neg_distrib] at H ⊢
  linarith only [H]
end SN2.ProbeAssignment
