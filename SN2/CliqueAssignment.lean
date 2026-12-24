import SN2.SlotCounts
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fintype

/-! Small-clique allocation of all exceptional edge slots in Appendix A.2. -/
open Finset
noncomputable section
namespace SN2.CliqueAssignment
set_option maxHeartbeats 1400000

abbrev Edge (h : ℕ) := {p : Fin h × Fin h // p.1 < p.2}

theorem edge_card (h : ℕ) : Fintype.card (Edge h) = h.choose 2 := by
  rw [Fintype.card_subtype]
  simpa using (Fintype.card_product_filter_lt (α := Fin h))

private def edgeInc {k h : ℕ} (hk : k ≤ h) : Edge k ↪ Edge h where
  toFun x := ⟨(Fin.castLE hk x.1.1,Fin.castLE hk x.1.2),x.2⟩
  inj' := by
    intro a b e
    apply Subtype.ext
    exact Prod.ext (Fin.ext (congrArg (fun z : Edge h => z.1.1.val) e))
      (Fin.ext (congrArg (fun z : Edge h => z.1.2.val) e))

/-- Any requested active edge subset can be put in a true k-clique. If a
square slot needs boosting then all edges must be active, allowing every vertex. -/
theorem allocate {h : ℕ} (hh : 2 ≤ h) (A : Finset (Fin (h.choose 2)))
    (B : Finset (Fin h)) (hall : B.Nonempty → A = univ) :
    ∃ (s : Finset (Fin h)) (e : Fin (h.choose 2) ≃ Edge h),
      ((s.card : ℝ)-2)^2 ≤ 2*(A.card : ℝ) ∧
      (∀ j ∈ A, (e j).1.1 ∈ s ∧ (e j).1.2 ∈ s) ∧ B ⊆ s := by
  classical
  have htot : A.card ≤ h.choose 2 := by simpa using card_le_univ A
  let ex : ∃ t : ℕ, 2 ≤ t ∧ A.card ≤ t.choose 2 := ⟨h,hh,htot⟩
  let k := Nat.find ex
  have hk : 2 ≤ k ∧ A.card ≤ k.choose 2 := Nat.find_spec ex
  have kh : k ≤ h := Nat.find_min' ex ⟨hh,htot⟩
  have bound : ((k:ℝ)-2)^2 ≤ 2*(A.card : ℝ) := by
    by_cases hk2 : k=2
    · simp [hk2]
    have hk3 : 3 ≤ k := by omega
    have hp : (k-1).choose 2 < A.card := by
      have z := Nat.find_min ex (show k-1 < k by omega)
      omega
    have he : (k-1).choose 2 * 2 = (k-1)*(k-1-1) := by
      rw [Nat.choose_two_right,Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self _)]
    have hR := congrArg (fun n : ℕ => (n : ℝ)) he
    push_cast [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub (by omega : 1 ≤ k-1)] at hR
    have hpR : (((k-1).choose 2 : ℕ) : ℝ) < A.card := by exact_mod_cast hp
    have hkR : (3:ℝ) ≤ k := by exact_mod_cast hk3
    nlinarith
  let s := univ.filter fun i : Fin h => i.val < k
  have hc : s.card = k := by simpa [s,Fin.card_filter_val_lt,min_eq_left kh]
  let edges := (univ : Finset (Edge k)).map (edgeInc kh)
  have ec : edges.card = k.choose 2 := by simp [edges,edge_card]
  obtain ⟨chosen,hsub,ceq⟩ := exists_subset_card_eq (s:=edges) (n:=A.card) (ec ▸ hk.2)
  haveI : Nonempty (Edge h) := ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by change 0 < 1; omega⟩⟩
  obtain ⟨e,he,_⟩ := SN2.assignTwo A ∅ chosen ∅
    (by simp [edge_card]) ceq.symm (by simp) (by simp) (by simp)
  refine ⟨s,e,hc ▸ bound,?_,?_⟩
  · intro j hj
    obtain ⟨b,_,hb⟩ := mem_map.mp (hsub ((he j).2 hj))
    rw [← hb]
    exact ⟨mem_filter.mpr ⟨mem_univ _,b.1.1.isLt⟩,mem_filter.mpr ⟨mem_univ _,b.1.2.isLt⟩⟩
  · intro i hi
    have ha := hall ⟨i,hi⟩
    have ah : A.card = h.choose 2 := by simp [ha]
    have eq : k=h := by
      by_contra hn
      have hlt : k<h := by omega
      have hmono : (k+1).choose 2 ≤ h.choose 2 := Nat.choose_le_choose 2 hlt
      have hid : (k+1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ _ _
      simp only [Nat.choose_one_right] at hid
      omega
    exact mem_filter.mpr ⟨mem_univ _,by have := i.isLt; omega⟩
end SN2.CliqueAssignment
