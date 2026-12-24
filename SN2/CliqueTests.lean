import SN2.ChainSlots
import SN2.ProbeAssignment

/-! Complete physical permutation interface for Appendix A.2. -/
open Finset
noncomputable section
namespace SN2.ChainSlots
set_option maxHeartbeats 1400000

/-- All widths and all ascending/descending ties in the normalized list use
the same original basis-test assumption. None of the witness hypotheses is needed. -/
theorem cliqueTests_of_basis {m n : ℕ} {a : Index (Space m n) → ℝ}
    (hm : 4 ≤ m) (hn : m ≤ n) (ha : Antitone a) (ht : BasisTests m n a)
    {c : ℝ} (hc : 0 ≤ c) (k : Index (Space m n)) (hk : k.val=0) :
    CliqueTests a c k m := by
  cases m with
  | zero => omega
  | succ h =>
    let D := Fintype.card (Space (h+1) n)
    let e := h.choose 2
    let r := h+e
    let s := valAt a c
    have hh : 2 ≤ h := by omega
    have hr : (h+1).choose 2 = r := by
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
    have hb : 2*(h+e)+h+1 ≤ D := by
      have H := head_budget hn
      rw [hr] at H
      change 2*r+(h+1) ≤ D at H
      dsimp [r] at H; omega
    have hrev : s (D-1) = c*a k.rev := by
      have t := valAt_fin a c k.rev
      simpa [s,D,Fin.val_rev,hk] using t
    intro w _ _
    let A := univ.filter (fun j : Fin e => w < g s D h j)
    let B := univ.filter (fun i : Fin h => w < s (r-1)-d s D r i)
    have hall : B.Nonempty → A=univ := by
      rintro ⟨i,hi⟩
      have hi' := (mem_filter.mp hi).2
      change w < s (r-1)-s (D-2-(r+i.val)) at hi'
      apply Finset.eq_univ_of_forall
      intro j
      apply Finset.mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      have hlt : h+j.val < r := by have t := j.isLt; dsimp [r]; omega
      have h1 := valAt_anti ha hc (show h+j.val ≤ r-1 by omega) (show r-1 < D by dsimp [r]; omega)
      have h2 := valAt_anti ha hc (show D-2-(r+i.val) ≤ D-2-(h+j.val) by omega)
        (show D-2-(h+j.val) < D by dsimp [r] at hlt; omega)
      exact hi'.trans_le (sub_le_sub h1 h2)
    obtain ⟨T,G',hT,hAA,hBB⟩ := CliqueAssignment.allocate hh A B hall
    refine ⟨T,fun j => (G' j).1.1,fun j => (G' j).1.2,hT,?_,?_,?_⟩
    · intro j hj
      exact hAA j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    · intro i hi
      apply hBB
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simpa only [PVal,Sqr,hr] using hi
    · have H := ProbeAssignment.actual_probe hn G' ht hb hc s (valAt_fin a c)
      rw [← hrev]
      unfold Y Sqr G
      rw [hr]
      dsimp only [ChainSlots.y,ChainSlots.d,ChainSlots.g,Nat.succ_sub_one,VSize,ESize]
      exact H
end SN2.ChainSlots
