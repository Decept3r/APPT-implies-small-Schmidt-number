import SN2.GeneralSix
import SN2.Cor9Original

/-! Corollaries 7--9, with the original witness's Gårding-cone
premise supplied entirely by its k-block positivity. -/
open Matrix Finset
noncomputable section
namespace SN2.Weighted
variable {m n k : ℕ}

/-- Corollary 7, strengthened to deletion of any admissible subset of slots,
not only the initial segment of largest eigenvalues. -/
theorem cor7_verified {W : Op m n} (hw : W.IsHermitian) (hb : BlockPos k W)
    (t : Finset (Index (Space m n))) (ht : 2+t.card < (k+2).choose 2) :
    Real.sqrt (∑ i ∈ univ \ t, hw.eigenvalues₀ i * hw.eigenvalues₀ i) ≤
      ∑ i ∈ univ \ t, hw.eigenvalues₀ i :=
  cor7_remaining (subset_univ t) (fun _ hj => theorem6 hw hb (lt_of_le_of_lt hj ht))

/-- Corollary 8 in homogeneous form, including trace zero.
Here (k+2 choose 2)−2 is the paper's q. -/
theorem cor8_verified (hk : 2≤k) {W : Op m n} (hw : W.IsHermitian) (hb : BlockPos k W)
    {a : ℝ} (ha : 0≤a) (hc : (((k+2).choose 2 - 2 : ℕ):ℝ)*a ≤ W.trace.re) :
    2*(((k+2).choose 2 - 2 : ℕ):ℝ)*cappedCharge hw.eigenvalues₀ a ≤
      W.trace.re*(W.trace.re-(((k+2).choose 2 - 2 : ℕ):ℝ)*a) := by
  have h6 : 6 ≤ (k+2).choose 2 := by
    have e := Nat.choose_le_choose 2 (show 4≤k+2 by omega)
    norm_num at e; exact e
  let d := (k+2).choose 2 - 6
  have hd : d+5 < (k+2).choose 2 := by dsimp [d]; omega
  have ec : (d:ℝ)+4=(((k+2).choose 2 - 2 : ℕ):ℝ) := by
    exact_mod_cast (show d+4=(k+2).choose 2-2 by dsimp [d]; omega)
  have h := cor8_homogeneous (x:=hw.eigenvalues₀) d (fun _ hj => theorem6 hw hb (hj.trans_lt hd)) ha
  rw [ec,←trace_eigen hw] at h
  exact h hc

/-- Corollary 9 for the least original eigenvalue and the original positive
prices, without changing the signs or number of other eigenvalues. -/
theorem cor9_verified (hk : 1≤k) (hm : k<m) (hn : k<n)
    {W : Op m n} (hw : W.IsHermitian) (hb : BlockPos k W)
    (j : Index (Space m n)) (hmin : ∀ i, i ≤ j) :
    (((k+2).choose 2-1:ℕ):ℝ)*|hw.eigenvalues₀ j| ≤
      ∑ i ∈ univ.filter (fun i => 0<hw.eigenvalues₀ i), min (hw.eigenvalues₀ i) |hw.eigenvalues₀ j| :=
  cor9_of_theorem6 hk hm hn hw hb (fun hv hp => theorem6_gamma hv hp) j hmin
end SN2.Weighted
#print axioms SN2.Weighted.cor7_verified
#print axioms SN2.Weighted.cor8_verified
#print axioms SN2.Weighted.cor9_verified
