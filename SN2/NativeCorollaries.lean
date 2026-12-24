import SN2.GeneralSixBounds
import SN2.CorollarySpectra
import SN2.Cor9Original

/-! Corollaries 7–9 for genuine witnesses. Theorem 6 is no longer an
assumption: its all-orders native proof supplies the Gårding cone. -/
open Matrix Finset
noncomputable section
namespace SN2.Weighted
variable {m n k : ℕ}

/-- Corollary 7: q is the number of removed leading spectral indices
(so the paper's one-based j is q+1). -/
theorem cor7_tail_verified (hk : 1≤k) (hm : k<m) (hn : k<n)
    {W : Op m n} (hw : W.IsHermitian) (hb : BlockPos k W)
    (q : ℕ) (hq : q+2 ≤ (k+2).choose 2-1) :
    Real.sqrt (∑ i ∈ univ.filter (fun i : Index (Space m n) => q ≤ i.val),
      hw.eigenvalues₀ i*hw.eigenvalues₀ i) ≤
      ∑ i ∈ univ.filter (fun i : Index (Space m n) => q ≤ i.val), hw.eigenvalues₀ i := by
  have hd : (k+2).choose 2-1 ≤ Fintype.card (Space m n) := by
    simpa [Space] using (orders_valid hk hm hn).2
  exact cor7_tail q (by omega) (fun j hj => theorem6_gamma hw hb j (by omega))

/-- Corollary 8: the original capped negative/low-price sum, homogeneous
and with denominator multiplied through. -/
theorem cor8_filtered_verified (hk : 2≤k) {W : Op m n} (hw : W.IsHermitian)
    (hb : BlockPos k W) {a : ℝ} (ha : 0≤a)
    (ha' : ((((k+2).choose 2-2:ℕ):ℝ))*a ≤ W.trace.re) :
    2*((((k+2).choose 2-2:ℕ):ℝ))*
      (∑ i ∈ univ.filter (fun i => hw.eigenvalues₀ i < a),
          hw.eigenvalues₀ i*(hw.eigenvalues₀ i-a)) ≤
      W.trace.re*(W.trace.re-((((k+2).choose 2-2:ℕ):ℝ))*a) := by
  have hchoose : 6 ≤ (k+2).choose 2 := by
    have h := Nat.choose_le_choose 2 (show 4≤k+2 by omega)
    norm_num at h
    exact h
  let q := (k+2).choose 2-2
  have hq : 4≤q := by omega
  have hg : InGamma hw.eigenvalues₀ univ (q+1) := by
    intro j hj
    exact theorem6_gamma hw hb j (by omega)
  rw [trace_eigen hw] at *
  exact cor8_filtered q hq hg ha ha'

/-- Equation (7) in its exact squared form. The squared Frobenius norm
of the negative part is the sum of the squared strictly negative
eigenvalues. The denominator is 2*((k+2).choose 2−2)=k²+3k−2. -/
theorem negative_square_verified (hk : 2≤k) {W : Op m n}
    (hw : W.IsHermitian) (hb : BlockPos k W) :
    2*((((k+2).choose 2-2:ℕ):ℝ))*
      (∑ i ∈ univ.filter (fun i => hw.eigenvalues₀ i < 0),
        hw.eigenvalues₀ i*hw.eigenvalues₀ i) ≤ W.trace.re^2 := by
  have hchoose : 6 ≤ (k+2).choose 2 := by
    have h := Nat.choose_le_choose 2 (show 4≤k+2 by omega)
    norm_num at h
    exact h
  let q := (k+2).choose 2-2
  have hq : 4≤q := by omega
  have hg : InGamma hw.eigenvalues₀ univ (q+1) := by
    intro j hj
    exact theorem6_gamma hw hb j (by omega)
  rw [trace_eigen hw]
  exact cor8_negative_square q hq hg

end SN2.Weighted
