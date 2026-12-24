import SN2.SchurPropagation
import SN2.PurityBound

/-! An unconditional arbitrary-k absolute Schmidt purity ball.
For k≥3 the denominator here is larger than the manuscript's sharp
triangular-order denominator. No sharpness at this weaker radius is claimed. -/
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2.Weighted
variable {m n k : ℕ}

theorem purity_linear (hk : 2≤k) (hm : k<m) (hn : k<n)
    {R : Op m n} (hr : R.PosSemidef)
    (hP : (((m*n:ℕ):ℝ)-(k:ℝ)-2)*(R*R).trace.re≤(R.trace.re)^2) :
    ∀ U ∈ unitaryGroup (Space m n) ℂ, SchmidtLe k (U*R*Uᴴ) := by
  apply absolute_linear hk hr
  have z : k+3 ≤ m*n := by
    have a := Nat.mul_le_mul (show k+1≤m by omega) (show 2≤n by omega)
    omega
  apply gammaDual_purity _ (by omega) (by simpa [Fintype.card_prod] using z)
    (native_eigenvalues₀_nonneg hr)
  rw [←native_purity hr.isHermitian,←trace_eigen hr.isHermitian]
  simp only [Fintype.card_fin,Fintype.card_prod]
  push_cast
  push_cast at hP
  convert hP using 1 <;> ring

end SN2.Weighted
