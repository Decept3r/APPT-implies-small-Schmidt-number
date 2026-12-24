import SN2.GeneralSix
import SN2.PurityBound
import SN2.Cor10Application

/-! Spectral and purity applications with the all-orders cone hypothesis
discharged by Theorem 6, rather than left as a parameter. -/
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2.Weighted
set_option maxHeartbeats 1000000
variable {m n k : ℕ}

theorem cor10_verified (hn : 2≤n) {R : Op n n} (hr : R.PosSemidef)
    (ht : cor10Condition hn hr) :
    ∀ U ∈ unitaryGroup (Space n n) ℂ, SchmidtLe (n-1) (U*R*Uᴴ) := by
  apply cor10 hn hr _ ht
  have he : n-1+2=n+1 := by omega
  intro W hw hb _
  simpa only [he] using (theorem6_gamma hw hb)

theorem cor11_verified (hk : 1≤k) {R : Op m n} (hr : R.PosSemidef)
    (h : GammaDual ((k+2).choose 2-1) hr.isHermitian.eigenvalues₀) :
    ∀ U ∈ unitaryGroup (Space m n) ℂ, SchmidtLe k (U*R*Uᴴ) :=
  cor11 hk witnessCone_verified hr h

theorem theorem12_verified (hk : 1≤k) (hm : k<m) (hn : k<n)
    {R : Op m n} (hr : R.PosSemidef) (ht : R.trace=1)
    (hP : (R*R).trace.re ≤ 1/(((m*n:ℕ):ℝ)-((k+2).choose 2:ℕ)+2)) :
    ∀ U ∈ unitaryGroup (Space m n) ℂ, SchmidtLe k (U*R*Uᴴ) :=
  theorem12 hk hm hn witnessCone_verified hr ht hP

theorem theorem12_homogeneous_verified (hk : 1≤k) (hm : k<m) (hn : k<n)
    {R : Op m n} (hr : R.PosSemidef)
    (hP : (((m*n:ℕ):ℝ)-((k+2).choose 2:ℕ)+2)*(R*R).trace.re≤(R.trace.re)^2) :
    ∀ U ∈ unitaryGroup (Space m n) ℂ, SchmidtLe k (U*R*Uᴴ) :=
  theorem12_homogeneous hk hm hn witnessCone_verified hr hP

end SN2.Weighted
#print axioms SN2.Weighted.theorem12_verified
#print axioms SN2.Weighted.cor10_verified
