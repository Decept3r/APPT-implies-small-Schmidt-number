import SN2.WeightedTrace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The rank-sensitive trace norm inequality used in manuscript Example 14. -/
namespace SN2.Weighted
noncomputable section
open Matrix Finset SN2.Polar
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
variable {m n : ℕ}

theorem traceNorm_sq_le_rank_energy (A : Op m n) :
    traceNorm A ^ 2 ≤ (A.rank:ℝ)*tr (Aᴴ*A) := by
  classical
  let B := CFC.sqrt (Aᴴ*A)
  have bp : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have be : B*B=Aᴴ*A := CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg
  let U : Op m n := bp.isHermitian.eigenvectorUnitary
  let d := bp.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i => (d i:ℂ))
  have hu : U ∈ Matrix.unitaryGroup _ ℂ := bp.isHermitian.eigenvectorUnitary.property
  have huh : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hu
  have hs : B=U*D*Uᴴ := bp.isHermitian.spectral_theorem
  have h1 : tr B=∑ i, d i := by
    rw [hs,trm,← Matrix.mul_assoc,huh,Matrix.one_mul,tr,Matrix.trace_diagonal,Complex.re_sum]
    simp only [Complex.ofReal_re]
  have h2 : tr (B*B)=∑ i, d i^2 := by
    rw [hs,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U*D) Uᴴ U,huh,
      Matrix.mul_one,trm,← Matrix.mul_assoc,← Matrix.mul_assoc,huh,Matrix.one_mul,
      tr,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum]
    simp only [← Complex.ofReal_mul,Complex.ofReal_re,pow_two]
  have rk : B.rank=A.rank := by
    calc B.rank=(Bᴴ*B).rank := (rank_conjTranspose_mul_self _).symm
         _=(Aᴴ*A).rank := by rw [bp.isHermitian.eq,be]
         _=A.rank := rank_conjTranspose_mul_self _
  let S : Finset (Space m n) := univ.filter fun i => d i≠0
  have card : S.card=A.rank := by
    rw [← rk,bp.isHermitian.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  have h3 : ∑ i ∈ S, d i = ∑ i, d i := by
    apply sum_subset (subset_univ _); intro i _ hi
    simpa [S] using hi
  have h4 : ∑ i ∈ S, d i^2 = ∑ i, d i^2 := by
    apply sum_subset (subset_univ _); intro i _ hi
    have e : d i=0 := by simpa [S] using hi
    simp [e]
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) d
  change (tr B)^2 ≤ _
  rw [← be,h1,h2]
  simpa [h3,h4,card] using hc
end
end SN2.Weighted
