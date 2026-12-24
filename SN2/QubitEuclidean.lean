import SN2.QubitRayleigh
import SN2.QubitRayControl
import Mathlib.Analysis.CStarAlgebra.Matrix
open Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder MatrixOrder
noncomputable section
namespace SN2.QA
variable {J : Type*} [Fintype J] [DecidableEq J]
abbrev act (M : QC.Mat J) : EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J :=
  Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) M

theorem act_self {M : QC.Mat J} (hm : M.IsHermitian) : IsSelfAdjoint (act M) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hm)

theorem act_score (M : QC.Mat J) (x : EuclideanSpace ℂ J) :
    (act M).reApplyInnerSelf x = (star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp x)).re := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply,inner_re_symm,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,dotProduct_comm]
  rfl

theorem selfsq (x : EuclideanSpace ℂ J) :
    star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x = (‖x‖ ^ 2 : ℝ) := by
  rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,
      Complex.ofReal_pow]
  rfl

theorem ofLp_unit {x : EuclideanSpace ℂ J} (h : ‖x‖=1) : WithLp.ofLp x ∈ unitVec J := by
  change star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x=1
  simp [selfsq,h]

theorem max_psd_cap {M : QC.Mat J} (hm : M.IsHermitian) {x : EuclideanSpace ℂ J}
    (hx : x ∈ QubitFiber.maxRay (act M)) :
    ((act M).reApplyInnerSelf x • (1 : QC.Mat J)-M).PosSemidef := by
  let q := (act M).reApplyInnerSelf x
  have hh : (q • (1 : QC.Mat J)-M).IsHermitian :=
    (Matrix.isHermitian_one.smul (star_trivial q)).sub hm
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh
  intro v
  let y : EuclideanSpace ℂ J := WithLp.toLp 2 v
  have cap := QubitFiber.maxRay_cap hx y
  have hev : star v ⬝ᵥ v = (‖y‖^2 : ℝ) := selfsq y
  refine Complex.nonneg_iff.mpr ⟨?_,(hh.im_star_dotProduct_mulVec_self v).symm⟩
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,hev,
      Complex.sub_re,Complex.real_smul,← Complex.ofReal_mul,Complex.ofReal_re]
  simpa [sub_nonneg,act_score M y] using cap

theorem gram_score (B : QC.Mat J) (r : EuclideanSpace ℂ J) :
    (act (Bᴴ*B)).reApplyInnerSelf r = ‖act B r‖^2 := by
  rw [act_score,← mulVec_mulVec,dotProduct_mulVec,←star_mulVec]
  have e := congrArg Complex.re (selfsq (act B r))
  simpa only [Matrix.ofLp_toEuclideanCLM,Complex.ofReal_re] using e

end SN2.QA
#print axioms SN2.QA.max_psd_cap
