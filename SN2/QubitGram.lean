import SN2.QubitAlignment
import Mathlib.Analysis.InnerProductSpace.PiL2
open Matrix Submodule
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace SN2.QA
variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Same synthesis norm gives one common ambient physical unitary on each
column, including linear dependencies between columns. -/
theorem isometry_of_synthesis_norm {f g : D →ₗ[ℂ] H} (h : ∀ t, ‖f t‖=‖g t‖) :
    ∃ L : H ≃ₗᵢ[ℂ] H, ∀ t, L (f t) = g t := by
  have hker : LinearMap.ker f ≤ LinearMap.ker g := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    apply norm_eq_zero.mp
    rw [← h,hx,norm_zero]
  let l : LinearMap.range f →ₗ[ℂ] H :=
    ((LinearMap.ker f).liftQ g hker).comp f.quotKerEquivRange.symm.toLinearMap
  have hl (x : D) : l ⟨f x,LinearMap.mem_range_self f x⟩=g x := by
    simp [l,LinearMap.quotKerEquivRange_symm_apply_image]
  let L : LinearMap.range f →ₗᵢ[ℂ] H :=
    { toLinearMap := l
      norm_map' := by
        rintro ⟨v,x,hx⟩
        subst v
        exact (hl x) ▸ (h x).symm }
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun x => ?_⟩
  change L.extend (f x) = g x
  exact (L.extend_apply ⟨f x,LinearMap.mem_range_self f x⟩).trans (hl x)

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Equality of two finite Gram tables extends to a single unitary, without
independence or rank assumptions. -/
theorem isometry_of_gram {x y : K → H}
    (hg : ∀ i j, ⟪x i,x j⟫_ℂ=⟪y i,y j⟫_ℂ) :
    ∃ L : H ≃ₗᵢ[ℂ] H, ∀ i, L (x i) = y i := by
  let synth (v : K → H) : (K → ℂ) →ₗ[ℂ] H :=
    ∑ i, (LinearMap.proj i : (K → ℂ) →ₗ[ℂ] ℂ).smulRight (v i)
  have e (v : K → H) (t : K → ℂ) : synth v t = ∑ i, t i • v i := by
    simp [synth,LinearMap.sum_apply]
  have h (t : K → ℂ) : ‖synth x t‖=‖synth y t‖ := by
    have hi : ⟪synth x t,synth x t⟫_ℂ=⟪synth y t,synth y t⟫_ℂ := by
      simp only [e,sum_inner,inner_sum,inner_smul_left,inner_smul_right,hg]
    have hh := congrArg (RCLike.re : ℂ → ℝ) hi
    rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (synth x t),norm_nonneg (synth y t)]
  obtain ⟨L,hL⟩ := isometry_of_synthesis_norm h
  refine ⟨L,fun i => ?_⟩
  simpa [e,Pi.single_apply] using hL (Pi.single i 1)

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem unitary_of_column_gram {x y : K → J → ℂ}
    (hg : ∀ i j, star (x i) ⬝ᵥ x j = star (y i) ⬝ᵥ y j) :
    ∃ U : QC.Mat J, U ∈ unitaryGroup J ℂ ∧ ∀ i, U *ᵥ x i = y i := by
  let X (i : K) : EuclideanSpace ℂ J := WithLp.toLp 2 (x i)
  let Y (i : K) : EuclideanSpace ℂ J := WithLp.toLp 2 (y i)
  have hg' (i j : K) : ⟪X i,X j⟫_ℂ = ⟪Y i,Y j⟫_ℂ := by
    simpa only [X,Y,EuclideanSpace.inner_toLp_toLp,dotProduct_comm (x j),
      dotProduct_comm (y j)] using hg i j
  obtain ⟨L,hL⟩ := isometry_of_gram hg'
  let e := EuclideanSpace.basisFun J ℂ
  refine ⟨L.toMatrix e.toBasis e.toBasis,L.toMatrix_mem_unitaryGroup e e,fun i => ?_⟩
  have ht := L.toLinearEquiv.toLinearMap.toMatrix_mulVec_repr e.toBasis e.toBasis (X i)
  rw [show L.toLinearEquiv.toLinearMap (X i) = Y i from hL i] at ht
  exact ht

end SN2.QA
#print axioms SN2.QA.isometry_of_gram
