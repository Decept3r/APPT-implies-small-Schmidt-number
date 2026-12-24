import SN2.QubitRayleigh
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The two endpoints of the qubit rotation exchange the diagonal blocks,
and send the off-diagonal operator T to minus its adjoint.
A maximizing right singular ray has a corresponding maximizing ray for this
new cross block, with the overlap score exactly negated. The score below
uses no reciprocal normalization, hence is continuous even at T=0. -/
open Set Metric
open scoped InnerProductSpace InnerProduct
noncomputable section
namespace SN2.QubitFiber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def gramOp (T : E →L[ℂ] E) := T† ∘L T

theorem gramOp_selfadjoint (T : E →L[ℂ] E) : IsSelfAdjoint (gramOp T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp [gramOp]

theorem gramOp_score (T : E →L[ℂ] E) (x : E) :
    (gramOp T).reApplyInnerSelf x = ‖T x‖ ^ 2 :=
  (T.apply_norm_sq_eq_inner_adjoint_left x).symm

theorem maxRay_gram_iff (T : E →L[ℂ] E) (x : E) :
    x ∈ maxRay (gramOp T) ↔ ‖x‖=1 ∧ ‖T x‖=‖T‖ := by
  constructor
  · intro h
    refine ⟨h.1, le_antisymm (by simpa [h.1] using T.le_opNorm x) ?_⟩
    apply T.opNorm_le_bound (norm_nonneg _)
    intro y
    have hcap := maxRay_cap h y
    simp only [gramOp_score,←mul_pow] at hcap
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hcap
  · rintro ⟨hx,hT⟩
    refine ⟨hx,?_⟩
    intro y hy
    have hn : ‖y‖=1 := by simpa using hy
    simp only [gramOp_score,hT]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa [hn] using T.le_opNorm y

def overlapScore (T : E →L[ℂ] E) (a c x : E) : ℝ :=
  ‖⟪a,T x⟫_ℂ‖ - ‖T x‖ * ‖⟪x,c⟫_ℂ‖

omit [FiniteDimensional ℂ E] in
theorem overlapScore_continuous :
    Continuous (fun w : (E →L[ℂ] E) × E × E × E =>
      overlapScore w.1 w.2.1 w.2.2.1 w.2.2.2) := by
  unfold overlapScore
  fun_prop

theorem overlap_flip (T : E →L[ℂ] E) (a c : E) {x : E} (hx : x∈maxRay (gramOp T)) :
    ∃ y∈maxRay (gramOp (-T†)), overlapScore (-T†) c a y = -overlapScore T a c x := by
  obtain ⟨hxu,hxn⟩ := (maxRay_gram_iff T x).mp hx
  by_cases hT : T=0
  · subst T
    exact ⟨x, by simpa using hx, by simp [overlapScore]⟩
  have hs : ‖T‖ ≠ 0 := norm_ne_zero_iff.mpr hT
  let s : ℂ := (‖T‖ : ℝ)
  have sn : ‖s‖ = ‖T‖ := by simp [s]
  have sn0 : s ≠ 0 := by dsimp [s]; exact_mod_cast hs
  let y := s⁻¹ • T x
  have yn : ‖y‖ = 1 := by simp [y,norm_smul,sn,hxn,hs]
  have eg := maxRay_eigen_eq (gramOp_selfadjoint T) hx
  have eg' : (T†) (T x) = s^2 • x := by
    rw [gramOp_score,hxn,Complex.ofReal_pow] at eg
    exact eg
  have link : (-T†) y = (-s) • x := by
    simp only [y,map_smul,neg_apply,eg',←neg_smul,smul_smul]
    congr 1
    field_simp
  have yn' : ‖(-T†) y‖=‖T‖ := by simp [link,norm_smul,sn,hxu]
  refine ⟨y,(maxRay_gram_iff _ _).mpr ⟨yn,by simpa [LinearIsometryEquiv.norm_map] using yn'⟩,?_⟩
  unfold overlapScore
  rw [yn',link,inner_smul_right,norm_mul,norm_neg,sn]
  rw [show ‖⟪y,a⟫_ℂ‖ = ‖T‖⁻¹ * ‖⟪a,T x⟫_ℂ‖ by
    rw [norm_inner_symm (𝕜:=ℂ) y a]
    simp [y,inner_smul_right,sn]]
  rw [norm_inner_symm (𝕜:=ℂ) c x,hxn,←mul_assoc,mul_inv_cancel₀ hs,one_mul]
  ring

open Matrix

/-- The endpoint theorem in the actual matrix-coordinate convention. -/
theorem overlap_flip_matrix {J : Type*} [Fintype J] [DecidableEq J]
    (B : Matrix J J ℂ) (a c : EuclideanSpace ℂ J) {r : EuclideanSpace ℂ J}
    (hr : r∈maxRay (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) (Bᴴ * B))) :
    ∃ r'∈maxRay (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) ((-Bᴴ)ᴴ * (-Bᴴ))),
      overlapScore (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) (-Bᴴ)) c a r' =
      -overlapScore (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) B) a c r := by
  let T := Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ)
  have ea (D : Matrix J J ℂ) : T Dᴴ = (T D)† := map_star T D
  have eg (D : Matrix J J ℂ) : T (Dᴴ*D) = gramOp (T D) := by
    rw [map_mul,ea]
    rfl
  change r ∈ maxRay (T _) at hr
  rw [eg] at hr
  change ∃ r'∈maxRay (T _), overlapScore (T _) c a r' = -overlapScore (T _) a c r
  rw [eg,map_neg,ea]
  exact overlap_flip (T B) a c hr

end SN2.QubitFiber
#print axioms SN2.QubitFiber.overlap_flip_matrix
