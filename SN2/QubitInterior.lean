import SN2.QubitEuclidean
open Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder MatrixOrder
noncomputable section
namespace SN2.QA
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem min_floor {A : QC.Mat J} (hA : A.PosDef) {x : EuclideanSpace ℂ J}
    (hx : x ∈ QubitFiber.maxRay (act (-A))) :
    0 < (star x.ofLp ⬝ᵥ A *ᵥ x.ofLp).re ∧
      (A - (star x.ofLp ⬝ᵥ A *ᵥ x.ofLp).re • (1 : QC.Mat J)).PosSemidef := by
  have hu := ofLp_unit hx.1
  have hx0 : x.ofLp ≠ 0 := by
    intro e
    change star x.ofLp ⬝ᵥ x.ofLp=1 at hu
    simpa [e] using hu
  refine ⟨(Complex.pos_iff.mp (hA.dotProduct_mulVec_pos hx0)).1,?_⟩
  have h := max_psd_cap hA.1.neg hx
  rw [act_score,neg_mulVec,dotProduct_neg,Complex.neg_re,neg_smul,sub_neg_eq_add] at h
  simpa only [sub_eq_add_neg,add_comm] using h

theorem interior_control {B : QC.Mat J} {u v r : EuclideanSpace ℂ J}
    (hu : ‖u‖=1) (hv : ‖v‖=1) (hr : r∈QubitFiber.maxRay (act (Bᴴ*B)))
    (he : ‖⟪u,act B r⟫_ℂ‖ = ‖act B r‖ * ‖⟪r,v⟫_ℂ‖) :
    ∃ U ∈ unitaryGroup J ℂ,
     (Complex.normSq (star v.ofLp ⬝ᵥ (U*B*U) *ᵥ u.ofLp) • (1 : QC.Mat J) - Bᴴ*B).PosSemidef := by
  let s := ‖act B r‖
  have hcap := max_psd_cap (isHermitian_conjTranspose_mul_self B) hr
  rw [gram_score] at hcap
  by_cases hs : s=0
  · have h0 : (-(Bᴴ*B)).PosSemidef := by simpa [← show s=‖act B r‖ from rfl,hs] using hcap
    refine ⟨1,one_mem _,?_⟩
    rw [sub_eq_add_neg]
    exact (Matrix.PosSemidef.one.smul (Complex.normSq_nonneg _)).add h0
  have hsp : 0<s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs)
  let l : EuclideanSpace ℂ J := ((s⁻¹ : ℝ) : ℂ) • act B r
  have hl : ‖l‖=1 := by
    simp [l,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsp,← show s=‖act B r‖ from rfl,hs]
  have he' : ‖⟪u,l⟫_ℂ‖=‖⟪r,v⟫_ℂ‖ := by
    rw [show l=((s⁻¹ : ℝ) : ℂ) • act B r from rfl,inner_smul_right,norm_mul,he]
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsp,← show s=‖act B r‖ from rfl,← mul_assoc,hs]
  have dot (x y : EuclideanSpace ℂ J) : star x.ofLp ⬝ᵥ y.ofLp = ⟪x,y⟫_ℂ := dotProduct_comm _ _
  apply crossed_norming_certificate (ofLp_unit hu) (ofLp_unit hv) (ofLp_unit hr.1) (ofLp_unit hl)
    (by simpa only [dot] using he') (s:=s) _ hcap
  change B *ᵥ r.ofLp = (s:ℂ) • (((s⁻¹ : ℝ) : ℂ) • B *ᵥ r.ofLp)
  simp [smul_smul,← Complex.ofReal_mul,hs]
end SN2.QA
#print axioms SN2.QA.min_floor
#print axioms SN2.QA.interior_control
