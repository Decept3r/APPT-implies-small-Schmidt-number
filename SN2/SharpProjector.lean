import SN2.TriangularSharpness
/-! Explicit positive projectors on unrestricted slots plus a single equal-coordinate
vector. All identities include singular and empty free coordinate sets. -/
open Matrix Finset SN2.Polar
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace SN2.Weighted
variable {I : Type} [Fintype I] [DecidableEq I]
def indicatorVec (T : Finset I) : I → ℂ := fun i => if i∈T then 1 else 0
def diagMask (T : Finset I) : Mat I := diagonal (indicatorVec T)
def flatAtom (T : Finset I) : Mat I := ((T.card:ℝ)⁻¹) • proj (indicatorVec T)
def faceProj (F T : Finset I) : Mat I := diagMask F+flatAtom T

theorem indicator_dot (T : Finset I) : star (indicatorVec T) ⬝ᵥ indicatorVec T = (T.card:ℂ) := by
  simp [dotProduct,indicatorVec,ite_mul,apply_ite,Pi.star_apply]

theorem mask_pos (T : Finset I) : (diagMask T).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  by_cases h : i∈T <;> simp [indicatorVec,h]

theorem flat_pos (T : Finset I) : (flatAtom T).PosSemidef :=
  (posSemidef_vecMulVec_self_star _).smul (by positivity)

theorem mask_trace (T : Finset I) : (diagMask T).trace = (T.card:ℂ) := by
  simp [diagMask,Matrix.trace,indicatorVec]

theorem flat_trace (T : Finset I) (h : T.Nonempty) : (flatAtom T).trace=1 := by
  have hpos : (T.card:ℝ) ≠0 := by exact_mod_cast h.card_pos.ne'
  simp [flatAtom,proj,trace_vecMulVec,dotProduct_comm (indicatorVec T),indicator_dot,
    Complex.real_smul,← Complex.ofReal_natCast,T.card_pos.mpr h,hpos]

theorem mask_idempotent (T : Finset I) : diagMask T*diagMask T=diagMask T := by
  simp only [diagMask,diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i∈T <;> simp [indicatorVec,h]

theorem flat_idempotent (T : Finset I) (h : T.Nonempty) : flatAtom T*flatAtom T=flatAtom T := by
  let v := indicatorVec T
  have hv : proj v*proj v = (T.card:ℂ) • proj v := by
    unfold proj
    rw [mul_vecMulVec,vecMulVec_mulVec,show star v ⬝ᵥ v=(T.card:ℂ) from indicator_dot T]
    ext i j
    simp [vecMulVec_apply,mul_assoc,mul_left_comm]
  change (_ • proj v)*(_ • proj v) = _
  rw [Matrix.smul_mul,Matrix.mul_smul,hv]
  ext i j
  simp only [flatAtom,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  have hz : (T.card:ℂ) ≠0 := by exact_mod_cast h.card_pos.ne'
  change _ = _ * proj v i j
  field_simp

theorem mask_flat_zero {F T : Finset I} (h : Disjoint F T) : diagMask F*flatAtom T=0 := by
  ext i j
  simp only [diagMask,flatAtom,Matrix.diagonal_mul,Matrix.smul_apply,proj,vecMulVec_apply]
  by_cases hi : i∈F
  · have hn := Finset.disjoint_left.mp h hi
    simp [indicatorVec,hi,hn]
  · simp [indicatorVec,hi]

theorem faceProj_idempotent {F T : Finset I} (ht : T.Nonempty) (hd : Disjoint F T) :
    faceProj F T*faceProj F T=faceProj F T := by
  have e := congrArg Matrix.conjTranspose (mask_flat_zero hd)
  rw [conjTranspose_mul,(mask_pos F).isHermitian.eq,(flat_pos T).isHermitian.eq,conjTranspose_zero] at e
  simp [faceProj,Matrix.mul_add,Matrix.add_mul,mask_idempotent,flat_idempotent _ ht,mask_flat_zero hd,e]

theorem faceProj_pos (F T : Finset I) : (faceProj F T).PosSemidef := (mask_pos _).add (flat_pos _)
theorem faceProj_trace (F T : Finset I) (ht : T.Nonempty) : (faceProj F T).trace=(F.card:ℂ)+1 := by
  rw [faceProj,trace_add,mask_trace,flat_trace T ht]

end SN2.Weighted
