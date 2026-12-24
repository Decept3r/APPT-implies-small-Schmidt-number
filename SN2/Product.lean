import SN2.Foundation
import SN2.Polar

/-! The Gurvits–Barnum estimate used for I - vv*. The block argument
is adapted from OrdinaryBall.lean in A1-UA-Scalar.zip. -/
open Matrix SN2.Polar
open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate
namespace SN2
noncomputable section
set_option maxHeartbeats 3000000
variable {I J : Type*} [Fintype I] [Fintype J]

def ProductPositive (W : Mat (I × J)) : Prop :=
  ∀ (x : I → ℂ) (y : J → ℂ), 0 ≤ pair W (proj x ⊗ₖ proj y)

theorem positive_functional {Y : Mat I} (hy : Y.IsHermitian)
    (h : ∀ v : I → ℂ, 0 ≤ pair Y (proj v)) : Y.PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨hy,fun v => Complex.nonneg_iff.mpr ⟨?_,?_⟩⟩
  · simpa only [pair_proj,quad] using h v
  exact (Complex.conj_eq_iff_im.mp (hy.star_dotProduct_mulVec_comm v v)).symm

def block (W : Mat (I × J)) (i j : I) : Mat J :=
  W.submatrix (fun p => (i,p)) (fun q => (j,q))

def compression (W : Mat (I × J)) (y : J → ℂ) : Mat I :=
  Matrix.of fun i j => star y ⬝ᵥ block W i j *ᵥ y

theorem comp_pair (W : Mat (I × J)) (x : I → ℂ) (y : J → ℂ) :
    pair (compression W y) (proj x) = pair W (proj x ⊗ₖ proj y) := by
  simp only [pair,vecMulVec_apply,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.kroneckerMap_apply,proj,compression,
    Matrix.of_apply,block,Matrix.submatrix_apply,Matrix.mulVec,dotProduct,
    Pi.star_apply,Complex.star_def,Finset.sum_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

omit [Fintype I] in
theorem comp_herm {W : Mat (I × J)} (h : W.IsHermitian) (y : J → ℂ) :
    (compression W y).IsHermitian := by
  ext i j
  have he : (block W j i)ᴴ=block W i j := by
    ext p q
    exact congrArg (fun T => T (i,p) (j,q)) h.eq
  change star (star y ⬝ᵥ block W j i *ᵥ y)=star y ⬝ᵥ block W i j *ᵥ y
  rw [← SN2.Polar.qstar,he]

theorem comp_psd {W : Mat (I × J)} (h : W.IsHermitian)
    (hb : ProductPositive W) (y : J → ℂ) : (compression W y).PosSemidef := by
  apply positive_functional (comp_herm h y)
  intro x
  rw [comp_pair]
  exact hb _ _

theorem block_psd {W : Mat (I × J)} (h : W.IsHermitian)
    (hb : ProductPositive W) (i : I) : (block W i i).PosSemidef := by
  apply positive_functional (h.submatrix _)
  intro y
  rw [pair_proj, quad]
  exact (Complex.nonneg_iff.mp (show 0 ≤ compression W y i i from
    (comp_psd h hb y).diag_nonneg)).1

omit [Fintype I] in
theorem entry_test {M : Mat I} (h : M.PosSemidef) (i j : I) :
    Complex.normSq (M i j) ≤ (M i i).re * (M j j).re := by
  let p : Fin 2 → I := ![i,j]
  have hh := (Complex.nonneg_iff.mp (h.submatrix p).det_nonneg).1
  have h₁ : (M i i).im=0 := (Complex.nonneg_iff.mp (show 0 ≤ M i i from h.diag_nonneg)).2.symm
  have h₂ : M j i=conj (M i j) := congrArg (fun A => A j i) h.isHermitian.eq.symm
  rw [Matrix.det_fin_two] at hh
  change 0 ≤ (M i i * M j j - M i j * M j i).re at hh
  rw [h₂,Complex.mul_conj,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,h₁,zero_mul,sub_zero] at hh
  exact sub_nonneg.mp hh

theorem block_bound {W : Mat (I × J)} (h : W.IsHermitian) (hb : ProductPositive W) (i j : I) :
    frob (block W i j) ≤ tr (block W i i) * tr (block W j j) := by
  rw [frob_eq]
  exact SN2.Polar.frobenius (block_psd h hb i) (block_psd h hb j)
    (fun y => entry_test (comp_psd h hb y) i j)

theorem bp_frob {W : Mat (I × J)} (h : W.IsHermitian) (hb : ProductPositive W) :
    frob W ≤ (tr W)^2 := by
  have h₁ : tr W = ∑ i, tr (block W i i) := by
    simp [tr,block,Matrix.trace,Fintype.sum_prod_type]
  have h₂ : frob W = ∑ i, ∑ j, frob (block W i j) := by
    simp only [frob_eq,Fintype.sum_prod_type,block,Matrix.submatrix_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [h₁,h₂,pow_two,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => block_bound h hb i j


theorem complement_nonneg [DecidableEq I] [DecidableEq J] {W : Mat (I × J)} (h : W.IsHermitian) (hb : ProductPositive W)
    {v : I × J → ℂ} (hv : star v ⬝ᵥ v = 1) : 0 ≤ pair W (1-proj v) := by
  have ht : 0 ≤ tr W := by
    have e : tr W = ∑ i, tr (block W i i) := by
      simp [tr, block, Matrix.trace, Fintype.sum_prod_type]
    rw [e]
    exact Finset.sum_nonneg fun i _ => tr_nonneg (block_psd h hb i)
  have he : proj v * proj v = proj v := by
    unfold proj
    rw [mul_vecMulVec,vecMulVec_mulVec,hv]
    simp
  have ht1 : tr (proj v) = 1 := by
    rw [tr,proj,trace_vecMulVec,dotProduct_comm,hv,Complex.one_re]
  have hp : (proj v).IsHermitian := (posSemidef_vecMulVec_self_star v).isHermitian
  let t := tr (W*proj v)
  have hs := frob_nonneg (W - t • proj v)
  rw [frob, (h.sub (hp.smul (IsSelfAdjoint.all t))).eq, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    he, trd,trd,trd,trs,trs,trs,trs,ht1,trm (proj v) W] at hs
  have hb' := bp_frob h hb
  rw [frob,h.eq] at hb'
  have hu : t ≤ tr W := by
    apply le_of_sq_le_sq _ ht
    unfold t at *
    linarith only [hs,hb']
  change 0 ≤ tr (W*(1-proj v))
  rw [Matrix.mul_sub,Matrix.mul_one,trd]
  exact sub_nonneg.mpr hu

end
end SN2
