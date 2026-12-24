import SN2.Product
import SN2.Duality

/-! Theorem 13 in the case needed in Lemma 15. The projection onto
the orthogonal complement of v need not be invertible. The estimate holds
for every unitary test, so a sign unitary gives the trace norm. -/
open Matrix SN2.Polar
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace SN2
set_option maxHeartbeats 1400000
variable {m n : ℕ}

def rowP (i : Fin m) : Op m n :=
  diagonal fun k => if k.1 = i then 1 else 0

theorem row_action (i : Fin m) (x : Space m n → ℂ) (k : Space m n) :
    (rowP i *ᵥ x) k = if k.1 = i then x k else 0 := by
  simp [rowP, Matrix.mulVec, dotProduct, diagonal_apply, ite_mul]

theorem row_sum : (∑ i : Fin m, rowP i : Op m n) = 1 := by
  ext k l
  by_cases h : k = l
  · subst l
    simp [rowP,Matrix.sum_apply]
  · simp [rowP,Matrix.sum_apply,h]

theorem row_idem (i : Fin m) : (rowP i : Op m n)*(rowP i)ᴴ = rowP i := by
  rw [rowP, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases h : k.1 = i <;> simp [h]

theorem conjugate_quad (W A : Op m n) (x : Space m n → ℂ) :
    quad (Aᴴ*W*A) x = quad W (A *ᵥ x) := by
  unfold quad
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

theorem row_test {W : Op m n} (hb : BlockPositiveTwo W) (U : Op m n) (i : Fin m)
    (t : ℝ) :
    ProductPositive ((1-t • (rowP i*U))ᴴ*W*(1-t • (rowP i*U))) := by
  intro x y
  let q : Space m n → ℂ := fun k => x k.1*y k.2
  have e : proj x ⊗ₖ proj y = proj q := by
    ext a b
    simp only [kroneckerMap_apply,proj,vecMulVec_apply,Pi.star_apply,star_mul',q]
    ring
  rw [e,pair_proj,conjugate_quad]
  apply hb
  refine ⟨x,fun k => if k = i then -(t:ℂ) else 0,y,fun j => (U *ᵥ q) (i,j),fun k j => ?_⟩
  rw [sub_mulVec,one_mulVec,smul_mulVec,← mulVec_mulVec,Pi.sub_apply,Pi.smul_apply,row_action]
  by_cases h : k = i <;> simp [h,Complex.real_smul,q,sub_eq_add_neg]

theorem row_quad {W : Op m n} (hb : BlockPositiveTwo W) (U : Op m n) (i : Fin m)
    (v : Space m n → ℂ) : 0 ≤ quad ((rowP i*U)ᴴ*W*(rowP i*U)) v := by
  rw [conjugate_quad,← mulVec_mulVec]
  apply hb
  refine ⟨fun k => if k = i then 1 else 0,0,fun j => (U *ᵥ v) (i,j),0,fun k j => ?_⟩
  rw [row_action]
  by_cases h : k = i <;> simp [h]

theorem test_expand {W R : Op m n} (hw : W.IsHermitian) (hr : R.IsHermitian)
    (A : Op m n) (t : ℝ) :
    pair ((1-t • A)ᴴ*W*(1-t • A)) R =
      pair W R - 2*t*tr (W*A*R) + t^2*pair (Aᴴ*W*A) R := by
  have e : tr (Aᴴ*W*R) = tr (W*A*R) := by
    rw [← trh (Aᴴ*W*R),conjTranspose_mul,conjTranspose_mul,hr.eq,hw.eq,
      conjTranspose_conjTranspose,trm]
  change tr (_*R) = tr (W*R) - 2*t*tr (W*A*R) + t^2*tr (Aᴴ*W*A*R)
  simp only [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,star_trivial,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,trd,trs,e]
  ring

theorem row_bound {W U : Op m n} (hw : W.IsHermitian) (hb : BlockPositiveTwo W)
    (hu : U ∈ unitaryGroup (Space m n) ℂ) {v : Space m n → ℂ}
    (hv : star v ⬝ᵥ v = 1) (i : Fin m) (t : ℝ) :
    2*t*tr (W*(rowP i*U)*(1-proj v)) ≤ pair W (1-proj v) + t^2*tr (W*rowP i) := by
  let A := rowP i*U
  have h := complement_nonneg (isHermitian_conjTranspose_mul_mul (1-t • A) hw) (row_test hb U i t) hv
  have hr : (1-proj v).IsHermitian := (isHermitian_one (n := Space m n) (α := ℂ)).sub
    (posSemidef_vecMulVec_self_star v).isHermitian
  change 0 ≤ pair ((1-t • A)ᴴ*W*(1-t • A)) (1-proj v) at h
  rw [test_expand hw hr] at h
  have e : A*Aᴴ = rowP i := by
    have uu : U*Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
    unfold A
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (rowP i) U Uᴴ,
      uu,Matrix.mul_one,row_idem]
  have hc : pair (Aᴴ*W*A) (1-proj v) ≤ tr (W*rowP i) := by
    have q : 0 ≤ pair (Aᴴ*W*A) (proj v) := by
      rw [pair_proj]
      exact row_quad hb U i v
    have eq : tr (Aᴴ*W*A) = tr (W*rowP i) := by
      rw [Matrix.mul_assoc,trm,Matrix.mul_assoc,e]
    change tr ((Aᴴ*W*A)*(1-proj v)) ≤ _
    rw [Matrix.mul_sub, Matrix.mul_one, trd,eq]
    exact sub_le_self _ q
  change 2*t*tr (W*A*(1-proj v)) ≤ _
  linarith only [h, mul_le_mul_of_nonneg_left hc (sq_nonneg t)]

theorem trace_test {W U : Op m n} (hw : W.IsHermitian) (hb : BlockPositiveTwo W)
    (ht : W.trace = 1) (hu : U ∈ unitaryGroup (Space m n) ℂ)
    {v : Space m n → ℂ} (hv : star v ⬝ᵥ v = 1) :
    (tr (W*U*(1-proj v)))^2 ≤ m*(1-quad W v) := by
  let t := tr (W*U*(1-proj v))
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => row_bound hw hb hu hv i t
  have e : pair W (1-proj v) = 1-quad W v := by
    rw [← pair_proj]
    simp [pair, Matrix.mul_sub,ht]
  rw [e] at h
  simp only [tr,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,← Complex.re_sum,← Matrix.trace_sum,
    ← Matrix.sum_mul,row_sum,Matrix.one_mul,Matrix.mul_one,ht,Complex.one_re] at h
  unfold t tr at *
  linarith only [h]

end SN2
