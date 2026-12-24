import SN2.Qutrit
import SN2.Opposite

/-! Dual qubit positive blocks. No external separability premise. -/
open Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace SN2.QB
abbrev Mat (I : Type*) := Matrix I I ℂ
def ketBra {I : Type*} (x : I → ℂ) : Mat I := Matrix.of fun i j => x i * conj (x j)
theorem ket_eq {I : Type*} (x : I → ℂ) : ketBra x = proj x := rfl
theorem ket_pos {I : Type*} [Fintype I] (x : I → ℂ) : (ketBra x).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _
variable {I J : Type*} [Fintype I] [Fintype J]
def Sep (M : Mat (I × J)) : Prop :=
  ∀ W : Mat (I × J), ProductPositive W → 0 ≤ pair W M

theorem Sep.product (x : I → ℂ) (y : J → ℂ) : Sep (ketBra x ⊗ₖ ketBra y) :=
  fun W h => h x y

theorem Sep.add {A B : Mat (I × J)} (h : Sep A) (j : Sep B) : Sep (A+B) := by
  intro W hw
  rw [pair_add_right]
  exact add_nonneg (h W hw) (j W hw)

theorem Sep.scale {t : ℝ} (ht : 0 ≤ t) {M : Mat (I × J)} (h : Sep M) : Sep (t • M) := by
  intro W hw
  rw [pair_smul_right]
  exact mul_nonneg ht (h W hw)

theorem sep_sum {K : Type*} [Fintype K] {M : K → Mat (I × J)}
    (h : ∀ k, Sep (M k)) : Sep (∑ k,M k) := by
  intro W hw
  rw [pairing_sum]
  exact Finset.sum_nonneg fun k _ => h k W hw

theorem sep_product {A : Mat I} {B : Mat J} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    Sep (A ⊗ₖ B) := by
  classical
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  obtain ⟨V,hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  have eu : A=∑ i,proj (Uᴴ.col i) := by
    simpa only [Matrix.conjTranspose_conjTranspose,Matrix.star_eq_conjTranspose] using
      hU.trans (by simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose] using unit_expand Uᴴ)
  have ev : B=∑ i,proj (Vᴴ.col i) := by
    simpa only [Matrix.conjTranspose_conjTranspose,Matrix.star_eq_conjTranspose] using
      hV.trans (by simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose] using unit_expand Vᴴ)
  have ee : A ⊗ₖ B=∑ i,∑ j,proj (Uᴴ.col i) ⊗ₖ proj (Vᴴ.col j) := by
    rw [eu,ev]
    ext x y
    simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  rw [ee]
  exact sep_sum fun i => sep_sum fun j => Sep.product _ _

theorem sep_closed : IsClosed {M : Mat (I × J) | Sep M} := by
  have eq : {M : Mat (I × J) | Sep M} =
      ⋂ W : Mat (I × J), ⋂ _ : ProductPositive W, {M | 0 ≤ pair W M} := by
    ext M; simp [Sep]
  rw [eq]
  apply isClosed_iInter; intro W
  apply isClosed_iInter; intro _
  apply isClosed_le continuous_const
  unfold SN2.pair
  fun_prop
end SN2.QB
