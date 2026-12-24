import SN2.Sign

/-! Derive the orthonormal-basis test in Appendix A from the definition of
absolute PPT. The vectors can be assigned to the spectral slots in any order. -/
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2
set_option maxHeartbeats 1400000

variable {K : Type} [Fintype K] [DecidableEq K] {M : Matrix K K ℂ}

def rotate (h : M.IsHermitian) (y : Index K → K → ℂ) : Matrix K K ℂ :=
  ∑ i, vecMulVec (y i) (star (eigVec h i))

theorem rotate_apply (h : M.IsHermitian) (y : Index K → K → ℂ) (i : Index K) :
    rotate h y *ᵥ eigVec h i = y i := by
  simp [rotate,Matrix.sum_mulVec,vecMulVec_mulVec,eigVec_dot,ite_smul]

theorem rotate_unitary (h : M.IsHermitian) {y : Index K → K → ℂ}
    (hy : ∀ i j, star (y i) ⬝ᵥ y j = if i = j then 1 else 0) :
    rotate h y ∈ unitaryGroup K ℂ := by
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose]
  unfold rotate
  rw [conjTranspose_sum,Matrix.sum_mul, ← resolution h]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.mul_sum,conjTranspose_vecMulVec,vecMulVec_mul_vecMulVec,hy,ite_smul,proj]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

theorem rotate_eq (h : M.IsHermitian) (y : Index K → K → ℂ) :
    rotate h y * M * (rotate h y)ᴴ = ∑ i, h.eigenvalues₀ i • proj (y i) := by
  have e := congrArg (fun A => rotate h y * A * (rotate h y)ᴴ) (spectral_sum h)
  apply e.trans
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul,Matrix.smul_mul,proj,mul_vecMulVec,vecMulVec_mul,
    ← star_mulVec,rotate_apply]
  rfl

variable {m n : ℕ}

theorem partial_pair (X Y : Op m n) :
    pair (partialTranspose X) Y = pair X (partialTranspose Y) := by
  simp only [pair,Matrix.trace,diag_apply,mul_apply,partialTranspose,of_apply,Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]

theorem APPT.basis_test {ρ : Op m n} (ha : APPT ρ)
    (y : Index (Space m n) → Space m n → ℂ)
    (hy : ∀ i j, star (y i) ⬝ᵥ y j = if i = j then 1 else 0)
    (x : Space m n → ℂ) :
    0 ≤ ∑ i, ha.1.isHermitian.eigenvalues₀ i * quad (partialTranspose (proj x)) (y i) := by
  have hp := ha.2 _ (rotate_unitary ha.1.isHermitian hy)
  have h : 0 ≤ pair (partialTranspose (rotate ha.1.isHermitian y * ρ *
      (rotate ha.1.isHermitian y)ᴴ)) (proj x) :=
    Polar.trace_product hp (posSemidef_vecMulVec_self_star x)
  rw [partial_pair,rotate_eq,pair_sum] at h
  simpa only [pair_comm (proj _) _,pair_proj] using h

end SN2
