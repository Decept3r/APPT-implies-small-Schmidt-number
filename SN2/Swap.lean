import SN2.Statement

/-! Exchange the two subsystems before normalizing the smaller dimension. -/
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2
variable {m n : ℕ}

def swapOp (X : Op m n) : Op n m := X.submatrix Prod.swap Prod.swap

@[simp] theorem swap_twice (X : Op m n) : swapOp (swapOp X) = X := rfl

theorem swap_mul (A B : Op m n) : swapOp (A*B) = swapOp A * swapOp B :=
  (Matrix.submatrix_mul A B Prod.swap Prod.swap Prod.swap (Equiv.prodComm _ _).bijective)

@[simp] theorem swap_adjoint (A : Op m n) : swapOp Aᴴ = (swapOp A)ᴴ := rfl

theorem swap_unitary {U : Op m n} (hu : U ∈ unitaryGroup (Space m n) ℂ) :
    swapOp U ∈ unitaryGroup (Space n m) ℂ := by
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose,← swap_adjoint,← swap_mul]
  have he : U*Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  rw [he]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [swapOp, Matrix.one_apply, and_comm]

theorem APPT.swap {ρ : Op m n} (h : APPT ρ) : APPT (swapOp ρ) := by
  refine ⟨h.1.submatrix _, fun U hu => ?_⟩
  have ht := (h.2 _ (swap_unitary hu)).transpose.submatrix Prod.swap
  change (partialTranspose (swapOp (swapOp U * ρ * (swapOp U)ᴴ))).PosSemidef at ht
  simpa only [swap_mul,swap_twice,swap_adjoint] using ht

theorem SchmidtLeTwo.swap {ρ : Op m n} (h : SchmidtLeTwo ρ) : SchmidtLeTwo (swapOp ρ) := by
  obtain ⟨r,x,hx,rfl⟩ := h
  refine ⟨r, fun k => x k ∘ Prod.swap, fun k => ?_, ?_⟩
  · obtain ⟨a,c,b,d,e⟩ := hx k
    refine ⟨b,d,a,c,fun i j => ?_⟩
    change x k (j,i) = _
    rw [e,mul_comm (a j),mul_comm (c j)]
  · ext i j
    simp [swapOp,Matrix.sum_apply,vecMulVec_apply]

end SN2
