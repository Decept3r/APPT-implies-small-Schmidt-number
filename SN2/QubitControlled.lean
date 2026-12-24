import SN2.Qutrit
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace SN2.QC
variable {J : Type*} [Fintype J] [DecidableEq J]
abbrev Mat (K : Type*) := Matrix K K ℂ
def rowEquiv (J : Type*) : J ⊕ J ≃ Fin 2 × J where
  toFun := Sum.elim (fun j => (0,j)) (fun j => (1,j))
  invFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv := by rintro (a|b) <;> simp
  right_inv := by rintro ⟨i,j⟩; fin_cases i <;> simp

def rows (M : Mat (Fin 2 × J)) : Mat (J ⊕ J) := M.submatrix (rowEquiv J) (rowEquiv J)
def unrows (M : Mat (J ⊕ J)) : Mat (Fin 2 × J) :=
  M.submatrix (rowEquiv J).symm (rowEquiv J).symm

theorem rows_unrows (M : Mat (J ⊕ J)) : rows (unrows M)=M := by
  ext i j; simp [rows,unrows,submatrix_apply]
theorem unrows_rows (M : Mat (Fin 2 × J)) : unrows (rows M)=M := by
  ext i j; simp [rows,unrows,submatrix_apply]
theorem rows_mul (M N : Mat (Fin 2 × J)) : rows (M*N)=rows M*rows N :=
  Matrix.submatrix_mul M N _ _ _ (rowEquiv J).bijective
theorem unrows_mul (M N : Mat (J ⊕ J)) : unrows (M*N)=unrows M*unrows N :=
  Matrix.submatrix_mul M N _ _ _ (rowEquiv J).symm.bijective
theorem unrows_unitary {U : Mat (J ⊕ J)} (hu : U∈Matrix.unitaryGroup (J ⊕ J) ℂ) :
    unrows U ∈ Matrix.unitaryGroup (Fin 2 × J) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  change unrows U * unrows Uᴴ=1
  rw [← unrows_mul,show U*Uᴴ=1 from mem_unitaryGroup_iff.mp hu]
  ext i j; simp [unrows,Matrix.one_apply]

theorem diagonal_control {U : Mat J} (hu : U∈Matrix.unitaryGroup J ℂ) :
    fromBlocks (1 : Mat J) 0 0 U ∈ Matrix.unitaryGroup (J ⊕ J) ℂ := by
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
  simp [fromBlocks_conjTranspose,fromBlocks_multiply,show U*Uᴴ=1 from mem_unitaryGroup_iff.mp hu,
    fromBlocks_one]

/-- Actual physical APPT grants the crossed, SAME-U-on-both-sides block test at any
standard 2-row placement. This is equation (9) of Johnston after the last congruence. -/
theorem all_controls {n : ℕ} {R : Op 2 n} (ha : APPT R) {A B C : Mat (Fin n)}
    (he : rows R = fromBlocks A B Bᴴ C)
    {U : Mat (Fin n)} (hu : U∈unitaryGroup (Fin n) ℂ) :
    (fromBlocks A (U*B*U)ᴴ (U*B*U) C).PosSemidef := by
  let V : Mat (Fin n ⊕ Fin n) := fromBlocks 1 0 0 U
  have hv : V ∈ unitaryGroup _ ℂ := diagonal_control hu
  have hv' : unrows Vᴴ ∈ unitaryGroup _ ℂ := unrows_unitary (Unitary.star_mem hv)
  let S := unrows Vᴴ * R * (unrows Vᴴ)ᴴ
  have hs := (ha.2 _ hv').transpose.submatrix (rowEquiv (Fin n))
  change (rows (partialTranspose S)ᵀ).PosSemidef at hs
  have es : rows S = fromBlocks A (B*U) (Uᴴ*Bᴴ) (Uᴴ*C*U) := by
    unfold S
    rw [rows_mul,rows_mul,rows_unrows,he]
    change Vᴴ * fromBlocks A B Bᴴ C * rows (unrows Vᴴᴴ) = _
    rw [conjTranspose_conjTranspose,rows_unrows]
    simp [V,fromBlocks_conjTranspose,fromBlocks_multiply]
  have ep : rows (partialTranspose S)ᵀ =
      fromBlocks A (Uᴴ*Bᴴ) (B*U) (Uᴴ*C*U) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrFun (congrFun es (.inl i)) (.inl j)
      | inr j => exact congrFun (congrFun es (.inr i)) (.inl j)
    | inr i =>
      cases j with
      | inl j => exact congrFun (congrFun es (.inl i)) (.inr j)
      | inr j => exact congrFun (congrFun es (.inr i)) (.inr j)
  rw [ep] at hs
  have hh := hs.mul_mul_conjTranspose_same V
  have ee : V*fromBlocks A (Uᴴ*Bᴴ) (B*U) (Uᴴ*C*U)*Vᴴ =
      fromBlocks A (U*B*U)ᴴ (U*B*U) C := by
    have e : U*Uᴴ=1 := mem_unitaryGroup_iff.mp hu
    simp [V,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_mul,
       ← Matrix.mul_assoc,e]
    rw [Matrix.mul_assoc,e,Matrix.mul_one]
  exact ee ▸ hh

/-- Exact projected two-scalar inequality for arbitrary true source compression,
before any common minimum/singular-vector alignment. -/
theorem projected_cross {A B C : Mat J}
    (h : (fromBlocks A Bᴴ B C).PosSemidef) (x y : J → ℂ) :
    Complex.normSq (star y ⬝ᵥ B *ᵥ x) ≤
      (star x ⬝ᵥ A *ᵥ x).re * (star y ⬝ᵥ C *ᵥ y).re := by
  let X : J ⊕ J → ℂ := Sum.elim x 0
  let Y : J ⊕ J → ℂ := Sum.elim 0 y
  let L : Matrix (J ⊕ J) (Fin 2) ℂ := Matrix.of fun k i => (![X,Y] i) k
  have e (M : Mat (J ⊕ J)) (i j : Fin 2) :
      (Lᴴ*M*L) i j = star (![X,Y] i) ⬝ᵥ (M *ᵥ (![X,Y] j)) := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    rfl
  have hh := SN2.entry_test (h.conjTranspose_mul_mul_same L) (1 : Fin 2) 0
  simp only [e] at hh
  simpa [X,Y,Function.star_sumElim,fromBlocks_mulVec,sumElim_dotProduct_sumElim,mul_comm] using hh

theorem appt_cross_bound {n : ℕ} {R : Op 2 n} (ha : APPT R)
    {A B C : Mat (Fin n)} (he : rows R = fromBlocks A B Bᴴ C)
    {U : Mat (Fin n)} (hu : U∈unitaryGroup (Fin n) ℂ) (x y : Fin n → ℂ) :
    Complex.normSq (star y ⬝ᵥ (U*B*U) *ᵥ x) ≤
    (star x ⬝ᵥ A *ᵥ x).re * (star y ⬝ᵥ C *ᵥ y).re :=
  projected_cross (all_controls ha he hu) x y

end SN2.QC
#print axioms SN2.QC.all_controls

#print axioms SN2.QC.appt_cross_bound
