import SN2.QubitBlockBase

/-!
# A two-row Hermitian block: three moments from one eigenbasis

For A positive definite and B Hermitian, A, B and B A⁻¹ B are the
zeroth, first and second moments of the same finite family of rank-one
PSD matrices, at real nodes. This module has no bipartite hypothesis.
-/

open Matrix SN2.QB
open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate
namespace SN2.QB
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096
variable {I J : Type*} [Fintype I] [Fintype J]

variable [DecidableEq J]

theorem sqrt_unit {A : Mat J} (ha : A.PosDef) :
    ∃ L : Mat J, L.IsHermitian ∧ IsUnit L ∧ L*L=A := by
  let L := CFC.sqrt A
  have hl : L*L=A := by rw [← pow_two,CFC.sq_sqrt A ha.posSemidef.nonneg]
  have hu : IsUnit (L*L) := hl.symm ▸ ha.isUnit
  exact ⟨L,(CFC.sqrt_nonneg A).posSemidef.isHermitian,isUnit_of_mul_isUnit_left hu,hl⟩

theorem congruent_diag {H : Mat J} (hh : H.IsHermitian) :
    ∃ (U : Mat J) (d : J → ℝ), U*Uᴴ=1 ∧ Uᴴ*U=1 ∧
      H=U*Matrix.diagonal (fun k => (d k:ℂ))*Uᴴ := by
  let U : Mat J := hh.eigenvectorUnitary
  have hu : U ∈ Matrix.unitaryGroup J ℂ := hh.eigenvectorUnitary.property
  refine ⟨U,hh.eigenvalues,Matrix.mem_unitaryGroup_iff.mp hu,
    Matrix.mem_unitaryGroup_iff'.mp hu,?_⟩
  have h := hh.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem three_factor {A B : Mat J} (ha : A.PosDef) (hb : B.IsHermitian) :
    ∃ (N : Mat J) (d : J → ℝ),
      A=N*Nᴴ ∧ B=N*Matrix.diagonal (fun k => (d k:ℂ))*Nᴴ ∧
      B*A⁻¹*B=N*Matrix.diagonal (fun k => (d k:ℂ)*(d k:ℂ))*Nᴴ := by
  obtain ⟨L,hh,hu,hl⟩ := sqrt_unit ha
  let _ := hu.invertible
  have hi : L⁻¹ᴴ=L⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv,hh.eq]
  let H := L⁻¹*B*L⁻¹
  have hH : H.IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_mul L⁻¹ hb
    rw [hi] at this
    exact this
  obtain ⟨U,d,h₁,h₂,h₃⟩ := congruent_diag hH
  let N := L*U
  let M := Matrix.diagonal (fun k => (d k:ℂ))
  have hx : A=N*Nᴴ := by
    unfold N
    rw [conjTranspose_mul,hh.eq,← Matrix.mul_assoc,Matrix.mul_assoc L U Uᴴ,
      h₁,Matrix.mul_one,hl]
  have hy : B=N*M*Nᴴ := by
    calc
      _ = L*H*L := by
        unfold H
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_inv_of_invertible,
          Matrix.one_mul,Matrix.mul_assoc,Matrix.inv_mul_of_invertible,Matrix.mul_one]
      _ = N*M*Nᴴ := by
        rw [h₃]
        unfold N M
        simp only [conjTranspose_mul,hh.eq,Matrix.mul_assoc]
  have hz : Nᴴ*A⁻¹*N=1 := by
    unfold N
    rw [conjTranspose_mul,hh.eq,← hl,Matrix.mul_inv_rev]
    calc
      _ = Uᴴ*(L*L⁻¹)*(L⁻¹*L)*U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_inv_of_invertible,Matrix.inv_mul_of_invertible,
        Matrix.mul_one,Matrix.mul_one,h₂]
  refine ⟨N,d,hx,hy,?_⟩
  calc
    _ = N*M*(Nᴴ*A⁻¹*N)*M*Nᴴ := by rw [hy]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hz,Matrix.mul_one,Matrix.mul_assoc N M M,show M*M=_ from
      Matrix.diagonal_mul_diagonal (fun k => (d k:ℂ)) (fun k => (d k:ℂ))]

theorem diag_expand (N : Mat J) (a : J → ℂ) :
    N*Matrix.diagonal a*Nᴴ=∑ k, a k • ketBra (N.col k) := by
  ext p q
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.diagonal_apply,
    Matrix.smul_apply,smul_eq_mul,ketBra,Matrix.of_apply,Matrix.col_apply,
    Matrix.conjTranspose_apply,Complex.star_def]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [DecidableEq J] in
theorem unit_expand (N : Mat J) : N*Nᴴ=∑ k, ketBra (N.col k) := by
  ext p q
  simp only [Matrix.mul_apply,Matrix.sum_apply,ketBra,Matrix.of_apply,
    Matrix.col_apply,Matrix.conjTranspose_apply,Complex.star_def]

theorem three_moments {A B : Mat J} (ha : A.PosDef) (hb : B.IsHermitian) :
    ∃ (x : J → J → ℂ) (d : J → ℝ),
      A=∑ k, ketBra (x k) ∧ B=∑ k, (d k:ℂ) • ketBra (x k) ∧
      B*A⁻¹*B=∑ k, ((d k:ℂ)*(d k:ℂ)) • ketBra (x k) := by
  obtain ⟨N,d,h₁,h₂,h₃⟩ := three_factor ha hb
  exact ⟨N.col,d,h₁.trans (unit_expand N),h₂.trans (diag_expand N _),
    h₃.trans (diag_expand N _)⟩

end
end SN2.QB
#print axioms SN2.QB.three_moments
