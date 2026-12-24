import SN2.GeneralDuality
import SN2.SlotCounts
import Mathlib.LinearAlgebra.Matrix.Block
/-! The support obstruction in the sharpness direction of Theorem 12.
The face is a genuine subspace in the original bipartite product coordinates. -/
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2.Weighted
variable {m n k : ℕ}

/-- When k+1 is the Schmidt cutoff, the tiled head has size k+2. -/
def triangularFace (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) :
    Submodule ℂ (Space m n→ℂ) where
  carrier := {x | (∀ i j : Fin (k+2), (j < i) → x (a i,b j)=0) ∧
    (∀ i : Fin (k+2), i≠0 → x (a i,b i)=x (a 1,b 1))}
  zero_mem' := by simp
  add_mem' := by rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩; exact ⟨fun i j h => by simp [hx i j h,hy i j h],fun i h => by simp [hx' i h,hy' i h]⟩
  smul_mem' := by rintro c x ⟨hx,hx'⟩; exact ⟨fun i j h => by simp [hx i j h],fun i h => by simp [hx' i h]⟩

theorem triangular_atom {a : Fin (k+2) ↪ Fin m} {b : Fin (k+2) ↪ Fin n}
    {x : Space m n→ℂ} (hx : RankLe (k+1) x) (hs : x∈triangularFace a b) :
    x (a 0,b 0)=0 ∨ x (a 1,b 1)=0 := by
  classical
  let M := (matricize x).submatrix a b
  have hr : M.rank≤k+1 := (rank_submatrix_le _ _ _).trans ((rank_iff_matrix _).mp hx)
  have hd : M.det=0 := by
    by_contra hz
    have hu := (M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hz)
    rw [M.rank_of_isUnit hu,Fintype.card_fin] at hr
    omega
  have ht : M.IsUpperTriangular := fun i j h => hs.1 i j h
  rw [M.det_of_isUpperTriangular ht] at hd
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hd
  by_cases h : i=0
  · subst i; exact Or.inl hi
  · exact Or.inr ((hs.2 i h).symm.trans hi)

/-- Each vector in every genuine finite pure-state decomposition belongs to
the actual matrix range, including at singular non-faithful density matrices. -/
theorem frame_atom_mem_range {I : Type} [Fintype I] [DecidableEq I] {L : ℕ}
    (v : Fin L → I → ℂ) (i : Fin L) :
    v i ∈ (∑ j,proj (v j)).mulVecLin.range := by
  let X : Matrix I (Fin L) ℂ := fun j s => v s j
  have e : ∑ j,proj (v j)=X*Xᴴ := by
    ext p q
    simp only [Matrix.sum_apply,Matrix.mul_apply,proj,Matrix.conjTranspose_apply,vecMulVec_apply,Pi.star_apply]
    rfl
  have he : (X*Xᴴ).mulVecLin.range=X.mulVecLin.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · change X.rank ≤ (X*Xᴴ).rank
      rw [X.rank_self_mul_conjTranspose]
  rw [e,he,Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨i,rfl⟩

/-- Equation (11) follows solely from true support and Schmidt number. -/
theorem eq11 {a : Fin (k+2) ↪ Fin m} {b : Fin (k+2) ↪ Fin n}
    {R : Op m n} (hs : SchmidtLe (k+1) R) (hr : R.mulVecLin.range≤triangularFace a b) :
    R (a 0,b 0) (a 1,b 1)=0 := by
  obtain ⟨L,x,hx,rfl⟩ := hs
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rcases triangular_atom (hx j) (hr (frame_atom_mem_range x j)) with h | h <;>
    simp [proj,vecMulVec_apply,h]

end SN2.Weighted
