import SN2.Sign
import SN2.Deletion

/-! The first two nontrivial orders of Theorem 6. -/
open Matrix SN2.Polar
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace SN2

theorem elem_two {ι : Type} [DecidableEq ι] (x : ι → ℝ) (s : Finset ι) :
    2*elem x s 2 = (∑ i ∈ s, x i)^2 - ∑ i ∈ s, x i*x i := by
  have e := elem_count x s 1
  have h : ∑ i ∈ s, x i * elem x (s.erase i) 1 =
      ∑ i ∈ s, (x i*elem x s 1 - x i*x i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [elem_step hi x 0,elem_zero]
    ring
  rw [h,Finset.sum_sub_distrib,← Finset.sum_mul,elem_one] at e
  norm_num at e
  linarith only [e]

theorem BlockPositiveTwo.product {m n : ℕ} {W : Op m n} (hb : BlockPositiveTwo W) :
    ProductPositive W := by
  intro x y
  let q : Space m n → ℂ := fun p => x p.1*y p.2
  have e : proj x ⊗ₖ proj y = proj q := by
    ext i j
    simp only [kroneckerMap_apply,proj,vecMulVec_apply,Pi.star_apply,star_mul',q]
    ring
  rw [e,pair_proj]
  exact hb q ⟨x,0,y,0,by simp [q]⟩

theorem gamma_two {m n : ℕ} {W : Op m n} (h : W.IsHermitian)
    (hb : ProductPositive W) : InGamma h.eigenvalues₀ Finset.univ 2 := by
  intro r hr
  interval_cases r
  · simp
  · rw [elem_one,← trace_eigen h]
    have e : tr W = ∑ i, tr (block W i i) := by
      simp [tr,block,Matrix.trace,Fintype.sum_prod_type]
    change 0 ≤ tr W
    rw [e]
    exact Finset.sum_nonneg fun i _ => tr_nonneg (block_psd h hb i)
  · have h2 := bp_frob h hb
    rw [frob,h.eq] at h2
    have e : W = synthesis h h.eigenvalues₀ := spectral_sum h
    have he : tr (W*W) = ∑ i, h.eigenvalues₀ i*h.eigenvalues₀ i := by
      exact (congrArg (fun A => tr (A*A)) e).trans (by rw [synthesis_mul,synthesis_trace])
    rw [he,tr,trace_eigen h] at h2
    linarith only [h2,elem_two h.eigenvalues₀ Finset.univ]

end SN2
