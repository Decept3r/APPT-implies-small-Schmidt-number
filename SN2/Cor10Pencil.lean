import SN2.GeneralDuality
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The square, next-to-full Schmidt-rank case of the negative inertia
bound: a projective complex pencil of square matrices hits the determinant
hypersurface. Applied on a genuine negative two-eigenvector span this
proves the single-loss assertion used by Corollary 10. -/
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2.Weighted
variable {n : ℕ}

theorem rank_le_pred_of_kernel {M : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℂ}
    (hv : v ≠ 0) (he : M *ᵥ v=0) : M.rank ≤ n-1 := by
  have hdim := M.mulVecLin.finrank_range_add_finrank_ker
  have hk : 0 < Module.finrank ℂ (LinearMap.ker M.mulVecLin) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨v,he⟩,fun h => hv (congrArg Subtype.val h)⟩
  change Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ n-1
  simp only [Module.finrank_pi, Fintype.card_fin] at hdim
  omega

/-- In a complex square pencil, either its leading matrix is singular or an
actual finite affine pencil parameter gives a rank drop. -/
theorem pencil_rank_drop (hn : 0<n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    A.rank ≤ n-1 ∨ ∃ c : ℂ, (B-c • A).rank ≤ n-1 := by
  let : NeZero n := ⟨hn.ne'⟩
  by_cases ha : A.det=0
  · obtain ⟨v,hv,he⟩ := A.exists_mulVec_eq_zero_iff.mpr ha
    exact Or.inl (rank_le_pred_of_kernel hv he)
  right
  let T := (A⁻¹ * B).mulVecLin
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v,hv,hv0⟩ := hc.exists_hasEigenvector
  have ev : (A⁻¹ * B) *ᵥ v = c • v := Module.End.mem_eigenspace_iff.mp hv
  have ev' := congrArg (fun w => A *ᵥ w) ev
  rw [mulVec_mulVec, A.mul_nonsing_inv_cancel_left B (isUnit_iff_ne_zero.mpr ha),mulVec_smul] at ev'
  refine ⟨c,rank_le_pred_of_kernel hv0 ?_⟩
  simp [sub_mulVec,smul_mulVec,ev']

theorem eigVec_eigen {W : Op n n} (hw : W.IsHermitian) (i : Index (Space n n)) :
    W *ᵥ eigVec hw i = (hw.eigenvalues₀ i : ℂ) • eigVec hw i := by
  let e : Fin (Fintype.card (Space n n)) ≃ Space n n :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  have h := hw.mulVec_eigenvectorBasis (e i)
  change W *ᵥ eigVec hw i = (hw.eigenvalues₀ (e.symm (e i))) • eigVec hw i at h
  rw [Equiv.symm_apply_apply] at h
  rw [h]
  ext k; simp [Complex.real_smul]

theorem one_negative_eigen {W : Op n n} (hn : 0<n) (hw : W.IsHermitian)
    (hb : BlockPos (n-1) W) {i j : Index (Space n n)}
    (hi : hw.eigenvalues₀ i < 0) (hj : hw.eigenvalues₀ j < 0) : i=j := by
  by_contra hij
  let x := eigVec hw i
  let y := eigVec hw j
  have xx : star x ⬝ᵥ x = 1 := by simp [x,eigVec_dot]
  have yy : star y ⬝ᵥ y = 1 := by simp [y,eigVec_dot]
  have xy : star x ⬝ᵥ y = 0 := by simp [x,y,eigVec_dot,hij]
  have yx : star y ⬝ᵥ x = 0 := by simp [x,y,eigVec_dot,Ne.symm hij]
  have ex : W*ᵥ x = (hw.eigenvalues₀ i : ℂ) • x := eigVec_eigen hw i
  have ey : W*ᵥ y = (hw.eigenvalues₀ j : ℂ) • y := eigVec_eigen hw j
  obtain ha|⟨c,hd⟩ := pencil_rank_drop hn (matricize x) (matricize y)
  · have hh := hb x ((rank_iff_matrix x).mpr ha)
    simpa [quad,ex,dotProduct_smul,xx,hi.not_ge] using hh
  · have hd' : RankLe (n-1) (y-c • x) :=
      (rank_iff_matrix _).mpr (by simpa only [map_sub,map_smul] using hd)
    have hh := hb _ hd'
    have formula : quad W (y-c • x) = hw.eigenvalues₀ j + Complex.normSq c * hw.eigenvalues₀ i := by
      rw [quad,mulVec_sub,mulVec_smul,ex,ey,star_sub,star_smul,sub_dotProduct]
      simp only [dotProduct_sub,dotProduct_smul,smul_dotProduct,xx,yy,xy,yx,
        smul_eq_mul,mul_one,mul_zero,sub_zero,zero_sub,sub_neg_eq_add]
      rw [Complex.star_def]
      rw [show c * (((hw.eigenvalues₀ i : ℝ):ℂ) * (starRingEnd ℂ) c) =
          ((starRingEnd ℂ) c * c) * (hw.eigenvalues₀ i : ℂ) by ring]
      rw [Complex.conj_mul',Complex.normSq_eq_norm_sq]
      norm_cast
    rw [formula] at hh
    linarith only [hh,hj,mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg c) hi.le]

end SN2.Weighted
#print axioms SN2.Weighted.one_negative_eigen
