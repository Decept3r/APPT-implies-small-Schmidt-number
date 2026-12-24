import SN2.GeneralSpectralCone
import SN2.OrderFive

/-! Unconditional spectral cones from actual k-block positivity, first by
direct coordinate compression at every order j ≤ k, then by combination
with the sharper verified product and two-product spectral estimates. -/
open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace SN2.Weighted
variable {m n k j : ℕ}

theorem rank_of_support_card {x : Space m n → ℂ} {s : Finset (Space m n)}
    (hs : ∀ p, p∉s → x p=0) : RankLe s.card x := by
  classical
  rw [rank_iff_matrix]
  refine ((matricize x).rank_le_card_of_support_subset (s.image Prod.fst) ?_).trans card_image_le
  rw [Function.support_subset_iff']
  intro i hi
  funext j
  exact hs (i,j) (fun he => hi (mem_image.mpr ⟨(i,j),he,rfl⟩))

theorem principal_psd {W : Op m n} (hw : W.IsHermitian) (hb : BlockPos k W)
    (s : Finset (Space m n)) (hk : s.card≤k) :
    (W.submatrix (Subtype.val : s→Space m n) Subtype.val).PosSemidef := by
  classical
  let E : Matrix (Space m n) s ℂ := (1 : Op m n).submatrix (Equiv.refl _) Subtype.val
  have e : Eᴴ * W * E = W.submatrix (Subtype.val : s→Space m n) Subtype.val := by
    unfold E
    rw [conjTranspose_submatrix,conjTranspose_one,one_submatrix_mul,mul_submatrix_one]
    rfl
  rw [← e]
  apply positive_functional (isHermitian_conjTranspose_mul_mul _ hw)
  intro v
  have hr : RankLe s.card (E *ᵥ v) := by
    apply rank_of_support_card
    intro p hp
    change (∑ i : s, (1:Op m n) p i.val * v i)=0
    apply sum_eq_zero
    intro i _
    have hne : p ≠ i.val := fun h => hp (h.symm ▸ i.property)
    rw [one_apply_ne hne,zero_mul]
  have h := hb _ (rank_mono hk hr)
  rw [pair_proj,quad,Matrix.mul_assoc]
  rw [quad,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc] at h
  exact h

theorem gamma_through_rank {W : Op m n} (hw : W.IsHermitian) (hb : BlockPos k W) :
    InGamma hw.eigenvalues₀ univ k := by
  intro j hj
  by_cases hd : j ≤ Fintype.card (Space m n)
  · rw [elem_eq_sum_minors hw j hd]
    apply sum_nonneg
    intro s hs
    exact (Complex.nonneg_iff.mp (principal_psd hw hb s
      ((mem_powersetCard.mp hs).2.le.trans hj)).det_nonneg).1
  have h : (univ : Finset (Index (Space m n))).card < j := by simpa using Nat.lt_of_not_ge hd
  simp [elem,powersetCard_eq_empty.mpr h]

theorem productPositive_of_blockPos (hk : 1≤k) {W : Op m n} (hb : BlockPos k W) :
    ProductPositive W := by
  intro x y
  let q : Space m n → ℂ := fun p => x p.1*y p.2
  have e : proj x ⊗ₖ proj y = proj q := by
    ext i j
    simp only [kroneckerMap_apply,proj,vecMulVec_apply,Pi.star_apply,star_mul',q]
    ring
  rw [e,pair_proj]
  exact hb _ (rank_mono hk ⟨fun _ => x,fun _ => y,by simp [q]⟩)

def verifiedOrder (k : ℕ) : ℕ := if 2≤k then max 5 k else 2

theorem gamma_verifiedOrder (hk : 1≤k) {W : Op m n} (hw : W.IsHermitian)
    (hb : BlockPos k W) : InGamma hw.eigenvalues₀ univ (verifiedOrder k) := by
  intro j hj
  by_cases h2 : j≤2
  · exact gamma_two hw (productPositive_of_blockPos hk hb) j h2
  by_cases h : j≤k
  · exact gamma_through_rank hw hb j h
  by_cases hh : 2≤k
  · rw [verifiedOrder,ite_eq_left hh] at hj
    exact gamma_three_to_five hw (fun v hv => hb v (rank_mono hh ((rank_two_iff v).mpr hv)))
      (by omega) (by omega)
  rw [verifiedOrder,ite_eq_right hh] at hj
  omega

theorem absolute_verifiedOrder (hk : 1≤k) {R : Op m n} (hr : R.PosSemidef)
    (h : GammaDual (verifiedOrder k) hr.isHermitian.eigenvalues₀) :
    ∀ U ∈ unitaryGroup (Space m n) ℂ, SchmidtLe k (U*R*Uᴴ) :=
  absolute_from_cone hk (fun hw hb _ => gamma_verifiedOrder hk hw hb) hr h

end SN2.Weighted
