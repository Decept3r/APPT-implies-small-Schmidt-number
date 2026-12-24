import SN2.Foundation
import SN2.Rank

/-! Duality for Schmidt number at most two. The strict separation and
trace normalization argument adapts A3SpikeBandBase.lean, revision 4b4921b3. -/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace SN2
noncomputable section
set_option maxHeartbeats 900000
variable {m n : ℕ}

def BlockPositiveTwo (W : Op m n) : Prop :=
  ∀ x, RankLeTwo x → 0 ≤ quad W x

def atoms (m n : ℕ) : Set (Op m n) :=
  proj '' (unitVec (Space m n) ∩ {x | RankLeTwo x})

theorem atoms_compact : IsCompact (atoms m n) := by
  apply (unitVec_compact.inter_right (rank_closed m n)).image
  apply continuous_matrix
  intro a b
  simp only [proj, vecMulVec_apply, Pi.star_apply]
  fun_prop

theorem hull_schmidt {R : Op m n} (h : R ∈ convexHull ℝ (atoms m n)) : SchmidtLeTwo R := by
  refine convexHull_min (s := atoms m n) (t := {R | SchmidtLeTwo R}) ?_ ?_ h
  · rintro _ ⟨x,⟨_,hx⟩,rfl⟩
    exact ⟨1,fun _ => x,fun _ => hx,by simp [proj]⟩
  · intro x hx y hy a b ha hb _
    exact SchmidtLeTwo.add (SchmidtLeTwo.smul hx ha) (SchmidtLeTwo.smul hy hb)

theorem duality {R : Op m n} (hr : R.PosSemidef)
    (h : ∀ W : Op m n, W.IsHermitian → BlockPositiveTwo W → W.trace = 1 →
      0 ≤ pair W R) : SchmidtLeTwo R := by
  classical
  by_cases h0 : R = 0
  · rw [h0]; exact SchmidtLeTwo.zero
  have htr : 0 < R.trace.re := by
    have hn := hr.trace_nonneg
    have hne : R.trace ≠ 0 := fun e => h0 (hr.trace_eq_zero_iff.mp e)
    have := (Complex.nonneg_iff.mp hn)
    refine lt_of_le_of_ne this.1 fun e => hne ?_
    exact Complex.ext e.symm (by simpa using this.2.symm)
  have htrc : R.trace = (R.trace.re : ℂ) :=
    Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp hr.trace_nonneg).2.symm)
  set t := R.trace.re with ht
  set R' := t⁻¹ • R with hR'
  by_cases hm : R' ∈ convexHull ℝ (atoms m n)
  · have := SchmidtLeTwo.smul (hull_schmidt hm) htr.le
    rwa [hR', smul_smul, mul_inv_cancel₀ htr.ne', one_smul] at this
  exfalso
  let _ : LocallyConvexSpace ℝ (Matrix (Space m n) (Space m n) ℂ) :=
    inferInstanceAs (LocallyConvexSpace ℝ ((Space m n) → (Space m n) → ℂ))
  have hdj : Disjoint ({R'} : Set (Matrix (Space m n) (Space m n) ℂ))
      (convexHull ℝ (atoms m n)) := Set.disjoint_singleton_left.mpr hm
  obtain ⟨f, u, v, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed
    (convex_singleton R') isCompact_singleton (convex_convexHull ℝ _)
    (isCompact_convexHull_finite_dim atoms_compact).isClosed hdj
  obtain ⟨Y, hy, he⟩ := hermitian_functional (f : Matrix (Space m n) (Space m n) ℂ →ₗ[ℝ] ℝ)
  have hR'h : R'.IsHermitian := hr.isHermitian.smul (IsSelfAdjoint.all _)
  have htr' : R'.trace = 1 := by
    rw [hR', trace_smul, htrc, Complex.real_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ htr.ne', Complex.ofReal_one]
  set Z := Y - u • (1 : Matrix (Space m n) (Space m n) ℂ) with hZ
  have hzh : Z.IsHermitian := hy.sub (isHermitian_one.smul (IsSelfAdjoint.all _))
  have hshift : ∀ M : Matrix (Space m n) (Space m n) ℂ, M.trace = 1 → pair Z M = pair Y M - u := by
    intro M hM
    simp [hZ, pair, Matrix.sub_mul, trace_sub, trace_smul, hM]
  have hneg : pair Z R' < 0 := by
    have := h1 R' rfl
    have e := he R' hR'h
    rw [ContinuousLinearMap.coe_coe] at e
    rw [hshift _ htr', ← e]; linarith

  have hpos : ∀ x ∈ unitVec (Space m n), RankLeTwo x → 0 < quad Z x := by
    intro x hx hx'
    have hmem : proj x ∈ atoms m n := ⟨x, ⟨hx,hx'⟩, rfl⟩
    have hptr : (proj x).trace = 1 := by
      rw [proj, trace_vecMulVec, dotProduct_comm]
      exact hx
    have e := he _ (posSemidef_vecMulVec_self_star x).isHermitian
    rw [ContinuousLinearMap.coe_coe] at e
    have := h3 _ (subset_convexHull ℝ _ hmem)
    rw [← pair_proj, hshift _ hptr]
    change f (proj x) = pair Y (proj x) at e
    rw [← e]; linarith
  have hbp : BlockPositiveTwo Z := by
    intro x hx'
    by_cases hx : x = 0
    · simp [hx, quad]
    obtain ⟨a, y, hy', heq⟩ := exists_unit_direction x hx
    have ha : (a : ℂ) ≠ 0 := fun e => hx (by rw [heq,e,zero_smul])
    have hy2 : RankLeTwo y := by
      have := hx'.smul (a : ℂ)⁻¹
      rwa [heq,inv_smul_smul₀ ha] at this
    rw [heq]
    have q : quad Z ((a : ℂ) • y) = a^2 * quad Z y := by
      unfold quad
      rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul]
      rw [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul]
      ring
    rw [q]
    exact mul_nonneg (sq_nonneg _) (hpos y hy' hy2).le
  have hne : Nonempty (Space m n) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    exact h0 (Subsingleton.elim _ _)
  have hZtr : 0 < Z.trace.re := by
    have e : Z.trace.re = ∑ p : Space m n, quad Z (Pi.single p 1) := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [quad, mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct, one_mul]
      rfl
    rw [e]
    exact Finset.sum_pos (fun p _ => hpos _ (single_mem_unitVec p) (rank_single p))
      Finset.univ_nonempty
  have hZc : Z.trace = (Z.trace.re : ℂ) := by
    refine Complex.ext (by simp) ?_
    have h1 : star Z.trace = Z.trace := by rw [← trace_conjTranspose, hzh.eq]
    have h2 := congrArg Complex.im h1
    rw [Complex.star_def, Complex.conj_im] at h2
    simp only [Complex.ofReal_im]
    linarith
  set z := Z.trace.re with hzdef
  have := h (z⁻¹ • Z) (hzh.smul (IsSelfAdjoint.all _)) (by
      intro x hx
      have e : quad (z⁻¹ • Z) x = z⁻¹ * quad Z x := by
        unfold quad
        rw [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]
      rw [e]
      exact mul_nonneg (inv_nonneg.mpr hZtr.le) (hbp x hx)) (by
      rw [trace_smul, hZc, Complex.real_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hZtr.ne', Complex.ofReal_one])
  have e1 : pair (z⁻¹ • Z) R = z⁻¹ * (t * pair Z R') := by
    have hR : R = t • R' := by rw [hR', smul_smul, mul_inv_cancel₀ htr.ne', one_smul]
    have : pair (z⁻¹ • Z) R = z⁻¹ * pair Z R := by
      simp [pair, trace_smul]
    rw [this, hR, pair_smul_right]
  rw [e1] at this
  have : z⁻¹ * (t * pair Z R') < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.mpr hZtr) (mul_neg_of_pos_of_neg htr hneg)
  linarith

end
end SN2
