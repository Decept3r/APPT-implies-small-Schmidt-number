import SN2.WeightedHomogeneous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Genuine all-order Schmidt duality. Closedness is proved from matricization
and openness of the linear-map rank lower bound in finite-dimensional normed spaces.
The separation argument generalizes the two-product case in SN2.Duality. -/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Elementwise
noncomputable section
namespace SN2.Weighted
set_option maxHeartbeats 1700000
variable {m n r : ℕ}

def matricize : (Space m n → ℂ) →ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ where
  toFun x i j := x (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_iff_matrix (x : Space m n → ℂ) : RankLe r x ↔ (matricize x).rank ≤ r := by
  classical
  constructor
  · rintro ⟨a,b,h⟩
    let A : Matrix (Fin m) (Fin r) ℂ := fun i k => a k i
    let B : Matrix (Fin r) (Fin n) ℂ := b
    have e : matricize x=A*B := by ext i j; exact h i j
    rw [e]
    exact (Matrix.rank_mul_le_left A B).trans A.rank_le_width
  intro h
  let S := Submodule.span ℂ (Set.range (matricize x).col)
  let b := Module.finBasis ℂ S
  let co (j : Fin n) : S := ⟨(matricize x).col j,Submodule.subset_span ⟨j,rfl⟩⟩
  rw [Matrix.rank_eq_finrank_span_cols] at h
  have hk : Module.finrank ℂ S ≤ r := h
  apply rank_mono (x:=x) hk
  refine ⟨fun k i => (b k : Fin m → ℂ) i,fun k j => b.repr (co j) k,fun i j => ?_⟩
  have e := congrArg (fun z : S => (z:Fin m → ℂ) i) (b.sum_repr (co j))
  change x (i,j) = ∑ k, (b k : Fin m → ℂ) i * b.repr (co j) k
  change (↑(∑ k, (b.repr (co j)) k • b k) : Fin m → ℂ) i = x (i,j) at e
  rw [← e]
  simp only [Submodule.coe_sum,SetLike.val_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

def matricizeCL : (Space m n → ℂ) →ₗ[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin m → ℂ)) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toLin'.toLinearMap.comp matricize)

theorem rank_closed (r m n : ℕ) : IsClosed {x : Space m n → ℂ | RankLe r x} := by
  have ho := (isOpen_setOfPred_nat_le_rank (𝕜:=ℂ) (E:=Fin n→ℂ) (F:=Fin m→ℂ) (r+1)).preimage
    (matricizeCL (m:=m) (n:=n)).continuous_of_finiteDimensional
  convert ho.isClosed_compl using 1
  ext x
  change RankLe r x ↔ ¬ (↑(r+1):Cardinal) ≤ (matricizeCL x : (Fin n→ℂ) →ₗ[ℂ] (Fin m→ℂ)).rank
  rw [rank_iff_matrix]
  change (matricize x).rank ≤ r ↔ ¬ (↑(r+1):Cardinal) ≤ Module.rank ℂ (LinearMap.range (Matrix.toLin' (matricize x)))
  rw [Matrix.toLin'_apply',← Module.finrank_eq_rank]
  change (matricize x).rank ≤ r ↔ ¬ (↑(r+1):Cardinal) ≤ ↑((matricize x).rank)
  rw [Nat.cast_le]
  omega

theorem schmidt_zero : SchmidtLe r (0 : Op m n) :=
  ⟨0,fun i => i.elim0,fun i => i.elim0,by simp⟩

theorem schmidt_add {R S : Op m n} (hr : SchmidtLe r R) (hs : SchmidtLe r S) :
    SchmidtLe r (R+S) := by
  obtain ⟨k,x,hx,rfl⟩ := hr
  obtain ⟨l,y,hy,rfl⟩ := hs
  refine ⟨k+l,Fin.append x y,fun i => ?_,?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hx j
    · simpa only [Fin.append_right] using hy j
  · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right]

theorem schmidt_smul {R : Op m n} (hr : SchmidtLe r R) {t : ℝ} (ht : 0≤t) :
    SchmidtLe r (t • R) := by
  obtain ⟨k,x,h,rfl⟩ := hr
  refine ⟨k,fun i => (Real.sqrt t : ℂ) • x i,fun i => rank_smul (h i) _,?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext a b
  simp only [proj,Matrix.smul_apply,Complex.real_smul,vecMulVec_apply,Pi.smul_apply,
    smul_eq_mul,Pi.star_apply,star_mul',Complex.star_def,Complex.conj_ofReal]
  have e : (t:ℂ)=(Real.sqrt t:ℂ)*Real.sqrt t := by rw [←Complex.ofReal_mul,Real.mul_self_sqrt ht]
  conv_lhs => rw [e]
  ring

theorem rank_single (hr : 1≤r) (p : Space m n) : RankLe r (Pi.single p 1 : Space m n→ℂ) := by
  apply rank_mono hr
  refine ⟨fun _ => Pi.single p.1 1,fun _ => Pi.single p.2 1,fun i j => ?_⟩
  rcases p with ⟨a,b⟩
  by_cases h : i=a <;> by_cases g : j=b <;> simp [h,g]

def atoms (r m n : ℕ) : Set (Op m n) :=
  proj '' (unitVec (Space m n) ∩ {x | RankLe r x})

theorem atoms_compact : IsCompact (atoms r m n) := by
  apply (unitVec_compact.inter_right (rank_closed r m n)).image
  apply continuous_matrix
  intro a b
  simp only [proj, vecMulVec_apply, Pi.star_apply]
  fun_prop

theorem hull_schmidt {R : Op m n} (h : R ∈ convexHull ℝ (atoms r m n)) : SchmidtLe r R := by
  refine convexHull_min (s := atoms r m n) (t := {R | SchmidtLe r R}) ?_ ?_ h
  · rintro _ ⟨x,⟨_,hx⟩,rfl⟩
    exact ⟨1,fun _ => x,fun _ => hx,by simp [proj]⟩
  · intro x hx y hy a b ha hb _
    exact schmidt_add (schmidt_smul hx ha) (schmidt_smul hy hb)

theorem duality (hr1 : 1≤r) {R : Op m n} (hr : R.PosSemidef)
    (h : ∀ W : Op m n, W.IsHermitian → BlockPos r W → W.trace = 1 →
      0 ≤ pair W R) : SchmidtLe r R := by
  classical
  by_cases h0 : R = 0
  · rw [h0]; exact schmidt_zero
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
  by_cases hm : R' ∈ convexHull ℝ (atoms r m n)
  · have := schmidt_smul (hull_schmidt hm) htr.le
    rwa [hR', smul_smul, mul_inv_cancel₀ htr.ne', one_smul] at this
  exfalso
  let _ : LocallyConvexSpace ℝ (Matrix (Space m n) (Space m n) ℂ) :=
    inferInstanceAs (LocallyConvexSpace ℝ ((Space m n) → (Space m n) → ℂ))
  have hdj : Disjoint ({R'} : Set (Matrix (Space m n) (Space m n) ℂ))
      (convexHull ℝ (atoms r m n)) := Set.disjoint_singleton_left.mpr hm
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

  have hpos : ∀ x ∈ unitVec (Space m n), RankLe r x → 0 < quad Z x := by
    intro x hx hx'
    have hmem : proj x ∈ atoms r m n := ⟨x, ⟨hx,hx'⟩, rfl⟩
    have hptr : (proj x).trace = 1 := by
      rw [proj, trace_vecMulVec, dotProduct_comm]
      exact hx
    have e := he _ (posSemidef_vecMulVec_self_star x).isHermitian
    rw [ContinuousLinearMap.coe_coe] at e
    have := h3 _ (subset_convexHull ℝ _ hmem)
    rw [← pair_proj, hshift _ hptr]
    change f (proj x) = pair Y (proj x) at e
    rw [← e]; linarith
  have hbp : BlockPos r Z := by
    intro x hx'
    by_cases hx : x = 0
    · simp [hx, quad]
    obtain ⟨a, y, hy', heq⟩ := exists_unit_direction x hx
    have ha : (a : ℂ) ≠ 0 := fun e => hx (by rw [heq,e,zero_smul])
    have hy2 : RankLe r y := by
      have := rank_smul hx' (a : ℂ)⁻¹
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
    exact Finset.sum_pos (fun p _ => hpos _ (single_mem_unitVec p) (rank_single hr1 p))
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


end SN2.Weighted
