import SN2.GeneralDuality

/-! Physical density normalization: equivalence with actual convex
combinations of normalized pure projectors. -/
noncomputable section
namespace SN2.Weighted
open Finset Matrix
variable {m n k : ℕ}

theorem proj_scaled (a : ℝ) (v : Space m n→ℂ) : proj ((a:ℂ) • v)=(a^2:ℝ) • proj v := by
  ext i j
  simp [proj,vecMulVec_apply,Pi.star_apply,Complex.real_smul,pow_two]
  ring

/-- Every decomposition into subnormalized k-rank vectors of a density
matrix is a convex combination of normalized k-rank pure projectors. -/
theorem schmidt_hull {R : Op m n} (ht : R.trace=1) (hs : SchmidtLe k R) :
    R∈convexHull ℝ (atoms k m n) := by
  classical
  obtain ⟨l,x,hr,he⟩ := hs
  let S : Finset (Fin l) := univ.filter fun i => x i ≠ 0
  have hn (i : S) : x i ≠ 0 := (mem_filter.mp i.property).2
  choose a y hy ha using (fun i : S => exists_unit_direction (x i) (hn i))
  have hn' (i : S) : (a i:ℂ)≠0 := fun e => hn i (by rw [ha,e,zero_smul])
  have rank (i : S) : RankLe k (y i) := by
    have hh := rank_smul (hr i) (a i:ℂ)⁻¹
    rwa [ha,inv_smul_smul₀ (hn' i)] at hh
  have hz : R = ∑ i : S, proj (x i) := by
    rw [he,←sum_subtype S (p:=fun i => i∈S) (fun _=>Iff.rfl) (fun i => proj (x i))]
    symm
    apply sum_subset (subset_univ S)
    intro i _ hi
    have eq : x i=0 := by simpa [S] using hi
    simp [eq,proj]
  have rep : R = ∑ i : S, (a i^2) • proj (y i) := by
    rw [hz]
    apply sum_congr rfl;intro i _
    rw [ha i,proj_scaled]
  have one (i : S) : (proj (y i)).trace=1 := by
    rw [proj,trace_vecMulVec,dotProduct_comm]; exact hy i
  have prob : ∑ i : S, a i^2=1 := by
    rw [rep,trace_sum] at ht
    simp only [trace_smul,one,Complex.real_smul,mul_one,← Complex.ofReal_sum] at ht
    exact_mod_cast ht
  rw [rep]
  exact (convex_convexHull ℝ _).sum_mem (fun i _=>sq_nonneg _) prob
    (fun i _=>subset_convexHull ℝ _ ⟨y i,⟨hy i,rank i⟩,rfl⟩)

theorem schmidt_iff_convexHull {R : Op m n} (ht : R.trace=1) :
    SchmidtLe k R ↔ R∈convexHull ℝ (atoms k m n) := ⟨schmidt_hull ht,hull_schmidt⟩

/-- The original two-product-vector Schmidt cone is the conventional
Schmidt-number-at-most-two density body. -/
theorem schmidtTwo_iff_convexHull {R : Op m n} (ht : R.trace=1) :
    SchmidtLeTwo R ↔ R∈convexHull ℝ (atoms 2 m n) :=
  (schmidt_two_iff R).symm.trans (schmidt_iff_convexHull ht)

end SN2.Weighted
#print axioms SN2.Weighted.schmidtTwo_iff_convexHull
