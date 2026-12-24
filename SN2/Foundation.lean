import SN2.Statement
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp


/-! Finite dimensional separation tools adapted from A3SpikeBandBase.lean,
absolute-ppt-research, revision 4b4921b3. -/
open Matrix
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Elementwise
namespace SN2
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Real part of the quadratic form `x* W x`. -/
def quad (W : Matrix K K ℂ) (x : K → ℂ) : ℝ := (star x ⬝ᵥ (W *ᵥ x)).re

/-- Real part of `Tr (W R)`. -/
def pair (W R : Matrix K K ℂ) : ℝ := (W * R).trace.re

def proj (x : K → ℂ) : Matrix K K ℂ := vecMulVec x (star x)


omit [DecidableEq K] in
theorem pair_proj (W : Matrix K K ℂ) (x : K → ℂ) : pair W (proj x) = quad W x := by
  unfold pair quad proj
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

omit [DecidableEq K] in
theorem pair_add_right (W R S : Matrix K K ℂ) : pair W (R + S) = pair W R + pair W S := by
  simp [pair, Matrix.mul_add, trace_add]

omit [DecidableEq K] in
theorem pair_smul_right (W R : Matrix K K ℂ) (a : ℝ) : pair W (a • R) = a * pair W R := by
  simp [pair, trace_smul]


theorem isCompact_convexHull_finite_dim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  let d := Module.finrank ℝ E + 1
  let weights (k : ℕ) : Set (Fin k → ℝ) :=
    {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hcpt (k : ℕ) : IsCompact (weights k) := by
    have positive : IsClosed {w : Fin k → ℝ | ∀ i, 0 ≤ w i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    have closed : IsClosed (weights k) :=
      positive.inter (isClosed_eq (f := fun w : Fin k → ℝ => ∑ i, w i)
        (by fun_prop) continuous_const)
    apply (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := 1)).of_isClosed_subset closed
    intro w hw
    refine ⟨hw.1, fun i => ?_⟩
    exact (Finset.single_le_sum (f := w) (fun j _ => hw.1 j)
      (Finset.mem_univ i)).trans hw.2.le
  let T : ℕ → Set E := fun k =>
    (fun p : (Fin k → ℝ) × (Fin k → E) => ∑ i, p.1 i • p.2 i) ''
      (weights k ×ˢ Set.univ.pi fun _ => s)
  have hT : ∀ k, IsCompact (T k) := fun k =>
    ((hcpt k).prod (isCompact_univ_pi fun _ => hs)).image
      (by fun_prop)
  have e : convexHull ℝ s = ⋃ k ∈ Finset.range (d + 1), T k := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, hi, hw, hw1, he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hc : Fintype.card ι < d + 1 := by
        have := AffineIndependent.card_le_finrank_succ hi
        have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
        omega
      refine Set.mem_iUnion₂.mpr ⟨Fintype.card ι, Finset.mem_range.mpr hc, ?_⟩
      let f := (Fintype.equivFin ι).symm
      refine ⟨(w ∘ f, z ∘ f), ⟨⟨fun i => (hw _).le, (f.sum_comp w).trans hw1⟩,
        fun i _ => hz ⟨f i, rfl⟩⟩, ?_⟩
      exact (f.sum_comp fun k => w k • z k).trans he
    · intro x hx
      obtain ⟨k, _, hx⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨⟨w, z⟩, ⟨⟨h0, h1⟩, hz⟩, rfl⟩ := hx
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => h0 i) h1
        fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i))
  rw [e]
  exact (Finset.range (d + 1)).isCompact_biUnion fun k _ => hT k

/-! ### Duality -/

def unitVec (K : Type*) [Fintype K] : Set (K → ℂ) := {x | star x ⬝ᵥ x = 1}

omit [DecidableEq K] in
theorem dot_self_re (x : K → ℂ) : (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
  simp [dotProduct, Complex.normSq_apply]

omit [DecidableEq K] in
theorem dot_self_eq (x : K → ℂ) : star x ⬝ᵥ x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
  simp [dotProduct, Complex.normSq_eq_conj_mul_self]

omit [DecidableEq K] in
theorem unitVec_compact : IsCompact (unitVec K) := by
  have hc : IsClosed (unitVec K) :=
    isClosed_eq (by unfold dotProduct; fun_prop) continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_closedBall (x := (0 : K → ℂ)) (r := 1)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h1 : ∑ i, Complex.normSq (x i) = 1 := by
    rw [← dot_self_re, show star x ⬝ᵥ x = 1 from hx, Complex.one_re]
  have h2 : Complex.normSq (x i) ≤ 1 :=
    h1 ▸ Finset.single_le_sum (f := fun i => Complex.normSq (x i))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at h2
  nlinarith [norm_nonneg (x i)]

omit [DecidableEq K] in
/-- Every nonzero vector is a real multiple of a unit vector. -/
theorem exists_unit_direction (z : K → ℂ) (hz : z ≠ 0) :
    ∃ (a : ℝ) (w : K → ℂ), w ∈ unitVec K ∧ z = (a : ℂ) • w := by
  set n := ∑ i, Complex.normSq (z i) with hn
  have hnp : 0 < n := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  have hs : (Real.sqrt n : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hnp).ne'
  refine ⟨Real.sqrt n, (Real.sqrt n : ℂ)⁻¹ • z, ?_, ?_⟩
  · change star ((Real.sqrt n : ℂ)⁻¹ • z) ⬝ᵥ ((Real.sqrt n : ℂ)⁻¹ • z) = 1
    rw [star_smul, smul_dotProduct, dotProduct_smul, dot_self_eq, ← hn]
    simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hnp.le]
    exact inv_mul_cancel₀ (by exact_mod_cast hnp.ne')
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

theorem single_mem_unitVec (a : K) : (Pi.single a 1 : K → ℂ) ∈ unitVec K := by
  change star (Pi.single a 1 : K → ℂ) ⬝ᵥ Pi.single a 1 = 1
  rw [dotProduct_single, mul_one, Pi.star_apply, Pi.single_eq_same, star_one]


/-- A real-linear functional on complex matrices is a Hermitian pairing on Hermitian matrices. -/
theorem hermitian_functional (f : Matrix K K ℂ →ₗ[ℝ] ℝ) :
    ∃ Y : Matrix K K ℂ, Y.IsHermitian ∧ ∀ M : Matrix K K ℂ, M.IsHermitian → f M = pair Y M := by
  let Z : Matrix K K ℂ := Matrix.of fun j i =>
    (f (single i j 1) : ℂ) - Complex.I * (f (single i j Complex.I) : ℂ)
  have hz : ∀ M : Matrix K K ℂ, f M = pair Z M := by
    intro M
    have e : M = ∑ i, ∑ j, ((M i j).re • single i j (1 : ℂ)
        + (M i j).im • single i j Complex.I) := by
      conv_lhs => rw [matrix_eq_sum_single M]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_single, smul_single, ← single_add]
      congr 1
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    conv_lhs => rw [e]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
    unfold pair
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    rw [Finset.sum_comm (γ := K)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Z, Complex.mul_re]
    ring
  refine ⟨(1 / 2 : ℝ) • (Z + Zᴴ), ?_, fun M hm => ?_⟩
  · exact (isHermitian_add_transpose_self Z).smul (IsSelfAdjoint.all _)
  have h2 : pair Zᴴ M = pair Z M := by
    unfold pair
    have e : (Zᴴ * M).trace = star ((Z * M).trace) := by
      rw [← trace_conjTranspose, conjTranspose_mul, hm.eq, trace_mul_comm]
    rw [e, Complex.star_def, Complex.conj_re]
  have h3 : pair ((1 / 2 : ℝ) • (Z + Zᴴ)) M = (1 / 2) * (pair Z M + pair Zᴴ M) := by
    simp [pair, Matrix.add_mul, trace_add, trace_smul]
    ring
  rw [h3, h2, hz]
  ring


end
end SN2
