import SN2.GeneralSixConsequences
import SN2.Cor10Sharp

/-! Corollary 10 as a single equivalence: the count p is exactly the largest
number of bottom spectral slots that can certify absolute Schmidt number ≤ n−1
for every density matrix. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace SN2.Weighted

/-- The actual largest eigenvalue versus the sum of the `s` smallest,
with multiplicities; zero slots means an empty sum. -/
def bottomCountCondition {n : ℕ} (hn : 2 ≤ n) (s : ℕ) {R : Op n n}
    (hr : R.PosSemidef) : Prop :=
  hr.isHermitian.eigenvalues₀ ⟨0, by simp [Space]; omega⟩ ≤
    ∑ i ∈ univ.filter (fun i : Index (Space n n) => i.val < s), hr.isHermitian.eigenvalues₀ i.rev

theorem exact_cor10_count {n s : ℕ} (hn : 2 ≤ n) (hs : s ≤ n*n) :
    (∀ (R : Op n n) (hr : R.PosSemidef), R.trace = 1 → bottomCountCondition hn s hr →
      ∀ U ∈ unitaryGroup (Space n n) ℂ, SchmidtLe (n-1) (U*R*Uᴴ)) ↔
    s ≤ (n+1).choose 2 - 1 := by
  let T := univ.filter (fun i : Index (Space n n) => i.val < s)
  have hcard : T.card = s := by
    rw [show T.card = _ from Fin.card_filter_val_lt]
    exact min_eq_right (by simpa only [Space,Fintype.card_prod,Fintype.card_fin] using hs)
  constructor
  · intro h
    by_contra! bad
    obtain ⟨R, hr, ht, hbad, hcap⟩ := cor10_sharp hn
    have hL : (n+1).choose 2 ≤ (T.map Fin.revPerm.toEmbedding).card := by
      rw [card_map,hcard]; omega
    have hsum := hcap ⟨0, by simp [Space]; omega⟩ _ hL
    rw [sum_map] at hsum
    have hw := h R hr ht (show bottomCountCondition hn s hr from hsum) 1 (one_mem _)
    exact hbad (by simpa using hw)
  · intro hp R hr _ hscore
    apply cor10_verified hn hr
    apply hscore.trans
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_Iio.mpr (show i.val < (n+1).choose 2 - 1 from (mem_filter.mp hi).2.trans_le hp)
    · intro i _ _
      exact native_eigenvalues₀_nonneg hr _
end SN2.Weighted
#print axioms SN2.Weighted.exact_cor10_count
