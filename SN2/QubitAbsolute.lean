import SN2.QubitComplete
import SN2.QubitPrimal

/-! All qubit widths, arbitrary rank and true physical product ensembles.
This is the two-row statement used in the manuscript, strengthened from
the faithful dual formulation to primal absolute separability. -/
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace SN2.QA
variable {n : ℕ}

/-- An APPT state on two rows is an actual finite sum of product projectors,
including singular states. No trace-one normalization is required. -/
theorem qubit_one {R : Op 2 n} (ha : APPT R) : Weighted.SchmidtLe 1 R := by
  by_cases h : 0<n
  · apply qubit_primal_of_faithful _ ha
    intro X Y hX hp hY hy
    exact ((exists_aligned_pos h hp).some.floor hX).nonnegative hy
  · have : n=0 := by omega
    subst n
    have he : R=0 := by ext ⟨i,j⟩; exact Fin.elim0 j
    rw [he]; exact Weighted.schmidt_zero

/-- Johnston's qubit APPT/separability-from-spectrum equivalence in the
strong, physical sense: every genuine unitary orbit has a product ensemble. -/
theorem qubit_iff_absolute_products {R : Op 2 n} : APPT R ↔ AbsoluteProducts R :=
  ⟨fun h U hU => qubit_one (h.conjugate hU),AbsoluteProducts.appt⟩

theorem qubit_orbit_ensemble {R : Op 2 n} (ha : APPT R) {U : Op 2 n}
    (hu : U ∈ unitaryGroup (Space 2 n) ℂ) :
    ∃ (k:ℕ) (a : Fin k → Fin 2 → ℂ) (b : Fin k → Fin n → ℂ),
      U*R*Uᴴ=∑ i, proj (a i) ⊗ₖ proj (b i) :=
  one_iff_products.mp (qubit_iff_absolute_products.mp ha U hu)
end SN2.QA
#print axioms SN2.QA.qubit_iff_absolute_products
#print axioms SN2.QA.qubit_orbit_ensemble
