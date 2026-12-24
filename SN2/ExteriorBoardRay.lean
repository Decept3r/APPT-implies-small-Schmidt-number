import SN2.ExteriorAmplitude
import SN2.WordLie

/-! Every genuine invariant subspace of the local unitary exterior representation
contains a standard Young-board basis vector. This combines signed word transport,
complex matrix-unit differentiation, simultaneous weight selection and the
pointwise two-shore highest-word argument, without external Howe duality. -/
open Matrix
noncomputable section
namespace SN2.Exterior
variable {m n r : ℕ}

theorem invariant_board (V : Submodule ℂ (Subsets (Space m n) r → ℂ)) (hv : V≠⊥)
    (hin : ∀ g, ∀x∈V, (localRepresentation m n r g : ExtMat m n r) *ᵥ x ∈ V) :
    ∃ s, Board s.val ∧ Pi.single s (1:ℂ) ∈V := by
  apply invariant_board_of_units V hv
  · intro f hf a b
    apply WordLie.row_mem (V.map (amplitudeLin m n r)) f _ a b
    intro u
    exact amplitude_invariance V hin f hf u 1
  · intro f hf a b
    apply WordLie.col_mem (V.map (amplitudeLin m n r)) f _ a b
    intro u
    exact amplitude_invariance V hin f hf 1 u
end SN2.Exterior
#print axioms SN2.Exterior.invariant_board
