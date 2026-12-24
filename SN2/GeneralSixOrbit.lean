import SN2.ExteriorMatrix
import SN2.OrbitMean
import SN2.YoungStaircase
import SN2.GeneralSpectralCone

/-! Assembly of the all-orders determinant test: an actual basis element
of any nonzero invariant subspace may be tested on the entire local orbit
by the original k-block-positive witness. -/
open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SN2.Exterior
variable {m n r k : ℕ}

def InvariantBoard (m n r : ℕ) : Prop :=
  ∀ V : Submodule ℂ (Subsets (Space m n) r → ℂ), V ≠ ⊥ →
    (∀ g, ∀ x∈V, ((localRepresentation m n r g) : Matrix _ _ ℂ) *ᵥ x ∈ V) →
      ∃ s, Board s.val ∧ Pi.single s (1:ℂ) ∈ V

/-- Every exterior rotation of the *actual* given witness has a
nonnegative diagonal at every small genuine board. -/
theorem rotated_board_nonneg {W : Op m n} (hw : W.IsHermitian) (hb : RankBlockPositive k W)
    (hr : r < (k+2).choose 2) (s : Subsets (Space m n) r) (hs : Board s.val)
    (g : unitaryGroup (Fin m) ℂ × unitaryGroup (Fin n) ℂ) :
    0 ≤ quad (OrbitMean.rot ((localRepresentation m n r) g) (exterior W r)) (Pi.single s 1) := by
  have hcard : s.val.card=r := (mem_powersetCard.mp s.property).2
  let A : Matrix (Fin m) (Fin m) ℂ := g.1.val
  let B : Matrix (Fin n) (Fin n) ℂ := g.2.val
  have h := young_staircase_det hs (show s.val.card < (k+2).choose 2 by rwa [hcard]) Aᴴ Bᴴ W hw hb
  rw [←exterior_orbit_entry W Aᴴ Bᴴ s] at h
  rw [←conjTranspose_kronecker,exterior_adjoint,conjTranspose_conjTranspose] at h
  rw [quad, mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct,one_mul]
  change 0 ≤ ((exterior (A ⊗ₖ B) r * exterior W r * (exterior (A ⊗ₖ B) r)ᴴ) s s).re
  exact h

/-- The original, unscaled, arbitrary finite Hermitian k-block-positive
witness has a nonnegative elementary symmetric coefficient at this order
once every nonzero invariant subspace has a genuine Young basis ray. -/
theorem elem_from_invariant_board (hm : InvariantBoard m n r) {W : Op m n}
    (hw : W.IsHermitian) (hb : RankBlockPositive k W) (hr : r < (k+2).choose 2) :
    0 ≤ elem hw.eigenvalues₀ univ r := by
  rw [←exterior_trace hw r]
  apply OrbitMean.trace_of_invariant_tests (localRepresentation m n r) _ (exterior_hermitian hw r)
  intro V hV hG
  obtain ⟨s,hs,hmem⟩ := hm V hV hG
  refine ⟨Pi.single s 1,hmem,?_,rotated_board_nonneg hw hb hr s hs⟩
  intro hz
  have e := congrFun hz s
  simpa using e

theorem shrink_to_witnessCone (h : ∀ r, r < (k+2).choose 2 → InvariantBoard m n r) :
    Weighted.WitnessCone k ((k+2).choose 2-1) m n := by
  intro W hw hb _ r hr
  have hc : 0<(k+2).choose 2 := Nat.choose_pos (by omega)
  exact elem_from_invariant_board (h r (by omega)) hw
    (fun x hx => hb x ((Weighted.rank_iff_matrix x).mpr hx)) (by omega)

end SN2.Exterior
