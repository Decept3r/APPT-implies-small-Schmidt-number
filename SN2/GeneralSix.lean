import SN2.GeneralSixOrbit
import SN2.ExteriorBoardRay

/-! The manuscript's Theorem 6 in every finite local dimension and exterior
degree. The proof uses genuine two-shore local-unitary orbits; no Howe-duality,
Schur-positivity or averaging axiom is assumed. -/
open Matrix Finset
noncomputable section
namespace SN2
variable {m n k r : ℕ}

/-- For every finite complex bipartite k-block-positive Hermitian witness,
all elementary symmetric functions strictly below the triangular threshold
are nonnegative. The trace is not normalized. -/
theorem theorem6 {W : Op m n} (hw : W.IsHermitian) (hb : Weighted.BlockPos k W)
    (hr : r < (k+2).choose 2) : 0 ≤ elem hw.eigenvalues₀ univ r :=
  Exterior.elem_from_invariant_board Exterior.invariant_board hw
    (fun x hx => hb x ((Weighted.rank_iff_matrix x).mpr hx)) hr

/-- The same statement in simultaneous closed Gårding-cone form. -/
theorem theorem6_gamma {W : Op m n} (hw : W.IsHermitian) (hb : Weighted.BlockPos k W) :
    InGamma hw.eigenvalues₀ univ ((k+2).choose 2 - 1) := by
  have h : 0 < (k+2).choose 2 := Nat.choose_pos (by omega)
  intro j hj; exact theorem6 hw hb (by omega)

theorem Weighted.witnessCone_verified : Weighted.WitnessCone k ((k+2).choose 2-1) m n :=
  fun hw hb _ => theorem6_gamma hw hb

end SN2
#print axioms SN2.theorem6
#print axioms SN2.Weighted.witnessCone_verified
