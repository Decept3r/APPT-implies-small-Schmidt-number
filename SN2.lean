import SN2.Bridges
import SN2.Qutrit
import SN2.Corollaries
import SN2.PTTests
import SN2.SlotCounts
import SN2.SlotCompletion
import SN2.OrderFive
import SN2.WeightedHomogeneous
import SN2.GeneralSpectralCone
import SN2.SpectralConsequences
import SN2.YoungStaircase
import SN2.QubitComplete
import SN2.GammaBall
import SN2.GammaVariational
import SN2.GammaBallComplete
import SN2.SharpPerturbation
import SN2.QubitAbsolute
import SN2.FiniteBoardFormula
import SN2.PurityBound
import SN2.PrincipalRankBounds
import SN2.Example14
import SN2.Cor10Pencil
import SN2.Cor10Application
import SN2.Cor10Sharp
import SN2.GeneralSixConsequences
import SN2.GeneralSixBounds
import SN2.NativeCorollaries
import SN2.SharpEquivalences
import SN2.GammaConvexInduction
import SN2.ExactCor10
import SN2.NormalizedEnsemble
import SN2.SchurPropagation
import SN2.SchurPurity

/-! Formalization of the December 24 manuscript. See STATUS.md for
the verified coverage and historical intermediate reductions. -/

theorem SN2.theorem3_of_qubit_and_bridges (q : SN2.QubitSeparation)
    (b : SN2.BoardFormula) (s : SN2.SlotConstruction) : SN2.MainTheorem :=
  SN2.theorem3_of_bridges (SN2.qutrit_of_qubit q) b s

/-- The high-dimensional analytic proof is complete; only the classical
qubit-qudit APPT duality remains as an argument to this intermediate theorem. -/
theorem SN2.theorem3_of_qubit (q : SN2.QubitSeparation) : SN2.MainTheorem :=
  SN2.theorem3_of_qubit_and_orders q SN2.orderFive_verified

/-- Theorem 3 of the December 24, 2026 manuscript: every absolutely PPT
operator has Schmidt number at most two in every global orientation.
All inputs are proved in this project. -/
theorem SN2.main_finite_order : SN2.MainTheorem :=
  SN2.theorem3_of_qubit SN2.QA.qubitSeparation_proved

/-- The higher-order witness input also follows from the all-dimensional,
all-degree exterior highest-weight proof of the paper's Theorem 6. -/
theorem SN2.orderFive_from_general : SN2.OrderFiveInput := by
  intro m n _ _ W hw hb _ _ r _ hr
  have h : SN2.Weighted.BlockPos 2 W := fun x hx =>
    hb x ((SN2.Weighted.rank_two_iff x).mp hx)
  exact SN2.theorem6 hw h (by change r < (4:ℕ).choose 2; rw [show (4:ℕ).choose 2 = 6 by decide]; omega)

/-- The paper's main theorem. Uses the general analytic Theorem 6, the
unconditional small-dimension proof, and the exact analytic Lemmas 15–16.
The finite order-five construction remains an independently verified route. -/
theorem SN2.main : SN2.MainTheorem :=
  SN2.theorem3_of_inputs SN2.QA.qutritInput_proved SN2.orderFive_from_general
    SN2.apptTestsInput
