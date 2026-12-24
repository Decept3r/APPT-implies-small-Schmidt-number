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
theorem SN2.main : SN2.MainTheorem :=
  SN2.theorem3_of_qubit SN2.QA.qubitSeparation_proved
