import SN2.Bridges
import SN2.Qutrit
import SN2.Corollaries
import SN2.PTTests
import SN2.SlotCounts

/-! Formalization of the December 24 manuscript. See STATUS.md for
the remaining hypotheses and the direct alternatives in SN2.Reduction. -/

theorem SN2.theorem3_of_qubit_and_bridges (q : SN2.QubitSeparation)
    (b : SN2.BoardFormula) (s : SN2.SlotConstruction) : SN2.MainTheorem :=
  SN2.theorem3_of_bridges (SN2.qutrit_of_qubit q) b s
