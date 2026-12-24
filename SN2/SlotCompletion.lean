import SN2.CliqueTests
import SN2.Qutrit

/-! Full analytic Appendix A slot construction. This closes precisely
the APPTTestsInput obligation without a spectral-assignment assumption. -/
namespace SN2
noncomputable section

theorem slotConstruction : SlotConstruction := by
  intro m n hm hn a ha h0 hp ht k hk
  obtain ⟨c,hc,⟨fr⟩⟩ := ChainSlots.ofBasisTests hm hn ha h0 hp ht k hk
  exact ⟨c,hc,⟨fr.toStateData (by omega)
    (ChainSlots.cliqueTests_of_basis hm hn ha ht hc.le k hk)⟩⟩

theorem apptTestsInput : APPTTestsInput :=
  tests_of_slots slotConstruction

/-- Theorem 3 with only the low-dimensional and higher-order witness
inputs outstanding. The entire normalized spectral assignment and
analytic clipping argument is now unconditional. -/
theorem theorem3_of_qubit_and_orders (q : QubitSeparation) (g : OrderFiveInput) :
    MainTheorem :=
  theorem3_of_inputs (qutrit_of_qubit q) g apptTestsInput

end
end SN2
