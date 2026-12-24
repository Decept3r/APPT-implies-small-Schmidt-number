import SN2.QubitNativePath
import SN2.QubitEndpoint
import SN2.QubitInterior

/-! Construct the two actual local unitaries in the two-row criterion and
close the dimension-three input without a cited axiom. -/
open Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder
noncomputable section
namespace SN2.QA

theorem exists_aligned_pos {n : ℕ} (hn : 0<n) {R : Op 2 n} (hR : R.PosDef) :
    Nonempty (Aligned R) := by
  let : NeZero n := ⟨by omega⟩
  have rev : QP.ReciprocalRight (Fin n) := by
    intro B a v r hr
    exact QubitFiber.overlap_flip_matrix B a v hr
  obtain ⟨t,u,hu,v,hv,r,hr,hscore⟩ := QP.native_zero rev hR
  let A := QF.A R t
  let B := QF.B R t
  let C := QF.C R t
  have haf := min_floor (QF.A_pd hR t) hu
  have hcf := min_floor (QF.C_pd hR t) hv
  obtain ⟨U,hU,hprice⟩ := interior_control (B:=B) hu.1 hv.1 hr (sub_eq_zero.mp hscore)
  exact ⟨{ V := QF.localU t
           U := U
           x := QF.basisRow t 0
           y := QF.basisRow t 1
           A := A
           B := B
           C := C
           u := u.ofLp
           v := v.ofLp
           a := (star u.ofLp ⬝ᵥ A *ᵥ u.ofLp).re
           c := (star v.ofLp ⬝ᵥ C *ᵥ v.ofLp).re
           hV := QF.localU_unitary t
           hU := hU
           blocks := QF.rows_state hR.isHermitian t
           orig := QF.original hR.isHermitian t
           ua := ofLp_unit hu.1
           uv := ofLp_unit hv.1
           apos := haf.1
           cpos := hcf.1
           Afloor := haf.2
           Cfloor := hcf.2
           amin := rfl
           cmin := rfl
           bnorm := hprice }⟩

theorem geometricAlignment_proved : GeometricAlignment := by
  intro n hn R hR
  exact exists_aligned_pos (by omega) hR

theorem qubitSeparation_proved : QubitSeparation :=
  qubit_of_alignment geometricAlignment_proved

theorem qutritInput_proved : QutritInput :=
  qutrit_of_alignment geometricAlignment_proved

end SN2.QA
#print axioms SN2.QA.qutritInput_proved
