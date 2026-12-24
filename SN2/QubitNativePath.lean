import SN2.QubitFrame
import SN2.QubitEuclidean
import SN2.QubitRayleigh
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.UnitInterval

/-! Parameter-dependent Johnston overlaps for the genuine local qubit rotation.
The overlap uses one right singular extremizer. It needs no division, so is
continuous even if the off-diagonal block vanishes along the path. -/
open Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder
noncomputable section
namespace SN2.QP
variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev Vect (J : Type*) [Fintype J] := EuclideanSpace ℂ J
abbrev RightRay (B : QC.Mat J) := QubitFiber.maxRay (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) (Bᴴ*B))
abbrev MinRay (A : QC.Mat J) := QubitFiber.maxRay (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) (-A))
def score (B : QC.Mat J) (a v r : Vect J) : ℝ :=
  ‖inner ℂ a (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) B r)‖ - ‖Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) B r‖ * ‖inner ℂ r v‖

/-- Common continuous scalar of a norming right ray and its true image. -/
theorem continuous_score : Continuous (fun z : QC.Mat J × Vect J × Vect J × Vect J =>
    score z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have hd := Matrix.continuous_uncurry_toEuclideanCLM (n:=J) (𝕜:=ℂ)
  have hp : Continuous (fun z : QC.Mat J × Vect J × Vect J × Vect J => (z.1,z.2.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have he := hd.comp hp
  have ca : Continuous (fun z : QC.Mat J × Vect J × Vect J × Vect J => z.2.1) :=
    continuous_fst.comp continuous_snd
  have cv : Continuous (fun z : QC.Mat J × Vect J × Vect J × Vect J => z.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have cr : Continuous (fun z : QC.Mat J × Vect J × Vect J × Vect J => z.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact (ca.inner he).norm.sub (he.norm.mul (cr.inner cv).norm)

theorem continuous_ray_eval {P : Type*} [TopologicalSpace P] {T : P → QC.Mat J}
    (hc : Continuous T) : Continuous
    (fun z:P × Vect J => (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) (T z.1)).reApplyInnerSelf z.2) := by
  have hev := Matrix.continuous_uncurry_toEuclideanCLM (n:=J) (𝕜:=ℂ)
  have hp : Continuous (fun z : P × Vect J => (T z.1,z.2)) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  have he := hev.comp hp
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply]
  exact Complex.continuous_re.comp (he.inner continuous_snd)

def ReciprocalRight (J : Type*) [Fintype J] [DecidableEq J] : Prop :=
  ∀ (B : QC.Mat J) (a v : Vect J), ∀ r ∈ RightRay B,
    ∃ r' ∈ RightRay (-Bᴴ), score (-Bᴴ) v a r'= -score B a v r

/-- A true jointly aligned rotation and triple, with the adjoint-reversal
fact separated as elementary one-matrix singular-value algebra. -/
theorem native_zero [Nonempty J] (reversal : ReciprocalRight J)
    {R : QC.Mat (Fin 2 × J)} (hp : R.PosDef) :
    ∃ t : unitInterval, ∃ a ∈ MinRay (QF.A R t), ∃ v ∈ MinRay (QF.C R t),
      ∃ r ∈ RightRay (QF.B R t), score (QF.B R t) a v r = 0 := by
  let A : unitInterval → QC.Mat J := fun t => QF.A R t
  let B : unitInterval → QC.Mat J := fun t => QF.B R t
  let C : unitInterval → QC.Mat J := fun t => QF.C R t
  have ca : Continuous A := (QF.continuous_block R 0 0).comp continuous_subtype_val
  have cb : Continuous B := (QF.continuous_block R 0 1).comp continuous_subtype_val
  have cc : Continuous C := (QF.continuous_block R 1 1).comp continuous_subtype_val
  have cab : Continuous (fun p => (B p)ᴴ * B p) := cb.matrix_conjTranspose.matrix_mul cb
  have ha (p : unitInterval) : IsSelfAdjoint (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) (-A p)) := by
    exact QA.act_self (QF.A_pd hp p).isHermitian.neg
  have hh (p : unitInterval) : IsSelfAdjoint (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) ((B p)ᴴ*B p)) := by
    exact QA.act_self (isHermitian_conjTranspose_mul_self (B p))
  have hc (p : unitInterval) : IsSelfAdjoint (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) (-C p)) := by
    exact QA.act_self (QF.C_pd hp p).isHermitian.neg
  let g := fun z : unitInterval × Vect J × Vect J × Vect J => score (B z.1) z.2.1 z.2.2.1 z.2.2.2
  have cp : Continuous (fun z : unitInterval × Vect J × Vect J × Vect J => (B z.1,z.2)) :=
    (cb.comp continuous_fst).prodMk continuous_snd
  have ccg := (continuous_score (J:=J)).comp cp
  have cg : Continuous g := ccg
  have ba : A 1=C 0 := QF.A_one R
  have bc : C 1=A 0 := QF.C_one R
  have bb : B 1= -(B 0)ᴴ := QF.B_one hp.isHermitian
  let aOp : unitInterval → Vect J →L[ℂ] Vect J := fun p => QA.act (-A p)
  let cOp : unitInterval → Vect J →L[ℂ] Vect J := fun p => QA.act (-C p)
  let bOp : unitInterval → Vect J →L[ℂ] Vect J := fun p => QA.act ((B p)ᴴ*B p)
  have cAa := continuous_ray_eval (P:=unitInterval) (J:=J) (T:=fun p => -A p) ca.neg
  have cCc := continuous_ray_eval (P:=unitInterval) (J:=J) (T:=fun p => -C p) cc.neg
  have cBb := continuous_ray_eval (P:=unitInterval) (J:=J) (T:=fun p => (B p)ᴴ*B p) cab
  have hresult := QubitFiber.triple_rayleigh_zero (P:=unitInterval) (E:=Vect J) (D:=Vect J)
    aOp cOp bOp ha hc hh cAa cCc cBb g cg 0 1
  apply hresult
  intro u hu v hv r hr
  obtain ⟨r',hr',he⟩ := reversal (B 0) u v r hr
  refine ⟨v,?_,u,?_,r',?_,?_⟩
  · change v ∈ MinRay (A 1)
    rw [ba]
    exact hv
  · change u ∈ MinRay (C 1)
    rw [bc]
    exact hu
  · change r' ∈ RightRay (B 1)
    rw [bb]
    exact hr'
  · change score (B 1) v u r' = -score (B 0) u v r
    rw [bb]
    exact he

end SN2.QP
#print axioms SN2.QP.native_zero
