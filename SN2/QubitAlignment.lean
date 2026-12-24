import SN2.QubitControlled
import SN2.QubitBlockCriterion

/-! Algebraic endgame for Johnston's two-row argument. The only hypothesis
left below is a variational alignment statement for arbitrary *positive definite*
operators; it contains no partial transpose, separation, or witness pairing. -/
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace SN2.QA
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem rescale {B : QC.Mat J} {k s : ℝ} (hk : 0<k)
    (hs : (s • (1 : QC.Mat J) - Bᴴ*B).PosSemidef) (hsk : s ≤ k^2) :
    ((1 : QC.Mat J) - (k⁻¹ • B)ᴴ * (k⁻¹ • B)).PosSemidef := by
  have hI : ((k^2-s) • (1 : QC.Mat J)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr hsk)
  have hbig := hI.add hs
  have he : (k^2 - s) • (1 : QC.Mat J) + (s • 1 - Bᴴ * B) = k^2 • 1 - Bᴴ * B := by
    rw [sub_smul]
    abel
  rw [he] at hbig
  have hsmall := hbig.smul (show 0 ≤ k⁻¹*k⁻¹ by positivity)
  convert hsmall using 1
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_smul,smul_smul]
  rw [show k⁻¹ * k⁻¹ * k ^ 2 = 1 by field_simp]
  simp

/-- Purely geometric alignment data for a native two-row matrix, in actual
compatible coordinates. The first unitary is a change of frame; the second is
a Bob control. The five scalar/block inequalities explicitly say what the
minimizing diagonal vectors and the norming crossed vector pair have to do. -/
structure Aligned {n : ℕ} (R : Op 2 n) where
  V : Op 2 n
  U : QC.Mat (Fin n)
  x : Fin 2 → ℂ
  y : Fin 2 → ℂ
  A : QC.Mat (Fin n)
  B : QC.Mat (Fin n)
  C : QC.Mat (Fin n)
  u : Fin n → ℂ
  v : Fin n → ℂ
  a : ℝ
  c : ℝ
  hV : V ∈ unitaryGroup _ ℂ
  hU : U ∈ unitaryGroup _ ℂ
  blocks : QC.rows (V*R*Vᴴ) = fromBlocks A B Bᴴ C
  orig : R = QB.four x y A B Bᴴ C
  ua : u ∈ unitVec (Fin n)
  uv : v ∈ unitVec (Fin n)
  apos : 0<a
  cpos : 0<c
  Afloor : (A - a • (1 : QC.Mat (Fin n))).PosSemidef
  Cfloor : (C - c • (1 : QC.Mat (Fin n))).PosSemidef
  amin : (star u ⬝ᵥ A *ᵥ u).re = a
  cmin : (star v ⬝ᵥ C *ᵥ v).re = c
  bnorm : (Complex.normSq (star v ⬝ᵥ (U*B*U) *ᵥ u) • (1 : QC.Mat (Fin n)) - Bᴴ*B).PosSemidef

theorem Aligned.floor {n : ℕ} {R : Op 2 n} (h : Aligned R) (ha : APPT R) : QB.HasFloor R := by
  let k := Real.sqrt h.a * Real.sqrt h.c
  have hk : 0<k := mul_pos (Real.sqrt_pos.2 h.apos) (Real.sqrt_pos.2 h.cpos)
  have har := Real.sq_sqrt h.apos.le
  have hcr := Real.sq_sqrt h.cpos.le
  have hk2 : k^2=h.a*h.c := by dsimp [k]; rw [mul_pow,har,hcr]
  have hs := QC.appt_cross_bound (ha.conjugate h.hV) h.blocks h.hU h.u h.v
  rw [h.amin,h.cmin,← hk2] at hs
  refine ⟨h.x,h.y,Real.sqrt h.a,Real.sqrt h.c,h.A,h.C,k⁻¹ • h.B,?_,?_,?_,
    rescale hk h.bnorm hs⟩
  · change R = QB.four h.x h.y h.A (k • (k⁻¹ • h.B)) (k • (k⁻¹ • h.B)ᴴ) h.C
    simpa [Matrix.conjTranspose_smul,smul_smul,hk.ne'] using h.orig
  · simpa only [har] using h.Afloor
  · simpa only [hcr] using h.Cfloor

def GeometricAlignment : Prop :=
  ∀ {n : ℕ}, 3≤n → ∀ {R : Op 2 n}, R.PosDef → Nonempty (Aligned R)

theorem qubit_of_alignment (h : GeometricAlignment) : QubitSeparation :=
  by
    apply QB.qubitSeparation_of_floor
    intro n hn R ha hp
    exact (h hn hp).some.floor ha

theorem qutrit_of_alignment (h : GeometricAlignment) : QutritInput :=
  qutrit_of_qubit (qubit_of_alignment h)
end SN2.QA
#print axioms SN2.QA.qutrit_of_alignment
