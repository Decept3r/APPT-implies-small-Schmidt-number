import SN2.QubitBlockEqual

/-! The qubit matrix-noise criterion (Johnston 2013, Lemma 1), on the manuscript's
actual unnormalized real trace pairing. Joint block-floor alignment is isolated explicitly. -/
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace SN2.QB
set_option maxHeartbeats 1800000
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

theorem equal_contraction (x y : I → ℂ) {B : Mat J}
    (h : ((1 : Mat J)-Bᴴ*B).PosSemidef) :
    Sep (four x y (1 : Mat J) B Bᴴ (1 : Mat J)) := by
  apply equal_diag
  letI := (isUnit_one : IsUnit (1 : Mat J)).invertible
  apply (Matrix.PosDef.fromBlocks₁₁ B (1 : Mat J) Matrix.PosDef.one).mpr
  simpa using h

theorem scalar_floor (x y : I → ℂ) (r t : ℝ) {A C B : Mat J}
    (ha : (A-r^2 • (1 : Mat J)).PosSemidef)
    (hc : (C-t^2 • (1 : Mat J)).PosSemidef)
    (hb : ((1 : Mat J)-Bᴴ*B).PosSemidef) :
    Sep (four x y A ((r*t : ℝ) • B) ((r*t : ℝ) • Bᴴ) C) := by
  have ee : four x y A ((r*t : ℝ) • B) ((r*t : ℝ) • Bᴴ) C =
      (ketBra x ⊗ₖ (A-r^2 • (1 : Mat J))) + (ketBra y ⊗ₖ (C-t^2 • (1 : Mat J))) +
      four ((r:ℂ) • x) ((t:ℂ) • y) (1 : Mat J) B Bᴴ 1 := by
    ext p q
    simp only [four,ketBra,Matrix.of_apply,Matrix.kroneckerMap_apply,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul,
      map_mul,Complex.conj_ofReal,Complex.ofReal_pow,Complex.ofReal_mul]
    ring
  rw [ee]
  exact ((sep_product (ket_pos x) ha).add (sep_product (ket_pos y) hc)).add
    (equal_contraction _ _ hb)

/-- NB: no separability or witness pairing appears in this input. It asks for actual
two diagonal lower floors and one rescaled matrix contraction in a common local frame. -/
def HasFloor {n : ℕ} (R : Op 2 n) : Prop :=
  ∃ (x y : Fin 2 → ℂ) (r t : ℝ) (A C B : Mat (Fin n)),
    R = four x y A ((r*t : ℝ) • B) ((r*t : ℝ) • Bᴴ) C ∧
    (A-r^2 • (1 : Mat (Fin n))).PosSemidef ∧
    (C-t^2 • (1 : Mat (Fin n))).PosSemidef ∧
    ((1 : Mat (Fin n))-Bᴴ*B).PosSemidef

theorem HasFloor.nonnegative {n : ℕ} {R Y : Op 2 n}
    (h : HasFloor R) (hy : ProductPositive Y) : 0 ≤ pair Y R := by
  obtain ⟨x,y,r,t,A,C,B,rfl,ha,hc,hb⟩ := h
  exact scalar_floor x y r t ha hc hb Y hy

theorem qubitSeparation_of_floor (h : ∀ {n : ℕ}, 3 ≤ n → ∀ {R : Op 2 n},
    APPT R → R.PosDef → HasFloor R) : QubitSeparation :=
  by
    intro n hn R Y ha hp hw hy
    exact (h hn ha hp).nonnegative hy

theorem qutritInput_of_floor (h : ∀ {n : ℕ}, 3 ≤ n → ∀ {R : Op 2 n},
    APPT R → R.PosDef → HasFloor R) : QutritInput :=
  qutrit_of_qubit (qubitSeparation_of_floor h)

end SN2.QB
#print axioms SN2.QB.scalar_floor
#print axioms SN2.QB.qutritInput_of_floor
