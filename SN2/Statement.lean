import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.IntervalCases

/-! Theorem 3, with the unnormalized conventions of Appendix B. -/
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace SN2

abbrev Space (m n : ℕ) := Fin m × Fin n
abbrev Op (m n : ℕ) := Matrix (Space m n) (Space m n) ℂ

variable {m n : ℕ}

def partialTranspose (ρ : Op m n) : Op m n :=
  Matrix.of fun i j => ρ (i.1, j.2) (j.1, i.2)

def APPT (ρ : Op m n) : Prop :=
  ρ.PosSemidef ∧ ∀ U ∈ Matrix.unitaryGroup (Space m n) ℂ,
    (partialTranspose (U * ρ * Uᴴ)).PosSemidef

def RankLeTwo (x : Space m n → ℂ) : Prop :=
  ∃ (a c : Fin m → ℂ) (b d : Fin n → ℂ),
    ∀ i j, x (i,j) = a i * b j + c i * d j

def SchmidtLeTwo (ρ : Op m n) : Prop :=
  ∃ (r : ℕ) (x : Fin r → Space m n → ℂ),
    (∀ i, RankLeTwo (x i)) ∧ ρ = ∑ i, vecMulVec (x i) (star (x i))

def MainTheorem : Prop :=
  ∀ (m n : ℕ) (ρ : Op m n), APPT ρ →
    ∀ U ∈ Matrix.unitaryGroup (Space m n) ℂ, SchmidtLeTwo (U * ρ * Uᴴ)

theorem APPT.conjugate {ρ : Op m n} (h : APPT ρ)
    {U : Op m n} (hu : U ∈ Matrix.unitaryGroup (Space m n) ℂ) :
    APPT (U * ρ * Uᴴ) := by
  refine ⟨h.1.mul_mul_conjTranspose_same U, fun V hv => ?_⟩
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using
    h.2 (V * U) (Submonoid.mul_mem _ hv hu)

theorem rank_small (h : m ≤ 2 ∨ n ≤ 2) (x : Space m n → ℂ) : RankLeTwo x := by
  rcases h with h | h
  · let row (k : ℕ) (j : Fin n) := if hk : k < m then x (⟨k,hk⟩,j) else 0
    refine ⟨fun i => if i.val = 0 then 1 else 0, fun i => if i.val = 1 then 1 else 0,
      row 0, row 1, ?_⟩
    rintro ⟨i,hi⟩ j
    have : i ≤ 1 := by omega
    interval_cases i <;> simp [row, hi]
  · let col (k : ℕ) (i : Fin m) := if hk : k < n then x (i,⟨k,hk⟩) else 0
    refine ⟨col 0, col 1, fun j => if j.val = 0 then 1 else 0,
      fun j => if j.val = 1 then 1 else 0, ?_⟩
    rintro i ⟨j,hj⟩
    have : j ≤ 1 := by omega
    interval_cases j <;> simp [col, hj]

theorem small {ρ : Op m n} (h : ρ.PosSemidef) (hd : m ≤ 2 ∨ n ≤ 2) :
    SchmidtLeTwo ρ := by
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨Fintype.card (Space m n), fun k i => star (A ((Fintype.equivFin _).symm k) i),
    fun _ => rank_small hd _, ?_⟩
  rw [hA, star_eq_conjTranspose]
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply, ← Equiv.sum_comp (Fintype.equivFin (Space m n))]
  simp [vecMulVec]

theorem main_small (hd : m ≤ 2 ∨ n ≤ 2) (ρ : Op m n) (h : APPT ρ) :
    ∀ U ∈ Matrix.unitaryGroup (Space m n) ℂ, SchmidtLeTwo (U * ρ * Uᴴ) :=
  fun _ hu => small (h.conjugate hu).1 hd

end SN2
