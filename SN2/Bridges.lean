import SN2.Reduction
import SN2.Orientation
import SN2.Boards

/-! Alternative targets for the two higher-dimensional inputs. The
averaging identity involves arbitrary Hermitian matrices, without positivity.
The spectrum problem uses only orthonormal-basis tests. -/
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2

/-- A finite positive formula for the average in Theorem 6, equation (2).
A separate formula is needed for each size and order. -/
def BoardFormula : Prop :=
  ∀ (m n r : ℕ), 4 ≤ m → m ≤ n → 3 ≤ r → r ≤ 5 →
    ∃ (N : ℕ) (s : Fin N → Finset (Space m n)) (w : Fin N → ℝ)
      (A : Fin N → Matrix (Fin m) (Fin m) ℂ) (B : Fin N → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, Board (s i) ∧ (s i).card = r ∧ 0 ≤ w i) ∧
      ∀ (W : Op m n) (hw : W.IsHermitian), elem hw.eigenvalues₀ Finset.univ r =
        ∑ i, w i * ((boardMap (s i) (A i) (B i))ᴴ * W * boardMap (s i) (A i) (B i)).det.re

theorem orders_of_boards (H : BoardFormula) : OrderFiveInput := by
  intro m n hm hn W hw hb _ _ r hl hr
  obtain ⟨N,s,w,A,B,hs,e⟩ := H m n r hm hn hl hr
  rw [e W hw]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hs i).2.2
    (board_det hw hb (by omega) (by omega) (hs i).1 ((hs i).2.1.le.trans hr) _ _)

def BasisTests (m n : ℕ) (a : Index (Space m n) → ℝ) : Prop :=
  ∀ (y : Index (Space m n) → Space m n → ℂ),
    (∀ i j, star (y i) ⬝ᵥ y j = if i = j then 1 else 0) →
    ∀ x : Space m n → ℂ, 0 ≤ ∑ i, a i * quad (partialTranspose (proj x)) (y i)

/-- Convert a nonzero descending list satisfying the basis inequalities
into the slot assignment, normalization and clique tests from page 18. -/
def SlotConstruction : Prop :=
  ∀ {m n : ℕ}, 4 ≤ m → m ≤ n → ∀ a : Index (Space m n) → ℝ,
    Antitone a → (∀ i, 0 ≤ a i) → (∃ i, 0 < a i) → BasisTests m n a →
    ∀ k : Index (Space m n), k.val = 0 →
    ∃ c : ℝ, 0 < c ∧ Nonempty (StateData (Fin (m-1)) (Fin ((m-1).choose 2)) m
      (c*a k.rev) (fun i : Tail k => c*a i.val.rev))

theorem tests_of_slots (H : SlotConstruction) : APPTTestsInput := by
  intro m n hm hn ρ h h0
  have hn0 (i : Index (Space m n)) : 0 ≤ h.1.isHermitian.eigenvalues₀ i := by
    have he := h.1.eigenvalues_nonneg
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Space m n))) :
        Index (Space m n) ≃ Space m n) i)
    simpa only [Matrix.IsHermitian.eigenvalues,Equiv.symm_apply_apply] using he
  have hpos : ∃ i, 0 < h.1.isHermitian.eigenvalues₀ i := by
    by_contra! hh
    apply h0
    have hz (i) := le_antisymm (hh i) (hn0 i)
    exact (spectral_sum h.1.isHermitian).trans (by simp [hz])
  exact H hm hn _ h.1.isHermitian.eigenvalues₀_antitone hn0 hpos h.basis_test

theorem theorem3_of_bridges (q : QutritInput) (b : BoardFormula) (s : SlotConstruction) :
    MainTheorem :=
  theorem3_of_inputs q (orders_of_boards b) (tests_of_slots s)

end SN2
