import SN2.YoungColumns
import SN2.WickDeterminant

/-! Real positivity of the actual finite Wick quadrature applied to each
board. Six labels accommodate all shapes even on a four-dimensional shore. -/
namespace SN2.YoungFinite
noncomputable section
open Matrix Finset SN2.Wick
open scoped ComplexOrder MatrixOrder
variable {r m n : ℕ}

def label (t : ℕ) : Fin 6 := ⟨t%6,Nat.mod_lt _ (by decide)⟩
def rowLabel (s : Shape r) (t : Fin r) := label (s.row t)
def colLabel (s : Shape r) (t : Fin r) := label (s.col t)
theorem label_eq {a b : ℕ} (ha : a < 6) (hb : b < 6) : label a=label b ↔ a=b := by
  constructor
  · intro h
    simpa [label,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using congrArg Fin.val h
  · rintro rfl; rfl
theorem labels_row {s : Shape r} (hr : 3 ≤ r) (hr' : r ≤ 5) (hs : s ∈ shapes r) (a b : Fin r) :
   rowLabel s a=rowLabel s b ↔ s.row a=s.row b := by
  apply label_eq <;> have H := (cut_and_labels hr hr' s hs).2 <;>
    first | exact (H a).1.trans_le (by omega) | exact (H b).1.trans_le (by omega)
theorem labels_col {s : Shape r} (hr : 3 ≤ r) (hr' : r ≤ 5) (hs : s ∈ shapes r) (a b : Fin r) :
   colLabel s a=colLabel s b ↔ s.col a=s.col b := by
  apply label_eq <;> have H := (cut_and_labels hr hr' s hs).2 <;>
    first | exact (H a).2.trans_le (by omega) | exact (H b).2.trans_le (by omega)

def boardAverage (W : Op m n) (s : Shape r) : ℂ :=
  avg (AKey m (Fin 6)) (fun a => avg (AKey n (Fin 6)) (fun b =>
    ((sampled (rowLabel s) (colLabel s) a b)ᴴ * W * sampled (rowLabel s) (colLabel s) a b).det))

theorem avg_re_nonneg {κ : Type} [Fintype κ] [DecidableEq κ]
    (f : (κ → Atom) → ℂ) (h : ∀ z, 0 ≤ (f z).re) : 0 ≤ (avg κ f).re := by
  simp only [avg,Complex.re_sum,Complex.re_ofReal_mul]
  exact Finset.sum_nonneg fun z _ => mul_nonneg (jointWeight_nonneg z) (h z)

theorem boardAverage_nonneg (hr : 3 ≤ r) (hr' : r ≤ 5) (s : Shape r) (hs : s ∈ shapes r)
    (W : Op m n) (hw : W.IsHermitian) (hb : BlockPositiveTwo W) : 0 ≤ (boardAverage W s).re := by
  apply avg_re_nonneg
  intro a
  apply avg_re_nonneg
  intro b
  exact columns_det hr hr' s hs (fun t i => point (a (i,label t))) (fun t j => point (b (j,label t))) W hw hb
end
end SN2.YoungFinite
