import SN2.Corollaries
import Mathlib.Data.Fintype.Fin

/-! The literal indexed-spectral forms of Corollaries 7 and 8.
Their hypotheses are exactly elementary symmetric nonnegativity;
the witness-cone theorem supplies this hypothesis. -/
open Finset
noncomputable section
namespace SN2
set_option maxHeartbeats 1000000

/-- Corollary 7, with a zero-based index count q of discarded coordinates.
The sum is over the actual remaining tail. No sorting premise is needed. -/
theorem cor7_tail {D : ℕ} {x : Fin D → ℝ} (q : ℕ) (hq : q ≤ D)
    (hg : InGamma x univ (q+2)) :
    Real.sqrt (∑ i ∈ univ.filter (fun i : Fin D => q ≤ i.val), x i*x i) ≤
      ∑ i ∈ univ.filter (fun i : Fin D => q ≤ i.val), x i := by
  let t : Finset (Fin D) := univ.filter fun i => i.val < q
  have ht : t.card = q := by
    dsimp [t]
    rw [Fin.card_filter_val_lt,min_eq_right hq]
  have h := cor7_remaining (x:=x) (s:=univ) (t:=t) (subset_univ _)
    (by simpa [ht,Nat.add_comm] using hg)
  have e : (univ : Finset (Fin D)) \ t = univ.filter (fun i : Fin D => q ≤ i.val) := by
    ext i
    simp [t]
  rwa [e] at h

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The capped charge is exactly the manuscript's strict lower-slot sum.
At equality with the cap the omitted summand is zero. -/
theorem cappedCharge_eq_filter (x : ι → ℝ) (a : ℝ) :
    cappedCharge x a = ∑ i ∈ univ.filter (fun i => x i < a), x i*(x i-a) := by
  classical
  unfold cappedCharge
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : x i < a
  · simp [h,min_eq_left h.le]
  · simp [h,min_eq_right (le_of_not_gt h)]

/-- Corollary 8, with the literal lower-slot expression and arbitrary
trace (including its zero case). -/
theorem cor8_filtered {x : ι → ℝ} (q : ℕ) (hq : 4 ≤ q)
    (hg : InGamma x univ (q+1)) {a : ℝ} (ha : 0 ≤ a)
    (ha' : (q:ℝ)*a ≤ ∑ i,x i) :
    2*(q:ℝ)*(∑ i ∈ univ.filter (fun i => x i < a), x i*(x i-a)) ≤
      (∑ i,x i)*((∑ i,x i)-(q:ℝ)*a) := by
  let k := q-4
  have hk : k+4=q := Nat.sub_add_cancel hq
  have hk' : (k:ℝ)+4=q := by exact_mod_cast hk
  have hG : InGamma x univ (k+5) := by
    rw [show k+5=q+1 by omega]
    exact hg
  have ha'' : ((k:ℝ)+4)*a ≤ ∑ i,x i := by rwa [hk']
  have h := cor8_homogeneous k hG ha ha''
  rwa [hk',cappedCharge_eq_filter] at h

/-- Equation (7), expressed as the sum of squares of the exact negative
eigenvalues and with the denominator cleared. -/
theorem cor8_negative_square {x : ι → ℝ} (q : ℕ) (hq : 4 ≤ q)
    (hg : InGamma x univ (q+1)) :
    2*(q:ℝ)*(∑ i ∈ univ.filter (fun i => x i < 0), x i*x i) ≤
      (∑ i,x i)^2 := by
  have h1 := hg 1 (by omega)
  rw [elem_one] at h1
  have h := cor8_filtered q hq hg (a:=0) (by norm_num) (by simpa using h1)
  simpa [sq] using h

end SN2
