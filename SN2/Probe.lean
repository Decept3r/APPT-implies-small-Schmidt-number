import SN2.Scalar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Appendix A, page 19. Vertices index the first m-1 gaps and the last
m-1 square slots. Edges index the remaining product slots. -/
open Finset
noncomputable section
namespace SN2
set_option maxHeartbeats 1000000

def excess (y w : ℝ) := max (y-w) 0

theorem excess_nonneg (y w : ℝ) : 0 ≤ excess y w := le_max_right _ _

theorem raise_cost {m w r y : ℝ} (hm : 4 ≤ m) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hy : w+r ≤ y) (hcut : 0 < r → 1 ≤ 2*w*(Real.sqrt m+1)) :
    (max y (Real.sqrt r) - y)^2 ≤ 2*w*(Real.sqrt m-1)*r := by
  have hs : 0 ≤ Real.sqrt m-1 := by linarith [sqrt_dim hm]
  rcases le_total (Real.sqrt r) y with h | h
  · rw [max_eq_left h, sub_self, zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [max_eq_right h]
  by_cases hr0 : r = 0
  · simp only [hr0, Real.sqrt_zero] at h hy ⊢
    rw [show y = 0 by linarith]
    norm_num
  have hy0 : 0 ≤ y := by linarith
  linarith only [Real.sq_sqrt hr, mul_nonneg hy0 (sub_nonneg.mpr h),
    pow_le_pow_left₀ (by positivity) hy 2, sq_nonneg (w-r),
    mul_le_mul_of_nonneg_right (hcut (lt_of_le_of_ne hr (Ne.symm hr0))) hr]

theorem clique_cost {m k h : ℝ} (hs : (k-2)^2 ≤ 2*h) (hm : 4 ≤ m) :
    2*k*(Real.sqrt m-1) ≤ h + 2*(m-1) := by
  linarith only [hs, sq_nonneg (k-2*Real.sqrt m), Real.sq_sqrt (show 0 ≤ m by linarith)]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def liftAt (s : Finset V) (y : V → ℝ) (r : ℝ) (i : V) :=
  if i ∈ s then max (y i) (Real.sqrt r) else y i

/-- A single APPT test family. The coefficient of the smallest eigenvalue is 4.
The functions l and b give the endpoints assigned to each product slot. -/
def Probe (v : ℝ) (y d : V → ℝ) (g : E → ℝ) (l b : E → V) : Prop :=
  ∀ z : V → ℝ, (∀ i, 0 ≤ z i) →
    (∑ i, (2*y i*z i - d i*(z i)^2)) + ∑ e, g e*z (l e)*z (b e) ≤ 4*v

theorem eq16 {m v p w r : ℝ} {y d : V → ℝ} {g : E → ℝ} {l b : E → V}
    (hm : 4 ≤ m) (hdim : (Fintype.card V : ℝ) = m-1)
    (hw : 0 ≤ w) (hp : p-1 ≤ w) (hr : 0 ≤ r)
    (hcut : 0 < r → 1 ≤ 2*w*(Real.sqrt m+1))
    (hy : ∀ i, w+r ≤ y i) (hd : ∀ i, d i ≤ 1) (hg : ∀ e, 0 ≤ g e)
    (he : ∀ e, excess (g e) w ≤ r) (hf : ∀ i, excess (p-d i) w ≤ r)
    (s : Finset V) (hs : ((s.card : ℝ)-2)^2 ≤ 2*((univ.filter fun e => w < g e).card : ℝ))
    (ha : ∀ e, w < g e → l e ∈ s ∧ b e ∈ s)
    (hb : ∀ i, w < p-d i → i ∈ s) (hprobe : Probe v y d g l b) :
    (m-1)*w^2 + ((∑ i, (excess (y i) w)^2) + (∑ e, (excess (g e) w)^2) +
      ∑ i, (excess (p-d i) w)^2) ≤ 4*v := by
  let z := liftAt s y r
  have hz : ∀ i, 0 ≤ z i := by
    intro i
    have hy0 : 0 ≤ y i := by linarith [hy i]
    unfold z liftAt
    split
    · exact hy0.trans (le_max_left _ _)
    · exact hy0
  have hl : ∀ i ∈ s, Real.sqrt r ≤ z i := by
    intro i hi
    simp only [z, liftAt, hi, ↓reduceIte, le_max_right]
  have hc : (∑ i, (z i-y i)^2) ≤
      (((univ.filter fun e => w < g e).card : ℝ) + 2*(m-1))*w*r := by
    calc
      _ = ∑ i ∈ s, (z i-y i)^2 := by
        symm
        apply sum_subset (subset_univ s)
        intro i _ hi
        simp [z,liftAt,hi]
      _ ≤ ∑ _i ∈ s, 2*w*(Real.sqrt m-1)*r := by
        apply sum_le_sum
        intro i hi
        simpa only [z, liftAt, hi, ↓reduceIte] using raise_cost hm hw hr (hy i) hcut
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_right (clique_cost hs hm) (mul_nonneg hw hr)]
  have hsquares : ∀ i, (excess (p-d i) w)^2 ≤ (1-d i)*(z i)^2 := by
    intro i
    have hd0 := sub_nonneg.mpr (hd i)
    by_cases h : w < p-d i
    · have h1 : excess (p-d i) w ≤ 1-d i :=
        max_le (by linarith) hd0
      have h2 : r ≤ (z i)^2 := by
        simpa only [Real.sq_sqrt hr] using pow_le_pow_left₀ (Real.sqrt_nonneg r) (hl i (hb i h)) 2
      rw [sq (excess _ _)]
      exact mul_le_mul h1 ((hf i).trans h2) (excess_nonneg _ _) hd0
    · rw [excess, max_eq_right (by linarith : p-d i-w ≤ 0), zero_pow (by decide : 2 ≠ 0)]
      positivity
  have hhead := sum_le_sum (s := univ) (fun i _ =>
    show w^2 + 2*w*r + (excess (y i) w)^2 + (excess (p-d i) w)^2 ≤
      (2*y i*z i - d i*(z i)^2) + (z i-y i)^2 from by
        have hy' := hy i
        rw [show excess (y i) w = y i-w from max_eq_left (by linarith)]
        linarith only [hsquares i, mul_le_mul_of_nonneg_left hy' hw])
  have hedge := sum_le_sum (s := univ) (fun e _ =>
    show (excess (g e) w)^2 + (if w < g e then w*r else 0) ≤
      g e*z (l e)*z (b e) from by
        split
        next h =>
          have hz2 : r ≤ z (l e)*z (b e) := by
            rw [← Real.sq_sqrt hr, sq]
            exact mul_le_mul (hl _ (ha e h).1) (hl _ (ha e h).2)
              (Real.sqrt_nonneg _) (hz _)
          have he' := he e
          rw [excess, max_eq_left (by linarith : 0 ≤ g e-w)] at he' ⊢
          linarith only [mul_le_mul_of_nonneg_left hz2 (hg e),
            mul_le_mul_of_nonneg_left he' (show 0 ≤ g e-w by linarith)]
        next h =>
          rw [excess, max_eq_right (by linarith : g e-w ≤ 0), zero_pow (by decide : 2 ≠ 0), add_zero]
          exact mul_nonneg (mul_nonneg (hg e) (hz _)) (hz _))
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hdim] at hhead
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at hedge
  linarith only [hhead, hedge, hc, hprobe z hz]

end SN2
