import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 4 and Appendix A. The final estimate is a polynomial certificate. -/
noncomputable section
namespace SN2
set_option maxHeartbeats 800000

theorem section4 {m β F t : ℝ} (hm : 4 ≤ m) (hb : 1/2 ≤ β) (hb' : β < 1)
    (hf : 4*F ≤ 1-β) (ht : 2*t^2 ≤ m*(1-β)) :
    F/β + t^2/((m-1)*(2-β)) ≤ (1-β)*(1/2 + m/(3*(m-1))) := by
  have bp : 0 < β := by linarith
  have mp : 0 < m-1 := by linarith
  have cp : 0 < 2-β := by linarith
  have aux : 0 ≤ 3*(m-1)*(2-β) - 2*m*β := by
    nlinarith [mul_nonneg (show 0 ≤ 5*m-3 by linarith) (sub_nonneg.mpr hb'.le)]
  calc
    _ ≤ ((1-β)/4)/β + (m*(1-β)/2)/((m-1)*(2-β)) :=
      add_le_add (div_le_div_of_nonneg_right (by linarith) bp.le)
        (div_le_div_of_nonneg_right (by linarith) (by positivity))
    _ ≤ _ := by
      field_simp
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hb'.le)
        (show 0 ≤ 2*β-1 by linarith)) aux]

theorem young {x y c : ℝ} (hc : 0 < c) : x*y ≤ x^2/c + c/4*y^2 := by
  field_simp
  linarith only [sq_nonneg (2*x-c*y)]

/-- Lemma 16 after clipping. R is the sum of squared excesses. -/
theorem lemma16_close {m β F t w R v p T : ℝ}
    (hm : 4 ≤ m) (hb : 0 < β) (hb' : β < 1)
    (hbudget : F/β + t^2/((m-1)*(2-β)) ≤ (1-β)*(1/2 + m/(3*(m-1))))
    (htrace : β*v + (1-β)*p - (F/β + β/4*R) - w*t ≤ T)
    (h15 : (m-1)/2*w^2 ≤ p-1/2-m/(3*(m-1)))
    (h16 : (m-1)*w^2 + R ≤ 4*v) : 0 ≤ T := by
  have hy := young (x := t) (y := w) (c := (m-1)*(2-β))
    (mul_pos (by linarith) (by linarith))
  linarith only [htrace, hbudget, hy, mul_le_mul_of_nonneg_left h15
    (sub_nonneg.mpr hb'.le), mul_le_mul_of_nonneg_left h16 hb.le]

def width (m p y : ℝ) := max (p-1) (min y (1/(2*(Real.sqrt m+1))))

theorem sqrt_dim {m : ℝ} (hm : 4 ≤ m) : 2 ≤ Real.sqrt m := by
  exact (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)

theorem eq15 {m p y : ℝ} (hm : 4 ≤ m) (hp : 1 ≤ p) (hp' : (m-1)*(p-1) ≤ 2) :
    (m-1)/2*(width m p y)^2 ≤ p-1/2-m/(3*(m-1)) := by
  have mp : 0 < m-1 := by linarith
  have hs := sqrt_dim hm
  have hs' := Real.sq_sqrt (show 0 ≤ m by linarith)
  have hp0 : 0 ≤ p-1 := by linarith
  by_cases h : min y (1/(2*(Real.sqrt m+1))) ≤ p-1
  · rw [width, max_eq_left h]
    have h1 : (m-1)/2*(p-1)^2 ≤ p-1 := by
      linarith only [mul_le_mul_of_nonneg_right hp' hp0]
    apply h1.trans
    field_simp
    linarith
  · have h0 : 0 ≤ width m p y := hp0.trans (le_max_left _ _)
    have hu : width m p y ≤ 1/(2*(Real.sqrt m+1)) := by
      rw [width, max_eq_right (le_of_not_ge h)]
      exact min_le_right _ _
    have hw : 2*(m-1)*width m p y ≤ Real.sqrt m-1 := by
      have e := (le_div_iff₀ (by positivity : 0 < 2*(Real.sqrt m+1))).mp hu
      have he : (Real.sqrt m+1)*(Real.sqrt m-1) = m-1 := by linarith
      rw [← he]
      linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ Real.sqrt m-1 by linarith)]
    have hw2 := pow_le_pow_left₀ (by positivity) hw 2
    apply le_trans _ (show (1:ℝ)-1/2-m/(3*(m-1)) ≤ p-1/2-m/(3*(m-1)) by linarith)
    field_simp
    linarith only [hw2, hs, hs', hm]

end SN2
