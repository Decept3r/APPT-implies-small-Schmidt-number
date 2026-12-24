import SN2.Probe
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-! Simultaneous clipping on a chain of nested intervals (page 18).
At width w, the possible left endpoints for a gap [l,h] range from
min l (h-w) to max l (h-w). The largest lower bound works for all gaps. -/
open Finset
noncomputable section
namespace SN2
set_option maxHeartbeats 600000

def clip (b w t : ℝ) := min (b+w) (max b t)

theorem clip_low {b w : ℝ} (hw : 0 ≤ w) (t : ℝ) : b ≤ clip b w t :=
  le_min (by linarith) (le_max_left _ _)

theorem clip_high (b w t : ℝ) : clip b w t ≤ b+w := min_le_left _ _

theorem clip_fixed {b w t : ℝ} (hl : b ≤ t) (hh : t ≤ b+w) : clip b w t = t := by
  rw [clip, max_eq_right hl, min_eq_right hh]

theorem endpoints {l h b w : ℝ} (hlh : l ≤ h) (hw : 0 ≤ w)
    (hl : min l (h-w) ≤ b) (hh : b ≤ max l (h-w)) :
    (clip b w l - l)^2 + (clip b w h - h)^2 ≤ (excess (h-l) w)^2 := by
  rcases le_total l (h-w) with e | e
  · rw [min_eq_left e] at hl
    rw [max_eq_right e] at hh
    have hb : b+w ≤ h := by linarith
    rw [clip, max_eq_left hl, min_eq_right (by linarith : b ≤ b+w),
      clip, max_eq_right (by linarith : b ≤ h), min_eq_left hb,
      excess, max_eq_left (by linarith : 0 ≤ h-l-w)]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb)]
  · rw [min_eq_right e] at hl
    rw [max_eq_left e] at hh
    rw [clip_fixed hh (by linarith : l ≤ b+w),
      clip_fixed (hh.trans hlh) (by linarith : h ≤ b+w), sub_self, sub_self]
    simpa using sq_nonneg (excess (h-l) w)

variable {ι J : Type} [Fintype ι] [Fintype J]

/-- Coverage counts endpoints with multiplicity. Extra copies in the
central interval are harmless. -/
structure Chain (p : ℝ) (z : ι → ℝ) (gap : J → ℝ) where
  lo : J → ℝ
  hi : J → ℝ
  low : ∀ i, lo i ≤ 1
  high : ∀ i, p ≤ hi i
  length : ∀ i, hi i - lo i = gap i
  nested : ∀ i j, lo i ≤ lo j ∧ hi j ≤ hi i ∨ lo j ≤ lo i ∧ hi i ≤ hi j
  cover : ∀ f : ℝ → ℝ, (∀ t, 0 ≤ f t) → (∀ t, 1 ≤ t → t ≤ p → f t = 0) →
    ∑ i, f (z i) ≤ ∑ j, (f (lo j) + f (hi j))

theorem Chain.approx {p w : ℝ} {z : ι → ℝ} {gap : J → ℝ}
    (C : Chain p z gap) (hp : 1 ≤ p) (hw : p-1 ≤ w) :
    ∃ (b : ℝ) (c : ι → ℝ), p ≤ b+w ∧ (∀ i, b ≤ c i) ∧ (∀ i, c i ≤ b+w) ∧
      ∑ i, (c i-z i)^2 ≤ ∑ j, (excess (gap j) w)^2 := by
  let lower : Option J → ℝ
    | none => p-w
    | some j => min (C.lo j) (C.hi j-w)
  obtain ⟨t,_,ht⟩ := exists_max_image univ lower univ_nonempty
  let b := lower t
  have h1 : p ≤ b+w := by
    have h : p-w ≤ b := ht none (mem_univ _)
    linarith
  have h2 : b ≤ 1 := by
    cases t with
    | none => change p-w ≤ 1; linarith
    | some i => exact (min_le_left _ _).trans (C.low i)
  have h3 (j : J) : b ≤ max (C.lo j) (C.hi j-w) := by
    cases t with
    | none => exact (sub_le_sub (C.high j) (le_refl w)).trans (le_max_right _ _)
    | some i =>
      rcases C.nested i j with e | e
      · exact (min_le_left _ _).trans (e.1.trans (le_max_left _ _))
      · exact (min_le_right _ _).trans ((sub_le_sub e.2 (le_refl w)).trans (le_max_right _ _))
  have hw0 : 0 ≤ w := by linarith
  refine ⟨b, fun i => clip b w (z i), h1, fun i => clip_low hw0 _, fun i => clip_high _ _ _, ?_⟩
  apply (C.cover (fun t => (clip b w t-t)^2) (fun t => sq_nonneg _)
    (fun t a d => by rw [clip_fixed (h2.trans a) (d.trans h1)]; simp)).trans
  apply sum_le_sum
  intro j _
  rw [← C.length j]
  exact endpoints ((C.low j).trans (hp.trans (C.high j))) hw0 (ht (some j) (mem_univ _)) (h3 j)

end SN2
