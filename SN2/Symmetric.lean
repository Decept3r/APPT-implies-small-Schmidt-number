import SN2.Cap

/-! Corollary 8 for k = 2. The elementary symmetric polynomials are
specified by the deletion and counting identities, with the top slot u
written separately. D r none deletes u, D r (some i) deletes x i. -/
open Finset
noncomputable section
namespace SN2
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι]

def slots (u : ℝ) (x : ι → ℝ) : Option ι → ℝ
  | none => u
  | some i => x i

structure GammaFive (u : ℝ) (x : ι → ℝ) where
  e : ℕ → ℝ
  D : ℕ → Option ι → ℝ
  one : e 1 = 1
  zero : ∀ i, D 0 i = 1
  signs : ∀ r ≤ 5, 0 ≤ e r
  deletionSigns : ∀ r ≤ 3, ∀ i, 0 ≤ D r i
  deletion : ∀ r < 4, ∀ i, e (r+1) = D (r+1) i + slots u x i * D r i
  count : ∀ r < 5, u*D r none + ∑ i, x i * D r (some i) = (r+1 : ℕ)*e (r+1)

theorem recurrence {u : ℝ} {x : ι → ℝ} (G : GammaFive u x)
    (ht : u + ∑ i, x i = 1) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ u) (hu : 0 ≤ u)
    (r : ℕ) (h : r ≤ 2) :
    (∑ i, min (x i) a * (min (x i) a-a)) * G.e (r+1) ≤
      (1-((r:ℝ)+2)*a)*G.e (r+2) - ((r:ℝ)+3)*G.e (r+3) := by
  have step (i : ι) :
      min (x i) a * (min (x i) a-a) * G.e (r+1) ≤
      x i*G.e (r+2) - x i*G.D (r+2) (some i) - a*(x i*G.D (r+1) (some i)) := by
    have h1 := G.deletion r (by omega) (some i)
    have h2 := G.deletion (r+1) (by omega) (some i)
    simp only [slots] at h1 h2
    rw [h2]
    rcases le_total (x i) a with hi | hi
    · rw [min_eq_left hi, h1]
      linarith only [mul_nonneg (mul_nonneg (sq_nonneg (x i)) (sub_nonneg.mpr hi))
        (G.deletionSigns r (by omega) (some i))]
    · rw [min_eq_right hi]
      linarith only [mul_nonneg (mul_nonneg (ha0.trans hi) (sub_nonneg.mpr hi))
        (G.deletionSigns (r+1) (by omega) (some i))]
  have first : 0 ≤ u*G.e (r+2) - u*G.D (r+2) none - a*(u*G.D (r+1) none) := by
    have hd := G.deletion (r+1) (by omega) none
    simp only [slots] at hd
    rw [hd]
    linarith only [mul_nonneg (mul_nonneg hu (sub_nonneg.mpr ha))
      (G.deletionSigns (r+1) (by omega) none)]
  have ss := sum_le_sum (s := univ) fun i _ => step i
  simp only [sum_sub_distrib, ← sum_mul, ← mul_sum] at ss
  have c := G.count (r+1) (by omega)
  have c' := G.count (r+2) (by omega)
  push_cast at c c'
  linarith only [ss, first, c', congrArg (fun z => a*z) c, congrArg (fun z => z*G.e (r+2)) ht]

theorem cor8_scalar {a d e₂ e₃ e₄ e₅ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/4)
    (h2 : 0 ≤ e₂) (h2' : 2*e₂ ≤ 1) (h3 : 0 ≤ e₃) (h4 : 0 ≤ e₄) (h5 : 0 ≤ e₅)
    (r2 : d ≤ (1-2*a)*e₂ - 3*e₃)
    (r3 : d*e₂ ≤ (1-3*a)*e₃ - 4*e₄)
    (r4 : d*e₃ ≤ (1-4*a)*e₄ - 5*e₅) : d ≤ (1-4*a)/8 := by
  by_contra! hd
  have hd0 : 0 < d := by linarith
  have h2p : 0 < e₂ := by nlinarith
  have h3p : 0 < e₃ := by nlinarith [mul_pos hd0 h2p]
  have h32 : 4*e₃ < e₂ := by
    linarith only [r2, mul_nonneg ha h2, mul_le_mul_of_nonneg_left h2' hd0.le,
      mul_lt_mul_of_pos_right hd h2p]
  have h43 : 8*e₄ < e₃ := by
    linarith only [r3, mul_lt_mul_of_pos_left h32 hd0,
      mul_lt_mul_of_pos_right hd h3p, mul_nonneg ha h3]
  linarith only [r4, h5, mul_lt_mul_of_pos_left h43 hd0, mul_le_mul_of_nonneg_right hd.le h4]

theorem GammaFive.capBound {u : ℝ} {x : ι → ℝ} (G : GammaFive u x)
    (ht : u + ∑ i, x i = 1) (hu : 0 ≤ u) : CapBound u x := by
  intro a ha hau
  have h2 : 2*G.e 2 ≤ 1 := by
    have hl (i : Option ι) : G.D 1 i = 1 - slots u x i := by
      have hd := G.deletion 0 (by decide) i
      rw [G.zero, mul_one, G.one] at hd
      linarith
    have he := G.count 1 (by decide)
    norm_num [hl,slots] at he
    have s := sum_le_sum (s := univ) fun i _ =>
      show x i*(1-x i) ≤ x i by linarith only [sq_nonneg (x i)]
    linarith only [he, ht, s, sq_nonneg u]
  have h := recurrence G ht ha.1 hau hu
  have r2 := h 0 (by decide)
  have r3 := h 1 (by decide)
  have r4 := h 2 (by decide)
  norm_num [G.one] at r2 r3 r4
  exact cor8_scalar ha.1 ha.2 (G.signs 2 (by decide)) h2 (G.signs 3 (by decide))
    (G.signs 4 (by decide)) (G.signs 5 (by decide)) r2 r3 r4

end SN2
