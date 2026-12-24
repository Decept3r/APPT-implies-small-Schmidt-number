import SN2.Cap

/-! Pair the capped witness with the state's eigenvalues. Instead of
Cauchy–Schwarz followed by Young, use Young once in each spectral slot. -/
open Finset
noncomputable section
namespace SN2
set_option maxHeartbeats 700000
variable {ι : Type} [Fintype ι]

theorem clip_slot {β w b c x z a v : ℝ} (hb : 0 < β)
    (hc : b ≤ c) (hc' : c ≤ b+w) (hv : v ≤ z) :
    v*max (x-a) 0 + (b+w)*min x a - w*max (min x a) 0 -
      ((min x a)^2/β + β/4*(c-z)^2) ≤ z*x := by
  have h1 := mul_le_mul_of_nonneg_right hv (show 0 ≤ max (x-a) 0 from le_max_right _ _)
  have h2 : (b+w-c)*min x a ≤ w*max (min x a) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hc')).trans
      (mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _))
  have h3 := young (x := min x a) (y := c-z) hb
  linarith only [h1,h2,h3,congrArg (fun t => z*t) (cap_split x a)]

theorem clip_trace {u a v p w b R : ℝ} {x z c : ι → ℝ}
    (ht : u + ∑ i, x i = 1) (hb : 0 < mass u x a) (hb' : mass u x a < 1)
    (hpc : p ≤ b+w) (hc : ∀ i, b ≤ c i) (hc' : ∀ i, c i ≤ b+w)
    (hv : ∀ i, v ≤ z i) (hr : ∑ i, (c i-z i)^2 ≤ R) :
    mass u x a*v + (1-mass u x a)*p -
      (energy x a/mass u x a + mass u x a/4*R) - w*positive x a ≤
        v*u + ∑ i, z i*x i := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    clip_slot (x := x i) (a := a) hb (hc i) (hc' i) (hv i))
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, div_eq_mul_inv, ← sum_mul] at h
  have hd := mul_le_mul_of_nonneg_left hr (show 0 ≤ mass u x a/4 by positivity)
  have hp := mul_le_mul_of_nonneg_left hpc (sub_nonneg.mpr hb'.le)
  have ht' := congrArg (fun t => t*(b+w)) (cap_trace ht a)
  unfold energy positive mass at *
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [h,hd,hp,ht']

theorem pairing {m u p v w b R : ℝ} {x z c : ι → ℝ}
    (hm : 4 ≤ m) (htr : u + ∑ i, x i = 1)
    (hu : 0 ≤ u) (hneg : ∃ i, x i < 0) (hs : ∀ i, x i ≤ 1/2)
    (htop : ∀ i, x i ≤ u) (hcap : CapBound u x)
    (hnorm : 2*(u + ∑ i, max (x i) 0) - 1 - u ≤ Real.sqrt (m*(1-u)))
    (hpc : p ≤ b+w) (hc : ∀ i, b ≤ c i) (hc' : ∀ i, c i ≤ b+w)
    (hv : ∀ i, v ≤ z i) (hr : ∑ i, (c i-z i)^2 ≤ R)
    (h15 : (m-1)/2*w^2 ≤ p-1/2-m/(3*(m-1)))
    (h16 : (m-1)*w^2 + R ≤ 4*v) :
    0 ≤ v*u + ∑ i, z i*x i := by
  obtain ⟨a,_,hb,hb',hf,ht⟩ := lemma15 hm htr hu hneg hs htop hcap hnorm
  have hb0 : 0 < mass u x a := by linarith
  exact lemma16_close hm hb0 hb' (section4 hm hb hb' hf ht)
    (clip_trace htr hb0 hb' hpc hc hc' hv hr) h15 h16

end SN2
