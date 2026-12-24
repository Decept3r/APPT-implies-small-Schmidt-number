import SN2.Scalar
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FunProp

/-! Appendix A, Lemma 15 on the eigenvalue list. The top slot is kept separate. -/
open Finset
noncomputable section
namespace SN2
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι]

def mass (u : ℝ) (x : ι → ℝ) (a : ℝ) := u + ∑ i, max (x i - a) 0
def energy (x : ι → ℝ) (a : ℝ) := ∑ i, (min (x i) a)^2
def positive (x : ι → ℝ) (a : ℝ) := ∑ i, max (min (x i) a) 0

theorem cap_split (x a : ℝ) : max (x-a) 0 + min x a = x := by
  rcases le_total x a with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, zero_add]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h, sub_add_cancel]

theorem cap_trace {u : ℝ} {x : ι → ℝ} (h : u + ∑ i, x i = 1) (a : ℝ) :
    mass u x a + ∑ i, min (x i) a = 1 := by
  unfold mass
  rw [add_assoc, ← sum_add_distrib]
  simp only [cap_split, h]

theorem cap_positive (u : ℝ) (x : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    mass u x a + positive x a = u + ∑ i, max (x i) 0 := by
  unfold mass positive
  rw [add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rcases le_total (x i) a with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, zero_add]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h, max_eq_left ha,
      max_eq_left (ha.trans h), sub_add_cancel]

theorem choose_cap {u : ℝ} {x : ι → ℝ} (h : u + ∑ i, x i = 1) :
    ∃ a ∈ Set.Icc (0:ℝ) (1/4), 1/2 ≤ mass u x a ∧ (a = 1/4 ∨ mass u x a = 1/2) := by
  by_cases hc : 1/2 ≤ mass u x (1/4)
  · exact ⟨1/4, ⟨by norm_num, le_rfl⟩, hc, Or.inl rfl⟩
  have ht := cap_trace h 0
  have hz : ∑ i, min (x i) 0 ≤ 0 := sum_nonpos fun i _ => min_le_right _ _
  have cont : Continuous (mass u x) := by unfold mass; fun_prop
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/4)
    cont.continuousOn (show (1:ℝ)/2 ∈ Set.Icc (mass u x (1/4)) (mass u x 0) from
      ⟨le_of_not_ge hc, by linarith⟩)
  exact ⟨a,ha,he.ge,Or.inr he⟩

theorem trace_compare {m x y : ℝ} (hm : 4 ≤ m) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Real.sqrt (m*x) - x ≤ Real.sqrt (m*y) - y := by
  have hm0 : 0 ≤ m := by linarith
  have hy0 := hx.trans hxy
  have sx := Real.sq_sqrt hx
  have sy := Real.sq_sqrt hy0
  have h1 : Real.sqrt y ≤ 1 := by nlinarith
  have h2 := Real.sqrt_le_sqrt hxy
  rw [Real.sqrt_mul hm0, Real.sqrt_mul hm0]
  linarith only [sx, sy, mul_nonneg (sub_nonneg.mpr h2)
    (show 0 ≤ Real.sqrt m - (Real.sqrt y + Real.sqrt x) by linarith [sqrt_dim hm])]

/-- The residual form of Corollary 8, for k = 2. Each summand vanishes above a. -/
def CapBound (u : ℝ) (x : ι → ℝ) : Prop :=
  ∀ a ∈ Set.Icc (0:ℝ) (1/4), a ≤ u →
    ∑ i, min (x i) a * (min (x i) a - a) ≤ (1-4*a)/8

theorem lemma15 {m u : ℝ} {x : ι → ℝ}
    (hm : 4 ≤ m) (htr : u + ∑ i, x i = 1)
    (hu0 : 0 ≤ u) (hneg : ∃ i, x i < 0) (hs : ∀ i, x i ≤ 1/2)
    (htopslot : ∀ i, x i ≤ u) (hc : CapBound u x)
    (hnorm : 2*(u + ∑ i, max (x i) 0) - 1 - u ≤ Real.sqrt (m*(1-u))) :
    ∃ a ∈ Set.Icc (0:ℝ) (1/4), 1/2 ≤ mass u x a ∧ mass u x a < 1 ∧
      4*energy x a ≤ 1-mass u x a ∧ 2*(positive x a)^2 ≤ m*(1-mass u x a) := by
  obtain ⟨a, ha, hb, hor⟩ := choose_cap htr
  have hau : a ≤ u := by
    by_contra! hua
    have hzero : mass u x a = u := by
      unfold mass
      rw [sum_eq_zero (fun i _ => max_eq_right (sub_nonpos.mpr
        ((htopslot i).trans hua.le))), add_zero]
    linarith [ha.2]
  have he : energy x a - (∑ i, min (x i) a)*a ≤ (1-4*a)/8 := by
    unfold energy
    rw [sum_mul, ← sum_sub_distrib]
    simpa only [mul_sub, sq] using hc a ha hau
  have hf : 4*energy x a ≤ 1-mass u x a := by
    have ht := congrArg (fun z : ℝ => z*a) (cap_trace htr a)
    rcases hor with e | e
    · rw [e] at he ht ⊢
      linarith
    · rw [e] at ht ⊢
      linarith
  have hf0 : 0 < energy x a := by
    obtain ⟨i, hi⟩ := hneg
    exact sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ _,
      sq_pos_of_ne_zero (lt_of_le_of_lt (min_le_left _ _) hi).ne⟩
  have hb' : mass u x a < 1 := by linarith
  have hu : u ≤ mass u x a :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _)
  have htop : 2*mass u x a - 1 ≤ u := by
    rcases hor with e | e
    · subst a
      have hh : mass u x (1/4) ≤ u + 4*energy x (1/4) := by
        unfold mass energy
        rw [mul_sum]
        apply add_le_add le_rfl
        apply sum_le_sum
        intro i _
        rcases le_total (x i) (1/4) with h | h
        · rw [max_eq_right (sub_nonpos.mpr h)]
          positivity
        · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
          linarith [hs i]
      linarith
    · linarith
  refine ⟨a,ha,hb,hb',hf,?_⟩
  have ht := trace_compare (x := 1-u) (y := 2*(1-mass u x a)) hm
    (by linarith) (by linarith) (by linarith)
  rw [← cap_positive u x ha.1] at hnorm
  have hp : 0 ≤ positive x a := sum_nonneg fun _ _ => le_max_right _ _
  have hh : 2*positive x a ≤ Real.sqrt (m*(2*(1-mass u x a))) := by linarith
  have h0 : 0 ≤ m*(2*(1-mass u x a)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith only [pow_le_pow_left₀ (by positivity) hh 2, Real.sq_sqrt h0]

end SN2
