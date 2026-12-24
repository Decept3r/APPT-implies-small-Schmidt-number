import SN2.Symmetric
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases

/-! Elementary symmetric functions on finite lists, including zeros and
repetitions. Deletion is proved by induction on the order of the cone. -/
open Finset
noncomputable section
namespace SN2
set_option maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι]

def elem (x : ι → ℝ) (s : Finset ι) (r : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard r, ∏ i ∈ t, x i

def InGamma (x : ι → ℝ) (s : Finset ι) (r : ℕ) : Prop :=
  ∀ j ≤ r, 0 ≤ elem x s j

omit [DecidableEq ι] in
@[simp] theorem elem_zero (x : ι → ℝ) (s : Finset ι) : elem x s 0 = 1 := by
  simp [elem]

theorem containing {s : Finset ι} {i : ι} (hi : i ∈ s) (x : ι → ℝ) (r : ℕ) :
    ∑ t ∈ (s.powersetCard (r+1)).filter (fun t => i ∈ t), ∏ j ∈ t, x j =
      x i * elem x (s.erase i) r := by
  unfold elem
  rw [mul_sum]
  symm
  apply sum_bij (fun t _ => insert i t)
  · intro t ht
    obtain ⟨h,c⟩ := mem_powersetCard.mp ht
    have hn : i ∉ t := fun e => notMem_erase _ _ (h e)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hi (h.trans (erase_subset _ _)), by rw [card_insert_of_notMem hn,c]⟩,
      mem_insert_self _ _⟩
  · intro t ht u hu he
    have ht' : i ∉ t := fun e => notMem_erase _ _ ((mem_powersetCard.mp ht).1 e)
    have hu' : i ∉ u := fun e => notMem_erase _ _ ((mem_powersetCard.mp hu).1 e)
    simpa only [erase_insert ht',erase_insert hu'] using congrArg (fun a : Finset ι => a.erase i) he
  · intro t ht
    obtain ⟨ht,hit⟩ := mem_filter.mp ht
    obtain ⟨h,c⟩ := mem_powersetCard.mp ht
    exact ⟨t.erase i,mem_powersetCard.mpr ⟨erase_subset_erase i h,
      by rw [card_erase_of_mem hit,c]; omega⟩,insert_erase hit⟩
  · intro t ht
    exact (prod_insert (fun e => notMem_erase _ _ ((mem_powersetCard.mp ht).1 e))).symm

theorem elem_step {s : Finset ι} {i : ι} (hi : i ∈ s) (x : ι → ℝ) (r : ℕ) :
    elem x s (r+1) = elem x (s.erase i) (r+1) + x i * elem x (s.erase i) r := by
  rw [← containing hi]
  have e : (s.powersetCard (r+1)).filter (fun t => i ∉ t) =
      (s.erase i).powersetCard (r+1) := by
    ext t
    simp only [mem_filter,mem_powersetCard,subset_erase]
    tauto
  unfold elem
  rw [← e]
  symm
  rw [add_comm, sum_filter_add_sum_filter_not]

theorem elem_count (x : ι → ℝ) (s : Finset ι) (r : ℕ) :
    ∑ i ∈ s, x i * elem x (s.erase i) r = ((r+1 : ℕ) : ℝ)*elem x s (r+1) := by
  unfold elem
  calc
    _ = ∑ i ∈ s, ∑ t ∈ s.powersetCard (r+1), if i ∈ t then ∏ j ∈ t, x j else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      exact (containing hi x r).symm
    _ = _ := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro t ht
      obtain ⟨h,c⟩ := mem_powersetCard.mp ht
      have he : s.filter (fun i => i ∈ t) = t := by ext i; simp; exact fun hi => h hi
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,c]

theorem elem_one (x : ι → ℝ) (s : Finset ι) : elem x s 1 = ∑ i ∈ s, x i := by
  simpa using (elem_count x s 0).symm

/-- Newton's inequality without any sign assumptions. The difference at
order r+1 is a sum of squared coordinates times lower-order differences. -/
theorem newton (x : ι → ℝ) (s : Finset ι) (r : ℕ) :
    ((r+2 : ℕ) : ℝ) * (elem x s r * elem x s (r+2)) ≤
      ((r+1 : ℕ) : ℝ) * (elem x s (r+1))^2 := by
  induction r generalizing s with
  | zero =>
    have h := sum_le_sum (s := s) (fun i hi =>
      show x i * elem x (s.erase i) 1 ≤ x i * elem x s 1 by
        have e := elem_step hi x 0
        rw [elem_zero,mul_one] at e
        rw [e]
        linarith only [sq_nonneg (x i)])
    rw [elem_count,← sum_mul,← elem_one] at h
    norm_num at h ⊢
    linarith
  | succ r ih =>
    have h := sum_le_sum (s := s) (fun i hi =>
      show x i * elem x (s.erase i) (r+2) * elem x s (r+1) ≤
        x i * elem x (s.erase i) (r+1) * elem x s (r+2) by
        have hn : elem x (s.erase i) r * elem x (s.erase i) (r+2) ≤
            (elem x (s.erase i) (r+1))^2 := by
          apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ((r+2 : ℕ) : ℝ))
          have h0 := ih (s.erase i)
          push_cast at h0 ⊢
          linarith only [h0,sq_nonneg (elem x (s.erase i) (r+1))]
        rw [elem_step hi x r,elem_step hi x (r+1)]
        linarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg (x i))])
    rw [← sum_mul,← sum_mul,elem_count,elem_count] at h
    push_cast at h ⊢
    linarith only [h]

theorem InGamma.erase {s : Finset ι} {x : ι → ℝ} {i : ι} (hi : i ∈ s)
    {r : ℕ} (hg : InGamma x s (r+1)) : InGamma x (s.erase i) r := by
  induction r with
  | zero =>
    intro j hj
    rw [show j = 0 by omega,elem_zero]
    norm_num
  | succ r ih =>
    have hp := ih (fun j hj => hg j (by omega))
    intro j hj
    by_cases hj' : j ≤ r
    · exact hp j hj'
    have hj1 : j = r+1 := by omega
    subst j
    by_contra! hneg
    have h1 := hg (r+1) (by omega)
    have h2 := hg (r+2) le_rfl
    rw [elem_step hi x r] at h1
    rw [elem_step hi x (r+1)] at h2
    have hn : (elem x (s.erase i) (r+1))^2 ≤
        elem x (s.erase i) r * elem x (s.erase i) (r+2) := by
      linarith only [mul_nonneg (hp r le_rfl) h2, mul_nonpos_of_nonneg_of_nonpos h1 hneg.le]
    have ht := newton x (s.erase i) r
    have he := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ ((r+2 : ℕ) : ℝ))
    push_cast at ht he
    linarith only [ht,he,sq_pos_of_neg hneg]

end SN2
