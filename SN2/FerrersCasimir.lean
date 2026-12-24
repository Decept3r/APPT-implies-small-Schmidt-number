import SN2.FerrersDefect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-! A pointwise form of the two-shore Casimir computation on alternating words.
It uses only elementary raising operators and actual slot permutations. -/
noncomputable section
namespace SN2.Ferrers
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {m n : ℕ}

def Alt (f : (J → Space m n) → ℂ) : Prop :=
  ∀ p s t, s ≠ t → f (p ∘ Equiv.swap s t) = -f p

def swapRow (p : J → Space m n) (s t : J) : J → Space m n :=
  fun i => ((p (Equiv.swap s t i)).1, (p i).2)
def swapCol (p : J → Space m n) (s t : J) : J → Space m n :=
  fun i => ((p i).1, (p (Equiv.swap s t i)).2)

theorem alt_cross {f : (J → Space m n) → ℂ} (hf : Alt f)
    (p : J → Space m n) {s t : J} (hst : s ≠ t) :
    f (swapRow p s t) = -f (swapCol p s t) := by
  have e : swapRow p s t = swapCol p s t ∘ Equiv.swap s t := by
    ext i <;> simp [swapRow,swapCol,Function.comp_apply]
  rw [e]; exact hf _ _ _ hst

theorem swapRow_eq (p : J → Space m n) (s t : J) (h : (p s).1=(p t).1) :
    swapRow p s t = p := by
  funext i; refine Prod.ext ?_ rfl
  by_cases hi : i=s
  · subst i; simpa [swapRow] using h.symm
  by_cases hi' : i=t
  · subst i; simpa [swapRow] using h
  simp [swapRow,Equiv.swap_apply_of_ne_of_ne hi hi']

theorem swapCol_eq (p : J → Space m n) (s t : J) (h : (p s).2=(p t).2) :
    swapCol p s t = p := by
  funext i; refine Prod.ext rfl ?_
  by_cases hi : i=s
  · subst i; simpa [swapCol] using h.symm
  by_cases hi' : i=t
  · subst i; simpa [swapCol] using h
  simp [swapCol,Equiv.swap_apply_of_ne_of_ne hi hi']

def pairTerm (p : J → Space m n) (f : (J → Space m n) → ℂ) (s t : J) : ℂ :=
  (if (p s).1<(p t).1 then f (swapRow p s t) + (if (p s).2=(p t).2 then f p else 0) else 0) +
  (if (p s).2<(p t).2 then f (swapCol p s t) + (if (p s).1=(p t).1 then f p else 0) else 0)

theorem pair_skew (p : J → Space m n) (f : (J → Space m n) → ℂ)
    (hf : Alt f) (s t : J) : pairTerm p f s t + pairTerm p f t s=0 := by
  by_cases hst : s=t
  · subst t; simp [pairTerm]
  have h1 := alt_cross hf p hst
  have h2 : swapCol p t s = swapCol p s t := by unfold swapCol; rw [Equiv.swap_comm]
  have h3 : swapRow p t s = swapRow p s t := by unfold swapRow; rw [Equiv.swap_comm]
  rcases lt_trichotomy (p s).1 (p t).1 with a|a|a <;>
    rcases lt_trichotomy (p s).2 (p t).2 with b|b|b <;>
    (try have e1 := LT.lt.ne a; have e2 := LT.lt.ne' a; have e3 := LT.lt.not_gt a) <;>
    (try have e4 := LT.lt.ne b; have e5 := LT.lt.ne' b; have e6 := LT.lt.not_gt b) <;>
    simp_all [pairTerm, swapRow_eq, swapCol_eq] <;> split_ifs <;> first | (exfalso; omega) | abel

def setRow (p : J → Space m n) (t : J) (a : Fin m) : J → Space m n :=
  Function.update p t (a,(p t).2)

def raiseRow (f : (J → Space m n) → ℂ) (a b : Fin m) (p : J → Space m n) : ℂ :=
  ∑ s, if (p s).1=a then f (setRow p s b) else 0

def swapShore (p : J → Space m n) : J → Space n m := fun i => (p i).swap

theorem swapShore_inv (p : J → Space m n) : swapShore (swapShore p)=p := rfl

theorem setRow_restore (p : J → Space m n) (t : J) (a : Fin m) :
    setRow (setRow p t a) t (p t).1 = p := by
  funext i; by_cases h : i=t <;> simp [setRow,Function.update_apply,h]

theorem setRow_swap (p : J → Space m n) {s t : J} (h : s≠t) :
    setRow (setRow p t (p s).1) s (p t).1 = swapRow p s t := by
  funext i; by_cases hi : i=s
  · subst i; simp [setRow,swapRow,h]
  by_cases hj : i=t
  · subst i; simp [setRow,swapRow,h.symm]
  simp [setRow,swapRow,Function.update_apply,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Scanning an upper-triangular raising relation at a one-cell lowered word.
The diagonal occurrence restores the original word exactly. -/
theorem row_scan (p : J → Space m n) (f : (J → Space m n) → ℂ) (t : J) :
    (∑ a ∈ Iio (p t).1, raiseRow f a (p t).1 (setRow p t a)) =
      (p t).1.val * f p + ∑ s, if (p s).1 < (p t).1 then f (swapRow p s t) else 0 := by
  classical
  have per (a : Fin m) (ha : a<(p t).1) :
      raiseRow f a (p t).1 (setRow p t a) = f p +
        ∑ s, if (p s).1=a then f (swapRow p s t) else 0 := by
    unfold raiseRow
    rw [← Finset.sum_add_sum_compl ({t} : Finset J),← Finset.sum_add_sum_compl ({t} : Finset J)
      (fun s => if (p s).1 = a then f (swapRow p s t) else 0)]
    simp only [Finset.sum_singleton, show (setRow p t a t).1=a by simp [setRow],if_true,
      setRow_restore,if_neg ha.ne.symm,zero_add]
    congr 1
    apply Finset.sum_congr rfl; intro s hs
    have h : s≠t := by simpa using hs
    rw [show (setRow p t a s).1=(p s).1 from by simp [setRow,h]]
    by_cases z : (p s).1=a
    · subst a; simp only [if_true]; exact congrArg f (setRow_swap p h)
    · simp [z]
  calc
    _ = ∑ a ∈ Iio (p t).1, (f p+∑ s, if (p s).1=a then f (swapRow p s t) else 0) := by
      apply Finset.sum_congr rfl; intro a ha; exact per a (mem_Iio.mp ha)
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_comm]
      simp [Finset.sum_ite_eq, Fin.card_Iio]

def cutRun (p : J → Space m n) (f : (J → Space m n) → ℂ) (t : J) : ℂ :=
   ∑ s, if (p s).1 < (p t).1 then f (swapRow p s t) else 0

theorem row_scan_zero (p : J → Space m n) (f : (J → Space m n) → ℂ) (t : J)
    (hr : ∀ a b, a<b → ∀ q, raiseRow f a b q = 0) :
    cutRun p f t = -((p t).1.val * f p) := by
  have e := row_scan p f t
  have h : (∑ a ∈ Iio (p t).1, raiseRow f a (p t).1 (setRow p t a)) = 0 :=
    sum_eq_zero fun a ha => hr _ _ (mem_Iio.mp ha) _
  change _ = (p t).1.val * f p + cutRun p f t at e
  rw [h] at e
  linear_combination -e

theorem pair_sum (p : J → Space m n) (f : (J → Space m n) → ℂ) (t : J) :
    ∑ s, pairTerm p f s t =
      cutRun p f t + cutRun (swapShore p) (fun q => f (swapShore q)) t +
      ((earlier p t).card + ((earlier (swapShore p) t).card : ℂ))* f p := by
  classical
  have one (s:J) : pairTerm p f s t =
      ((if (p s).1 < (p t).1 then f (swapRow p s t) else 0) +
       (if (p s).2 < (p t).2 then f (swapCol p s t) else 0)) +
      ((if s ∈ earlier p t then f p else 0) + (if s ∈ earlier (swapShore p) t then f p else 0)) := by
    unfold pairTerm
    have mr : s∈earlier p t ↔ (p s).1 < (p t).1 ∧ (p s).2=(p t).2 := by simp [earlier]
    have mc : s∈earlier (swapShore p) t ↔ (p s).2 < (p t).2 ∧ (p s).1=(p t).1 := by
      change s∈univ.filter (fun u => (p u).2<(p t).2 ∧ (p u).1=(p t).1) ↔ _
      simp only [mem_filter,mem_univ,true_and]
    simp only [mr,mc]
    by_cases hr : (p s).1 < (p t).1 <;> by_cases hc : (p s).2 < (p t).2 <;>
      by_cases e1 : (p s).1=(p t).1 <;> by_cases e2 : (p s).2=(p t).2 <;>
      simp [hr,hc,e1,e2] <;> abel
  simp_rw [one]
  simp only [sum_add_distrib]
  have ee (S : Finset J) : (∑ s:J, if s∈S then f p else 0)=(S.card:ℂ)*f p := by
    rw [← Finset.sum_filter]; simp
  rw [ee,ee,add_mul]
  rfl

theorem pair_total_zero (p : J → Space m n) (f : (J → Space m n) → ℂ) (hf : Alt f) :
    ∑ t,∑ s, pairTerm p f s t = 0 := by
  have e : (∑ t,∑ s,pairTerm p f s t)+(∑ t,∑ s,pairTerm p f t s)=0 := by
    simp only [← sum_add_distrib,pair_skew p f hf,sum_const_zero]
  have e' : (∑ t,∑ s,pairTerm p f t s)=(∑ t,∑ s,pairTerm p f s t) := sum_comm
  rw [e'] at e; linear_combination e/2

/-- The simultaneous upper-triangular kernel on an exterior word is supported on
actual product-grid down-sets. No restriction on the number of slots, or the local widths. -/
theorem highest_support (p : J → Space m n) (hp : Function.Injective p)
    (f : (J → Space m n) → ℂ) (hf : Alt f)
    (hr : ∀ a b, a<b → ∀ q, raiseRow f a b q = 0)
    (hc : ∀ a b, a<b → ∀ q, raiseRow (fun v => f (swapShore v)) a b q=0)
    (hn : f p ≠ 0) : Board (univ.image p) := by
  classical
  have e := pair_total_zero p f hf
  simp_rw [pair_sum, row_scan_zero p f _ hr, row_scan_zero (swapShore p) _ _ hc] at e
  have ledger (t:J) :
      -((p t).1.val * f p) + -(((swapShore p t).1.val : ℂ)*f (swapShore (swapShore p))) +
        ((earlier p t).card + ((earlier (swapShore p) t).card : ℂ))*f p =
      -(((((p t).1.val - (earlier p t).card:ℕ):ℂ) +
        (((p t).2.val - (earlier (swapShore p) t).card:ℕ):ℂ))*f p) := by
    have ha := earlier_le p hp t
    have hq : Function.Injective (swapShore p) := Prod.swap_injective.comp hp
    have hb : (earlier (swapShore p) t).card ≤ (p t).2.val := earlier_le _ hq t
    rw [Nat.cast_sub ha,Nat.cast_sub hb,swapShore_inv]
    change -(_*_) + -(((p t).2.val:ℂ)*_) + _ = _; ring
  simp_rw [ledger] at e
  rw [sum_neg_distrib,← Finset.sum_mul,Finset.sum_add_distrib,neg_eq_zero,mul_eq_zero] at e
  have ed : (defect p : ℂ)=0 := by
    unfold defect; push_cast; exact e.resolve_right hn
  exact (defect_zero_iff p hp).mp (by exact_mod_cast ed)

end SN2.Ferrers
