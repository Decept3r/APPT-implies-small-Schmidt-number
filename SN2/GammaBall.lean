import SN2.Corollaries
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The elementary-symmetric obstruction in JLRS26, Lemma 35 (the paper's
purity-bound input). We use the actual finite-list deletion identities. -/
open Finset
noncomputable section
namespace SN2
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- If every nonzero coordinate has vanishing deleted elementary symmetric
polynomial, its order is at least the number of nonzero coordinates. -/
theorem deletion_nonvanish {x : ι → ℝ} (l : ℕ)
    (hc : l < (univ.filter fun i => x i ≠ 0).card)
    (h : ∀ i, x i ≠ 0 → elem x (univ.erase i) l = 0) : False := by
  induction l with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp hc
    have hx := (mem_filter.mp hi).2
    simpa using h i hx
  | succ l ih =>
    let S := univ.filter fun i => x i ≠ 0
    have he (i : ι) (hi : i ∈ S) : x i*elem x (univ.erase i) l = elem x univ (l+1) := by
      have h' := elem_step (mem_univ i) x l
      rw [h i (mem_filter.mp hi).2,zero_add] at h'
      exact h'.symm
    have hsum : ∑ i ∈ S, x i*elem x (univ.erase i) l =
        ((l:ℝ)+1)*elem x univ (l+1) := by
      have hs : (∑ i ∈ S, x i*elem x (univ.erase i) l) =
          ∑ i : ι, x i*elem x (univ.erase i) l := by
        apply sum_subset (filter_subset _ _)
        intro i _ hi
        have hi0 : x i = 0 := by simpa [S] using hi
        simp [hi0]
      rw [hs,elem_count]
      push_cast
      rfl
    have hsum' : ∑ i ∈ S, x i*elem x (univ.erase i) l =
        (S.card:ℝ)*elem x univ (l+1) := by
      rw [show (∑ i ∈ S, x i*elem x (univ.erase i) l) =
          ∑ _i ∈ S, elem x univ (l+1) from sum_congr rfl he,sum_const,nsmul_eq_mul]
    have hc' : (l:ℝ)+1 < S.card := by exact_mod_cast hc
    have h0 : elem x univ (l+1) = 0 := by
      have ef : ((S.card:ℝ)-(l+1))*elem x univ (l+1) = 0 := by linarith only [hsum,hsum']
      exact (mul_eq_zero.mp ef).resolve_left (ne_of_gt (sub_pos.mpr hc'))
    apply ih (by omega)
    intro i hi
    have hh := he i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    rw [h0] at hh
    exact (mul_eq_zero.mp hh).resolve_left hi

/-- A real list of trace and squared norm s-1, strictly below one
entrywise, cannot lie in Gamma_s for s >= 3. -/
theorem gamma_ball_obstruction {x : ι → ℝ} (l : ℕ)
    (htr : ∑ i, x i = (l:ℝ)+2)
    (hF : ∑ i, x i*x i = (l:ℝ)+2)
    (hcap : ∀ i, x i < 1) : ¬ InGamma x univ (l+3) := by
  intro G
  let e := elem x univ
  have hE (i : ι) :
      x i*elem x (univ.erase i) (l+2) =
        x i*e (l+2)-x i*x i*elem x (univ.erase i) (l+1) := by
    have h := elem_step (mem_univ i) x (l+1)
    linarith only [congrArg (fun t => x i*t) h]
  have hcount := elem_count x univ (l+2)
  have hcount' := elem_count x univ (l+1)
  have hsum := sum_congr rfl (fun i (_:i∈univ) => hE i)
  rw [sum_sub_distrib,← sum_mul,htr] at hsum
  push_cast at hcount hcount'
  change (∑ i, x i*elem x (univ.erase i) (l+2)) = ((l:ℝ)+2+1)*e (l+3) at hcount
  change (∑ i, x i*elem x (univ.erase i) (l+1)) = ((l:ℝ)+1+1)*e (l+2) at hcount'
  have hmain : ((l:ℝ)+3)*e (l+3) =
      ∑ i, (1-x i)*x i*elem x (univ.erase i) (l+1) := by
    have hh (i : ι) : (1-x i)*x i*elem x (univ.erase i) (l+1) =
        x i*elem x (univ.erase i) (l+1)-x i*x i*elem x (univ.erase i) (l+1) := by ring
    simp_rw [hh,sum_sub_distrib]
    linarith only [hsum,hcount,hcount']
  have hh (i : ι) :
      (1-x i)*x i*elem x (univ.erase i) (l+1) =
        (1-x i)*x i*e (l+1)-(1-x i)*x i*x i*elem x (univ.erase i) l := by
    have e' := elem_step (mem_univ i) x l
    linarith only [congrArg (fun t => (1-x i)*x i*t) e']
  have hzero : ∑ i, (1-x i)*x i = 0 := by
    simp_rw [sub_mul,one_mul,sum_sub_distrib]
    linarith only [htr,hF]
  rw [show (∑ i, (1-x i)*x i*elem x (univ.erase i) (l+1)) =
      ∑ i, ((1-x i)*x i*e (l+1)-(1-x i)*x i*x i*elem x (univ.erase i) l) from
    sum_congr rfl (fun i _ => hh i),sum_sub_distrib,← sum_mul,hzero,zero_mul,zero_sub] at hmain
  have hnon (i : ι) : 0 ≤ (1-x i)*x i*x i*elem x (univ.erase i) l := by
    have G' := InGamma.erase (mem_univ i) G
    exact mul_nonneg (by nlinarith only [mul_nonneg (sub_nonneg.mpr (hcap i).le) (sq_nonneg (x i))])
      (G' l (by omega))
  have hsum0 : ∑ i, (1-x i)*x i*x i*elem x (univ.erase i) l = 0 := by
    have hz := sum_nonneg (s := univ) fun i _ => hnon i
    have he : 0 ≤ e (l+3) := G (l+3) le_rfl
    have hp : 0 ≤ ((l:ℝ)+3)*e (l+3) := by positivity
    linarith only [hmain,hz,hp]
  have hdeleted (i : ι) (hi : x i ≠ 0) : elem x (univ.erase i) l = 0 := by
    have hs := single_le_sum (s := univ) (fun j _ => hnon j) (mem_univ i)
    have hz : (1-x i)*x i*x i*elem x (univ.erase i) l = 0 := by linarith only [hs,hsum0,hnon i]
    have hpos : 0 < (1-x i)*x i*x i := by
      have hh := mul_pos (sub_pos.mpr (hcap i)) (sq_pos_of_ne_zero hi)
      linarith only [hh]
    exact (mul_eq_zero.mp hz).resolve_left hpos.ne'
  have hcast : (l:ℝ) < ((univ.filter fun i => x i ≠ 0).card:ℝ) := by
    let S := univ.filter fun i => x i ≠ 0
    have hle : (∑ i, x i) ≤ (S.card:ℝ) := by
      have hS : (∑ i ∈ S, x i) = ∑ i, x i := by
        apply sum_subset (filter_subset _ _)
        intro i _ hi
        simpa [S] using hi
      rw [← hS]
      calc
        _ ≤ ∑ i ∈ S, (1:ℝ) := sum_le_sum (fun i _ => (hcap i).le)
        _ = _ := by simp
    change (l:ℝ) < (S.card:ℝ)
    linarith only [htr,hle]
  exact deletion_nonvanish l (by exact_mod_cast hcast) hdeleted


/-- Equality on a finite set suffices for equality of its elementary
symmetric functions. -/
theorem elem_congr_on {x y : ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, x i = y i) (j : ℕ) : elem x s j = elem y s j := by
  unfold elem
  apply sum_congr rfl
  intro t ht
  apply prod_congr rfl
  intro i hi
  exact h i ((mem_powersetCard.mp ht).1 hi)

/-- Raising any one coordinate preserves every Gårding order, by deletion. -/
theorem InGamma.update_up {x : ι → ℝ} {s : Finset ι} {r : ℕ} {i : ι}
    (hi : i ∈ s) (h : InGamma x s r) {v : ℝ} (hv : x i ≤ v) :
    InGamma (Function.update x i v) s r := by
  intro j hj
  cases j with
  | zero => simp
  | succ j =>
    let y := Function.update x i v
    have he (k : ℕ) : elem y (s.erase i) k = elem x (s.erase i) k := by
      apply elem_congr_on
      intro z hz
      exact Function.update_of_ne (mem_erase.mp hz).1 _ _
    have hdel : InGamma x (s.erase i) j := InGamma.erase hi (fun k hk => h k (by omega))
    change 0 ≤ elem y s (j+1)
    rw [elem_step hi y j,he,he]
    have hy : y i = v := Function.update_self _ _ _
    rw [hy]
    have h0 := h (j+1) hj
    rw [elem_step hi x j] at h0
    exact h0.trans (add_le_add_right (mul_le_mul_of_nonneg_right hv (hdel j le_rfl)) _)

/-- Coordinatewise monotonicity of the closed Gårding cones. This
particularly supplies the positive shift used in the purity-ball proof. -/
theorem InGamma.coordinatewise {x y : ι → ℝ} {s : Finset ι} {r : ℕ}
    (h : InGamma x s r) (hxy : ∀ i ∈ s, x i ≤ y i) : InGamma y s r := by
  classical
  have hh (t : Finset ι) (ht : t ⊆ s) : InGamma (t.piecewise y x) s r := by
    induction t using Finset.induction_on with
    | empty => simpa using h
    | @insert i t hi ih =>
      have hs : i ∈ s := ht (mem_insert_self _ _)
      have ht' : t ⊆ s := (subset_insert _ _).trans ht
      have he : (insert i t).piecewise y x = Function.update (t.piecewise y x) i (y i) := by
        funext j
        by_cases e : j = i
        · subst j; simp
        · simp [piecewise,Function.update_of_ne,e]
      rw [he]
      apply InGamma.update_up hs (ih ht')
      simpa [hi,Finset.piecewise] using hxy i hs
  have hfinal := hh s (subset_refl s)
  intro j hj
  have he : elem (s.piecewise y x) s j = elem y s j := by
    apply elem_congr_on
    intro i hi
    simp [piecewise,hi]
  exact he ▸ hfinal j hj


/-- First-order purity boundary: equality in the simplex Cauchy inequality
forces the actual coordinates to be uniform. -/
theorem gamma_ball_base_one {x p : ι → ℝ} {s : Finset ι}
    (h : InGamma x s 1) (hs : 0 < s.card) (hp : ∑ i ∈ s, p i = 1)
    (hpur : (s.card:ℝ)*(∑ i ∈ s, p i*p i) ≤ 1) :
    0 ≤ ∑ i ∈ s, x i*p i := by
  let d : ℝ := s.card
  have hd : 0 < d := by dsimp [d]; exact_mod_cast hs
  have hsum : ∑ i ∈ s, (d*p i-1)^2 ≤ 0 := by
    have e (i : ι) : (d*p i-1)^2 = d^2*(p i*p i)-2*d*p i+1 := by ring
    simp_rw [e,sum_add_distrib,sum_sub_distrib,← mul_sum,hp,sum_const,nsmul_eq_mul]
    change d^2*(∑ i ∈ s,p i*p i) - 2*d*1+d*1 ≤ 0
    change d*(∑ i ∈ s,p i*p i) ≤ 1 at hpur
    nlinarith only [mul_le_mul_of_nonneg_left hpur hd.le]
  have hconst (i : ι) (hi : i ∈ s) : p i = d⁻¹ := by
    have hb := (single_le_sum (s := s) (f := fun j => (d*p j-1)^2)
      (fun j _ => sq_nonneg _) hi).trans hsum
    have he : d*p i=1 := by nlinarith only [hb,sq_nonneg (d*p i-1)]
    calc
      p i = d⁻¹*(d*p i) := by rw [← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]
      _ = d⁻¹ := by rw [he,mul_one]
  have he := h 1 le_rfl
  rw [elem_one] at he
  calc
    _ = (∑ i ∈ s, x i)*d⁻¹ := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by rw [hconst i hi]
    _ ≥ 0 := mul_nonneg he (inv_nonneg.mpr hd.le)

/-- Second-order dual ball: an entirely algebraic proof using the sum
of the squares of x_i + (d-1) T p_i - T. -/
theorem gamma_ball_base_two {x p : ι → ℝ} {s : Finset ι}
    (h : InGamma x s 2) (hs : 2 ≤ s.card) (hp : ∑ i ∈ s, p i = 1)
    (hpur : ((s.card:ℝ)-1)*(∑ i ∈ s, p i*p i) ≤ 1) :
    0 ≤ ∑ i ∈ s, x i*p i := by
  let d : ℝ := s.card
  let T := ∑ i ∈ s,x i
  have hd : 2 ≤ d := by dsimp [d]; exact_mod_cast hs
  have hT : 0 ≤ T := by
    have he := h 1 (by decide)
    rwa [elem_one] at he
  have hf : ∑ i ∈ s,x i*x i ≤ T^2 := by
    linarith only [elem_two x s,h 2 le_rfl]
  by_cases hzero : T=0
  · have hx (i : ι) (hi : i ∈ s) : x i=0 := by
      have hsum := single_le_sum (s := s) (f := fun i => x i*x i)
        (fun j _ => mul_self_nonneg (x j)) hi
      nlinarith only [hf,hsum,hzero,sq_nonneg (x i)]
    rw [sum_eq_zero (fun i hi => by rw [hx i hi,zero_mul])]
  have hTp : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
  have hsq := sum_nonneg (s := s) (fun i _ => sq_nonneg (x i+(d-1)*T*p i-T))
  have hexpand (i : ι) :
      (x i+(d-1)*T*p i-T)^2 =
        x i*x i + ((d-1)*T)^2*(p i*p i) + T^2 +
        2*(d-1)*T*(x i*p i)-2*T*x i-2*(d-1)*T^2*p i := by ring
  simp only [hexpand,sum_add_distrib,sum_sub_distrib,← mul_sum,hp,sum_const,nsmul_eq_mul] at hsq
  change 0 ≤ (∑ i∈s,x i*x i) + ((d-1)*T)^2*(∑ i∈s,p i*p i) + d*T^2 +
    2*(d-1)*T*(∑ i∈s,x i*p i)-2*T*T-2*(d-1)*T^2*1 at hsq
  change (d-1)*(∑ i∈s,p i*p i) ≤ 1 at hpur
  have hp2 := mul_le_mul_of_nonneg_left hpur (mul_nonneg (show 0 ≤ d-1 by linarith) (sq_nonneg T))
  have hh : 0 ≤ 2*(d-1)*T*(∑ i∈s,x i*p i) := by nlinarith only [hsq,hf,hp2]
  exact nonneg_of_mul_nonneg_left (by simpa only [mul_comm (2*(d-1)*T)] using hh) (mul_pos (show 0 < 2*(d-1) by linarith) hTp)

end SN2
