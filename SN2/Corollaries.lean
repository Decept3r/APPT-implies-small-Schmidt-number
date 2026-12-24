import SN2.LowOrders

/-! General spectral inequalities in Section 2.1. This file does not assume
any unproved property of a matrix. The Gårding cone hypothesis is stated
explicitly; applying it to k-block-positive spectra still needs Theorem 6. -/

open Finset
noncomputable section
namespace SN2
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The capped sum appearing in Corollary 8. -/
def cappedCharge (x : ι → ℝ) (a : ℝ) : ℝ :=
  ∑ i, min (x i) a * (min (x i) a - a)

/-- Equation (3) in the manuscript, for every order present in the cone. -/
theorem gamma_recurrence {x : ι → ℝ} {q : ℕ} (hg : InGamma x univ (q+1))
    (ht : ∑ i, x i = 1) {a : ℝ} (ha : 0 ≤ a) {r : ℕ} (hr : r+2 ≤ q) :
    cappedCharge x a * elem x univ (r+1) ≤
      (1-((r:ℝ)+2)*a)*elem x univ (r+2) - ((r:ℝ)+3)*elem x univ (r+3) := by
  have hdel (i : ι) := InGamma.erase (mem_univ i) hg
  have hstep (i : ι) :
      min (x i) a * (min (x i) a-a) * elem x univ (r+1) ≤
      x i*elem x univ (r+2) - x i*elem x (univ.erase i) (r+2) -
      a*(x i*elem x (univ.erase i) (r+1)) := by
    have h1 := elem_step (mem_univ i) x r
    have h2 := elem_step (mem_univ i) x (r+1)
    rw [h2]
    rcases le_total (x i) a with hi | hi
    · rw [min_eq_left hi, h1]
      linarith only [mul_nonneg (mul_nonneg (sq_nonneg (x i)) (sub_nonneg.mpr hi))
        (hdel i r (by omega))]
    · rw [min_eq_right hi]
      linarith only [mul_nonneg (mul_nonneg (ha.trans hi) (sub_nonneg.mpr hi))
        (hdel i (r+1) (by omega))]
  have ss := sum_le_sum (s := univ) (fun i _ => hstep i)
  simp only [sum_sub_distrib, ← sum_mul, ← mul_sum, elem_count, ht, one_mul, cappedCharge] at ss ⊢
  push_cast at ss
  linarith only [ss]


/-- Corollary 8, normalized, for every q >= 4 rather than only q = 4. -/
theorem cor8_general {x : ι → ℝ} (k : ℕ) (hg : InGamma x univ (k+5))
    (ht : ∑ i, x i = 1) {a : ℝ} (ha : 0 ≤ a)
    (ha' : ((k:ℝ)+4)*a ≤ 1) :
    2*((k:ℝ)+4)*cappedCharge x a ≤ 1-((k:ℝ)+4)*a := by
  let e := elem x univ
  let d := cappedCharge x a
  let K : ℝ := k
  have hK : 0 ≤ K := by dsimp [K]; positivity
  change 2*(K+4)*d ≤ 1-(K+4)*a
  by_contra! hd
  have dpos : 0 < d := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(K+4) by linarith) hn
    change (K+4)*a ≤ 1 at ha'
    linarith
  have hh (j : ℕ) (hj : j ≤ k+5) : 0 ≤ e j := hg j hj
  have e1 : e 1 = 1 := by dsimp [e]; rw [elem_one,ht]
  have hrec (r : ℕ) (hr : r ≤ k+2) :
      d*e (r+1) ≤ (1-((r:ℝ)+2)*a)*e (r+2) - ((r:ℝ)+3)*e (r+3) := by
    exact gamma_recurrence (q := k+4) hg ht ha (by omega)
  have epos (r : ℕ) (hr : r ≤ k+3) : 0 < e (r+1) := by
    induction r with
    | zero => norm_num [e1]
    | succ r ih =>
      have h := hrec r (by omega)
      have hp := ih (by omega)
      have hpos := mul_pos dpos hp
      have h2 := hh (r+2) (by omega)
      have h3 := hh (r+3) (by omega)
      nlinarith only [h, hpos, mul_nonneg (show 0 ≤ ((r:ℝ)+2)*a by positivity) h2,
        mul_nonneg (show 0 ≤ (r:ℝ)+3 by positivity) h3]
  have e2 : 2*e 2 ≤ 1 := by
    have h := elem_two x univ
    rw [ht,one_pow] at h
    exact le_trans (le_of_eq h) (sub_le_self _ (sum_nonneg fun i _ => mul_self_nonneg _))
  have ep : 0 < e (k+2) := epos (k+1) (by omega)
  have ep' : 0 < e (k+3) := epos (k+2) (by omega)
  have ep'' : 0 < e (k+4) := epos (k+3) le_rfl
  have lowerRat : (K+2)*e (k+2) ≤ e (k+1) := by
    cases k with
    | zero => simpa [K,e1] using e2
    | succ k =>
      have h := hrec k (by omega)
      have hprev := hh (k+1) (by omega)
      have hmid := hh (k+2) (by omega)
      dsimp [K]
      push_cast
      nlinarith only [h, mul_nonneg dpos.le hprev,
        mul_nonneg (show 0 ≤ ((k:ℝ)+2)*a by positivity) hmid]
  have hcoef : (K+4)*(1-(K+2)*(a+d)) < K+3 := by
    have h0 : 1 < 2*(K+4)*(a+d) := by
      nlinarith only [hd, mul_nonneg (show 0 ≤ K+4 by linarith) ha]
    have h1 : 0 ≤ K*(K+4)*(a+d) := by positivity
    nlinarith only [h0,h1]
  have hfirst : (K+3)*e (k+3) ≤ (1-(K+2)*(a+d))*e (k+2) := by
    have h := hrec k (by omega)
    change d*e (k+1) ≤ (1-(K+2)*a)*e (k+2)-(K+3)*e (k+3) at h
    linarith only [h,mul_le_mul_of_nonneg_left lowerRat dpos.le]
  have hrat : (K+4)*e (k+3) < e (k+2) := by
    have hscaled := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ K+4 by linarith)
    have hstrict := mul_lt_mul_of_pos_right hcoef ep
    have hpay : (K+3)*((K+4)*e (k+3)) < (K+3)*e (k+2) := by
      linarith only [hscaled,hstrict]
    exact lt_of_mul_lt_mul_left hpay (show 0 ≤ K+3 by linarith)
  have hcoef' : 1-(K+3)*a-(K+4)*d < 1/2 := by
    nlinarith only [hd, mul_nonneg (show 0 ≤ K+2 by linarith) ha]
  have hlast : (K+4)*e (k+4) < e (k+3)/2 := by
    have h := hrec (k+1) (by omega)
    push_cast at h
    change d*e (k+2) ≤ (1-(K+1+2)*a)*e (k+3)-(K+1+3)*e (k+4) at h
    have hstrict := mul_lt_mul_of_pos_left hrat dpos
    have hstrict' := mul_lt_mul_of_pos_right hcoef' ep'
    linarith only [h,hstrict,hstrict']
  have h := hrec (k+2) (by omega)
  push_cast at h
  change d*e (k+3) ≤ (1-(K+2+2)*a)*e (k+4)-(K+2+3)*e (k+5) at h
  have hstrict := mul_lt_mul_of_pos_left hlast dpos
  have hstrict' := mul_lt_mul_of_pos_right hd ep''
  nlinarith only [h,hstrict,hstrict',mul_nonneg (show 0 ≤ K+5 by linarith) (hh (k+5) le_rfl)]


/-- Elementary symmetric polynomial homogeneity for an arbitrary finite set. -/
theorem elem_scale (c : ℝ) (x : ι → ℝ) (s : Finset ι) (j : ℕ) :
    elem (fun i => c*x i) s j = c^j * elem x s j := by
  unfold elem
  rw [mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp ht).2]

theorem cappedCharge_scale (c : ℝ) (hc : 0 ≤ c) (x : ι → ℝ) (a : ℝ) :
    cappedCharge (fun i => c*x i) (c*a) = c^2*cappedCharge x a := by
  unfold cappedCharge
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rcases le_total (x i) a with h | h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h hc)]
    ring
  · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h hc)]
    ring

/-- Corollary 8, homogeneous form: the factor 2q is moved to the left.
This includes trace zero, for which order two already forces x = 0. -/
theorem cor8_homogeneous {x : ι → ℝ} (k : ℕ) (hg : InGamma x univ (k+5))
    {a : ℝ} (ha : 0 ≤ a) (ha' : ((k:ℝ)+4)*a ≤ ∑ i, x i) :
    2*((k:ℝ)+4)*cappedCharge x a ≤
      (∑ i, x i)*((∑ i, x i)-((k:ℝ)+4)*a) := by
  let T := ∑ i, x i
  have hT : 0 ≤ T := by
    have h := hg 1 (by omega)
    rw [elem_one] at h
    exact h
  rcases hT.eq_or_lt with ht | ht
  · have hsum := elem_two x univ
    change 2*elem x univ 2 = T^2 - ∑ i, x i*x i at hsum
    have hp := hg 2 (by omega)
    have hzero : ∑ i, x i*x i = 0 := by
      have h := sum_nonneg (s := univ) (fun i _ => mul_self_nonneg (x i))
      nlinarith only [hsum,hp,ht,h]
    have hx : ∀ i, x i = 0 := by
      intro i
      have h := single_le_sum (f := fun i => x i*x i) (s := univ)
        (fun j _ => mul_self_nonneg (x j)) (mem_univ i)
      nlinarith only [h,hzero,sq_nonneg (x i)]
    have ha0 : a = 0 := by
      change ((k:ℝ)+4)*a ≤ T at ha'
      have hk : 0 ≤ (k:ℝ)*a := by positivity
      nlinarith only [ha,ha',ht,hk]
    simp [hx,ha0,cappedCharge]
  · let c := T⁻¹
    have hc : 0 < c := inv_pos.mpr ht
    have hnorm : ∑ i, c*x i = 1 := by rw [← mul_sum]; exact inv_mul_cancel₀ ht.ne'
    have hgamma : InGamma (fun i => c*x i) univ (k+5) := by
      intro r hr
      rw [elem_scale]
      exact mul_nonneg (pow_nonneg hc.le _) (hg r hr)
    have hcap : ((k:ℝ)+4)*(c*a) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left ha' hc.le
      change c*(((k:ℝ)+4)*a) ≤ c*T at h
      rw [show c*T = 1 by exact inv_mul_cancel₀ ht.ne'] at h
      linarith only [h]
    have h := cor8_general k hgamma hnorm (mul_nonneg hc.le ha) hcap
    rw [cappedCharge_scale c hc.le] at h
    change 2*((k:ℝ)+4)*(T⁻¹ ^ 2*cappedCharge x a) ≤ 1-((k:ℝ)+4)*(T⁻¹*a) at h
    field_simp [ht.ne'] at h
    change _ ≤ T*(T-((k:ℝ)+4)*a)
    linarith only [h]

/-- Iterating Lemma 5: delete a chosen set of t coordinates from the
Gårding cone of order r+t. The coordinates need not be distinct in value. -/
theorem InGamma.eraseMany {x : ι → ℝ} {s t : Finset ι} {r : ℕ}
    (ht : t ⊆ s) (h : InGamma x s (r+t.card)) :
    InGamma x (s \ t) r := by
  induction t using Finset.induction_on generalizing s with
  | empty => simpa using h
  | @insert i t hi ih =>
    have hs : i ∈ s := ht (mem_insert_self _ _)
    have ht' : t ⊆ s.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun e => hi (e ▸ hj),ht (mem_insert_of_mem hj)⟩
    rw [card_insert_of_notMem hi,← Nat.add_assoc] at h
    have h' := InGamma.erase hs h
    have E : s \ insert i t = s.erase i \ t := by
      ext j
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [E]
    exact ih ht' h'

/-- Corollary 7: the Frobenius-vs-trace bound for every remaining
sublist after t deletions from a cone of order t+2. -/
theorem cor7_remaining {x : ι → ℝ} {s t : Finset ι}
    (ht : t ⊆ s) (hg : InGamma x s (2+t.card)) :
    Real.sqrt (∑ i ∈ s \ t, x i*x i) ≤ ∑ i ∈ s \ t, x i := by
  have h := InGamma.eraseMany ht hg
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  rw [elem_one] at h1
  apply (Real.sqrt_le_iff).2
  refine ⟨h1,?_⟩
  linarith only [elem_two x (s \ t),h2]


/-- A nonnegative list has nonnegative elementary symmetric polynomials. -/
theorem elem_nonneg_of_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (s : Finset ι) (j : ℕ) : 0 ≤ elem x s j := by
  unfold elem
  exact sum_nonneg (fun t _ => prod_nonneg (fun i _ => hx i))

theorem elem_mono_set {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {s t : Finset ι} (hst : s ⊆ t) (j : ℕ) :
    elem x s j ≤ elem x t j := by
  unfold elem
  exact sum_le_sum_of_subset_of_nonneg
    (fun u hu => mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp hu).1.trans hst,(mem_powersetCard.mp hu).2⟩)
    (fun u _ _ => prod_nonneg (fun i _ => hx i))

/-- Corollary 9's precise clipped-sum estimate, without restricting the
order of the cone. The hypothesis e_(r+1) >= a e_r is exactly the expansion
of the elementary symmetric polynomial with one extra coordinate -a. -/
theorem cor9_clipped {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {a : ℝ} (ha : 0 < a)
    (j : ℕ) (h : ∀ r ≤ j, a*elem x univ r ≤ elem x univ (r+1)) :
    ((j:ℝ)+1)*a ≤ ∑ i, min (x i) a := by
  have hpos (r : ℕ) (hr : r ≤ j+1) : 0 < elem x univ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      exact (mul_pos ha (ih (by omega))).trans_le (h r (by omega))
  have hval := hpos (j+1) le_rfl
  have hpay (i : ι) :
      a*(x i*elem x (univ.erase i) j) ≤ min (x i) a*elem x univ (j+1) := by
    have h1 := elem_step (mem_univ i) x j
    have h2 := elem_nonneg_of_nonneg hx (univ.erase i) (j+1)
    have hm := elem_mono_set hx (erase_subset i univ) j
    rcases le_total (x i) a with e | e
    · rw [min_eq_left e]
      have hm' := (mul_le_mul_of_nonneg_left hm ha.le).trans (h j le_rfl)
      linarith only [mul_le_mul_of_nonneg_left hm' (hx i)]
    · rw [min_eq_right e]
      have h' : x i*elem x (univ.erase i) j ≤ elem x univ (j+1) := by linarith
      exact mul_le_mul_of_nonneg_left h' ha.le
  have hsum := sum_le_sum (s := univ) fun i _ => hpay i
  rw [← mul_sum,elem_count,← sum_mul] at hsum
  push_cast at hsum
  exact le_of_mul_le_mul_right (by linarith only [hsum]) hval


/-- Reindex elementary symmetric functions along an injection. -/
theorem elem_map {κ : Type} [DecidableEq κ] (f : ι ↪ κ) (x : κ → ℝ)
    (s : Finset ι) (r : ℕ) :
    elem x (s.map f) r = elem (x ∘ f) s r := by
  unfold elem
  symm
  apply sum_bij (fun t _ => t.map f)
  · intro t ht
    exact mem_powersetCard.mpr
      ⟨map_subset_map.mpr (mem_powersetCard.mp ht).1,
        by rw [card_map,(mem_powersetCard.mp ht).2]⟩
  · intro a _ b _ e
    exact map_injective f e
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨u,hu,he⟩ := subset_map_iff.mp hs
    refine ⟨u,mem_powersetCard.mpr ⟨hu,?_⟩,he.symm⟩
    rw [← hc,he,card_map]
  · intro t _
    rw [prod_map]
    rfl

/-- Corollary 9 on the exact padded clipped spectrum. This theorem is
independent of any conjectural spectral characterization of witnesses. -/
theorem cor9_of_gamma {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {a : ℝ} (ha : 0 < a)
    (j : ℕ) (hg : InGamma (slots (-a) x) (univ : Finset (Option ι)) (j+1)) :
    ((j:ℝ)+1)*a ≤ ∑ i, min (x i) a := by
  apply cor9_clipped hx ha j
  intro r hr
  have h := hg (r+1) (by omega)
  rw [elem_step (mem_univ none) (slots (-a) x) r] at h
  have hmap : (univ : Finset (Option ι)).erase none =
      (univ : Finset ι).map ⟨some,Option.some_injective _⟩ := by
    ext i
    cases i <;> simp
  rw [hmap,elem_map,elem_map] at h
  change 0 ≤ elem x univ (r+1) + (-a)*elem x univ r at h
  linarith

end SN2
