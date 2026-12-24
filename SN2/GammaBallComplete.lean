import SN2.GammaBall
import SN2.GammaVariational

/-! General dual purity ball: an induction on the elementary-symmetric
order. A boundary coordinate from the finite variational dichotomy
is deleted without changing the quadratic budget; the positive affine
alternative contradicts the strict cap obstruction. -/
open Finset
noncomputable section
namespace SN2
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem elem_subtype (x : ι → ℝ) (s : Finset ι) (r : ℕ) :
    elem (fun i : s => x i) univ r = elem x s r := by
  have e : (univ : Finset s).map (Function.Embedding.subtype (· ∈ s)) = s := by
    rw [univ_map_subtype]
    ext i
    simp
  calc
    _ = elem x ((univ : Finset s).map (Function.Embedding.subtype (· ∈ s))) r :=
      (elem_map _ _ _ _).symm
    _ = _ := by rw [e]

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_subtype_ball (s : Finset ι) (x : ι → ℝ) :
    (∑ i : s,x i) = ∑ i ∈ s,x i := by
  rw [← sum_attach s,univ_eq_attach]

theorem gamma_nonneg_full {x : ι → ℝ} {s : Finset ι}
    (h : InGamma x s s.card) {i : ι} (hi : i ∈ s) : 0 ≤ x i := by
  have ht : s.erase i ⊆ s := erase_subset _ _
  have hd : s.card=1+(s.erase i).card := by
    rw [card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    omega
  have hg : InGamma x s (1+(s.erase i).card) := hd ▸ h
  have hdel := InGamma.eraseMany ht hg
  have he : s \ (s.erase i) = {i} := by
    ext j
    by_cases hji : j=i
    · simp [hji,hi]
    · simp [hji,mem_sdiff,mem_erase]
  rw [he] at hdel
  simpa [elem_one] using hdel 1 le_rfl

/-- The exact dual Euclidean ball in the trace-one nonnegative simplex, in
every finite set and every valid order. The argument in fact allows any
scalar list in the original cone; no ordering hypothesis is used. -/
theorem gamma_ball_induction (r : ℕ) {x p : ι → ℝ} {s : Finset ι}
    (hr : 1 ≤ r) (hd : r ≤ s.card) (hg : InGamma x s r)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s,p i = 1)
    (hF : ((s.card:ℝ)-(r:ℝ)+1)*(∑ i ∈ s,p i*p i) ≤ 1) :
    0 ≤ ∑ i ∈ s,x i*p i := by
  induction r using Nat.strong_induction_on generalizing x p s with
  | h r ih =>
    by_cases hr1 : r=1
    · subst r
      exact gamma_ball_base_one hg (by omega) ht (by simpa using hF)
    by_cases hr2 : r=2
    · subst r
      apply gamma_ball_base_two hg hd ht
      convert hF using 2
      norm_num
      ring
    by_cases heq : r=s.card
    · subst r
      exact sum_nonneg (fun i hi => mul_nonneg (gamma_nonneg_full hg hi) (hp i hi))
    by_contra! hn
    let b : ℝ := (s.card:ℝ)-(r:ℝ)+1
    have hbo : 0 < b := by
      have : (r:ℝ) ≤ s.card := by exact_mod_cast hd
      unfold b; linarith
    have hrr : 3 ≤ r := by omega
    have hbc : b < Fintype.card s := by
      have : (3:ℝ) ≤ r := by exact_mod_cast hrr
      simp only [Fintype.card_coe,b]; linarith
    let xs : s → ℝ := fun i => x i
    let ps : s → ℝ := fun i => p i
    let : Nonempty s := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
      exact ⟨⟨i,hi⟩⟩
    have hp' : GammaVariational.Feasible b ps := by
      refine ⟨fun i => hp i i.property,?_,?_⟩
      · exact (sum_subtype_ball s p).trans ht
      · change (∑ i : s,p i*p i) ≤ 1/b
        rw [sum_subtype_ball s (fun i => p i*p i)]
        apply (le_div_iff₀ hbo).mpr
        rw [mul_comm]
        exact hF
    have hG : InGamma xs univ r := by
      intro j hj
      rw [show elem xs univ j=elem x s j from elem_subtype x s j]
      exact hg j hj
    have hx' : 0 ≤ ∑ i, xs i := by
      have h := hG 1 hr
      rwa [elem_one] at h
    have hnx : (∑ i,ps i*xs i) < 0 := by
      change (∑ i : s,p i*x i) < 0
      rw [sum_subtype_ball s (fun i=>p i*x i)]
      simpa only [mul_comm] using hn
    rcases GammaVariational.ball_dichotomy ps xs b hbo hbc hp' hx' hnx with
      ⟨v,hv,hvn,i,hi⟩ | ⟨t,c,htc,hc,htr,hxs,hcap⟩
    · let q (j : ι) : ℝ := if hj : j ∈ s then v ⟨j,hj⟩ else 0
      have hq (j : s) : q j=v j := by simp [q,j.property]
      have hqi : q i=0 := (hq i).trans hi
      have hqt : (∑ j ∈ s, q j)=1 := by
        rw [←sum_subtype_ball s q]
        simpa only [hq] using hv.2.1
      have hqF : (∑ j ∈ s,q j*q j) ≤ 1/b := by
        rw [←sum_subtype_ball s (fun j => q j*q j)]
        simpa only [hq] using hv.2.2
      have hqn : (∑ j ∈ s,x j*q j)<0 := by
        rw [←sum_subtype_ball s (fun j => x j*q j)]
        simpa only [hq,mul_comm] using hvn
      have hde : (s.erase i).card = s.card-1 := card_erase_of_mem i.property
      have hb' : (((s.erase i).card:ℕ):ℝ)-((r-1:ℕ):ℝ)+1 = b := by
        rw [hde]
        push_cast [Nat.cast_sub (by omega : 1≤s.card),Nat.cast_sub hr]
        unfold b; ring
      have hur : 1 ≤ r-1 := by omega
      have hud : r-1 ≤ (s.erase i).card := by omega
      have hug : InGamma x (s.erase i) (r-1) := by
        have hh : InGamma x s ((r-1)+1) := by convert hg using 1 <;> omega
        exact InGamma.erase i.property hh
      have ht' : (∑ j ∈ s.erase i,q j)=1 := by
        simpa only [hqi,add_zero] using (sum_erase_add _ q i.property).trans hqt
      have hf' : ((s.erase i).card:ℝ)-((r-1:ℕ):ℝ)+1 = b := hb'
      have hFs' : (((s.erase i).card:ℝ)-((r-1:ℕ):ℝ)+1)*(∑ j ∈ s.erase i,q j*q j)≤1 := by
        rw [hf']
        rw [mul_comm]
        apply (le_div_iff₀ hbo).mp
        rw [show (∑ j ∈ s.erase i,q j*q j)=(∑ j ∈ s,q j*q j) from by
          simpa only [hqi,mul_zero,add_zero] using sum_erase_add s (fun j=>q j*q j) i.property]
        exact hqF
      have hh := ih (r-1) (by omega) hur hud hug (p:=q)
        (fun j hj => by simpa [q,(mem_erase.mp hj).2] using hv.1 ⟨j,(mem_erase.mp hj).2⟩) ht' hFs'
      have ee : (∑ j ∈ s.erase i,x j*q j)=(∑ j ∈ s,x j*q j) := by
        simpa only [hqi,mul_zero,add_zero] using sum_erase_add s (fun j=>x j*q j) i.property
      rw [ee] at hh
      linarith
    · let l := r-3
      have hl : r=l+3 := by omega
      let y : s → ℝ := fun j => t*xs j+c
      have hyl : InGamma y univ (l+3) := by
        rw [←hl]
        have hh : InGamma (fun j=>t*xs j) univ r := by
          intro j hj
          rw [elem_scale]
          exact mul_nonneg (pow_nonneg htc.le _) (hG j hj)
        exact hh.coordinatewise (fun j _ => by dsimp [y]; linarith)
      have hn' : (Fintype.card s:ℝ)-b=(l:ℝ)+2 := by
        simp only [Fintype.card_coe,b]
        have he : (r:ℝ)=(l:ℝ)+3 := by exact_mod_cast hl
        linarith
      exact gamma_ball_obstruction l (x:=y) (htr.trans hn') (hxs.trans hn') hcap hyl

/-- Full finite-type form of the pure spectral dual-ball criterion. -/
theorem gamma_ball {x p : ι → ℝ} (r : ℕ)
    (hr : 1 ≤ r) (hd : r ≤ Fintype.card ι)
    (hg : InGamma x univ r) (hp : ∀ i,0≤p i) (ht : ∑ i,p i=1)
    (hF : ((Fintype.card ι:ℝ)-(r:ℝ)+1)*(∑ i,p i*p i)≤1) :
    0 ≤ ∑ i,x i*p i :=
  gamma_ball_induction r hr (by simpa using hd) hg (fun i _ => hp i) ht (by simpa using hF)

end SN2
#print axioms SN2.gamma_ball
