import SN2.Corollaries
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite-dimensional variational dichotomy for the purity-ball dual.
No Lagrange multiplier or compact optimization theorem is used: the
unconstrained affine-ball minimizer is exhibited, and its positive
coordinates or its first intersection with a simplex face are returned. -/
noncomputable section
namespace SN2
namespace GammaVariational
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Feasible (b : ℝ) (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i)=1 ∧ (∑ i, p i*p i)≤1/b

/-- Walk from an existing negative witness to a nonpositive coordinate of the
unconstrained optimizer. A ratio attaining its finite maximum gives an exact
first zero, preserving trace, the original quadratic bound, and strict sign. -/
theorem boundary_mix [Nonempty ι] (p q x : ι → ℝ) (b : ℝ) (hp : Feasible b p)
    (hqt : ∑ i,q i=1) (hqF : ∑ i,q i*q i≤1/b)
    (hpx : ∑ i,p i*x i<0) (hqx : ∑ i,q i*x i<0) (hq : ∃ i,q i≤0) :
    ∃ v : ι → ℝ, Feasible b v ∧ (∑ i,v i*x i)<0 ∧ ∃ i,v i=0 := by
  classical
  by_cases hp0 : ∃ i,p i=0
  · exact ⟨p,hp,hpx,hp0⟩
  have hpos (i) : 0<p i := lt_of_le_of_ne (hp.1 i) (fun e => hp0 ⟨i,e.symm⟩)
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => -(q i)/(p i)) univ_nonempty
  let a := -(q k)/(p k)
  have ha (i) : -(q i) ≤ a*(p i) := (div_le_iff₀ (hpos i)).mp (hk i (mem_univ _))
  have hak : a*p k = -(q k) := div_mul_cancel₀ _ (hpos k).ne'
  have ha0 : 0≤a := by
    obtain ⟨i,hi⟩ := hq
    exact le_trans (div_nonneg (by linarith) (hp.1 i)) (hk i (mem_univ _))
  have h1 : 0<1+a := by linarith
  let v i := (q i+a*p i)/(1+a)
  have he (i) : v i*(1+a)= q i+a*p i := div_mul_cancel₀ _ h1.ne'
  have hnorm (i) : v i * v i * (1+a) ≤ q i*q i + a*(p i*p i) := by
    apply (mul_le_mul_iff_of_pos_right h1).mp
    have sq := mul_nonneg ha0 (sq_nonneg (q i-p i))
    nlinarith only [congrArg (fun z : ℝ => z*z) (he i),sq]
  refine ⟨v,⟨fun i => div_nonneg (by linarith only [ha i]) h1.le,?_,?_⟩,?_,k,?_⟩
  · apply (mul_left_inj' h1.ne').mp
    rw [sum_mul,one_mul]; simp_rw [he]
    rw [sum_add_distrib,← mul_sum,hqt,hp.2.1,mul_one]
  · apply (mul_le_mul_iff_of_pos_right h1).mp
    rw [sum_mul]
    apply (sum_le_sum (fun i (_: i ∈ univ) => hnorm i)).trans
    rw [sum_add_distrib,← mul_sum]
    nlinarith only [hqF,mul_le_mul_of_nonneg_left hp.2.2 ha0]
  · have eq : (∑ i,v i*x i)*(1+a)=(∑ i,q i*x i)+a*∑ i,p i*x i := by
      rw [sum_mul,mul_sum,← sum_add_distrib]
      apply sum_congr rfl; intro i _
      calc
        _ = (v i*(1+a))*x i := by ring
        _ = _ := by rw [he]; ring
    have hh : (∑ i,v i*x i)*(1+a) < 0 := by
      rw [eq]; exact add_neg_of_neg_of_nonpos hqx (mul_nonpos_of_nonneg_of_nonpos ha0 hpx.le)
    exact neg_of_mul_neg_left hh h1.le
  · apply (mul_left_inj' h1.ne').mp
    rw [he,zero_mul,hak,add_neg_cancel]

/-- The two alternatives used in the induction: a lower-dimensional
counterexample, or a positive affine transform violating the strict cap
obstruction on the *same* set of coordinates. -/
theorem ball_dichotomy [Nonempty ι] (p x : ι → ℝ) (b : ℝ)
    (hb : 0<b) (hbD : b < Fintype.card ι) (hp : Feasible b p)
    (hsx : 0≤∑ i,x i) (hpx : ∑ i,p i*x i<0) :
    (∃ v : ι → ℝ, Feasible b v ∧ (∑ i,v i*x i)<0 ∧ ∃ i,v i=0) ∨
    (∃ t c : ℝ, 0<t ∧ 0≤c ∧
      (∑ i,(t*x i+c))=(Fintype.card ι:ℝ)-b ∧
      (∑ i,(t*x i+c)*(t*x i+c))=(Fintype.card ι:ℝ)-b ∧
      ∀ i,t*x i+c<1) := by
  classical
  let D : ℝ := Fintype.card ι
  have hD : 0<D := hb.trans hbD
  let μ := (∑ i,x i)/D
  let z i := x i-μ
  have hμ : 0≤μ := div_nonneg hsx hD.le
  have hz : ∑ i,z i = 0 := by
    simp only [z,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    change _ - D*(_/D) = 0
    field_simp; ring
  let V := ∑ i,z i*z i
  have hv : 0<V := by
    have hsome : ∃ i,z i≠0 := by
      by_contra! all
      have hx (i) : x i=μ := sub_eq_zero.mp (all i)
      have e := sum_nonneg (s:=univ) fun i _ => mul_nonneg (hp.1 i) (show 0≤x i from (hx i) ▸ hμ)
      linarith
    obtain ⟨i,hi⟩ := hsome
    apply (mul_self_pos.mpr hi).trans_le
    exact single_le_sum (f:=fun j => z j*z j) (fun j _ => mul_self_nonneg _) (mem_univ _)
  let a := Real.sqrt ((1/b-1/D)/V)
  have hdif : 0<1/b-1/D := sub_pos.mpr (one_div_lt_one_div_of_lt hb hbD)
  have ha : 0<a := Real.sqrt_pos.mpr (div_pos hdif hv)
  have hav : a*a*V=1/b-1/D := by
    rw [← sq,show a^2=(1/b-1/D)/V by exact Real.sq_sqrt (div_nonneg hdif.le hv.le)]
    exact div_mul_cancel₀ _ hv.ne'
  let q i := 1/D-a*z i
  have hDmul : D*(1/D)=1 := by field_simp
  have hqt : ∑ i,q i = 1 := by
    simp only [q,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,hz,mul_zero,sub_zero]
    exact hDmul
  have hQ : ∑ i,q i*q i=1/b := by
    have e : ∀ i, q i*q i=(1/D)*(1/D) + (-2*a*(1/D))*z i + (a*a)*(z i*z i) := by intro i; unfold q; ring
    simp_rw [e]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum (a := -2*a*(1/D)),← mul_sum (a := a*a),sum_const,card_univ,nsmul_eq_mul,hz,mul_zero,add_zero]
    change D*(1/D*(1/D))+a*a*V=1/b
    rw [← mul_assoc,hDmul,one_mul,hav]; ring
  have hpq : ∑ i,p i*q i ≤ ∑ i,q i*q i := by
    have sqs := sum_nonneg (s:=univ) fun i _ => sq_nonneg (p i-q i)
    have e (i) : (p i-q i)^2=p i*p i+q i*q i-2*(p i*q i) := by ring
    simp_rw [e] at sqs
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum] at sqs
    linarith only [sqs,hQ,hp.2.2]
  let c₀ := 1/D+a*μ
  have hax (i) : a*x i=c₀-q i := by simp [c₀,q,z]; ring
  have prodScore (v : ι→ℝ) (ht : ∑i,v i=1) :
      a*(∑i,v i*x i) = c₀-∑i,v i*q i := by
    rw [mul_sum,← one_mul c₀,← ht,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl; intro i _
    calc
      _ = v i*(a*x i) := by ring
      _ = _ := by rw [hax]; ring
  have hqscore : ∑ i,q i*x i < 0 := by
    apply (mul_lt_mul_iff_of_pos_left ha).mp
    rw [mul_zero,prodScore q hqt]
    linarith only [prodScore p hp.2.1,mul_neg_of_pos_of_neg ha hpx,hpq]
  by_cases hq : ∃ i, q i≤0
  · exact Or.inl (boundary_mix p q x b hp hqt hQ.le hpx hqscore hq)
  right
  push Not at hq
  let t := b*a
  let c := 1-b*c₀
  have ey (i) : t*x i+c=1-b*q i := by dsimp [t,c]; rw [mul_assoc,hax]; ring
  have hc : 0≤c := by
    have h := prodScore q hqt
    rw [hQ] at h
    have hc₀ : c₀ < 1/b := by linarith only [h,mul_neg_of_pos_of_neg ha hqscore]
    dsimp [c]
    exact sub_nonneg.mpr (by calc
      b*c₀ ≤ b*(1/b) := mul_le_mul_of_nonneg_left hc₀.le hb.le
      _ = 1 := by field_simp)
  have e₁ : (∑ i,(t*x i+c))=(Fintype.card ι:ℝ)-b := by
    calc
      _ = ∑ i, (1-b*q i) := sum_congr rfl fun i _ => ey i
      _ = _ := by simp [sum_sub_distrib,← mul_sum,hqt]
  have e₂ : (∑ i,(t*x i+c)*(t*x i+c))=(Fintype.card ι:ℝ)-b := by
    have e (i) : (t*x i+c)*(t*x i+c) = 1+(-2*b)*q i+b*b*(q i*q i) := by rw [ey]; ring
    simp_rw [e]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum (a := -2*b),← mul_sum (a := b*b),hQ,hqt]
    simp
    field_simp
    ring
  exact ⟨t,c,mul_pos hb ha,hc,e₁,e₂,fun i => by rw [ey]; linarith only [mul_pos hb (hq i)]⟩

end GammaVariational
end SN2
