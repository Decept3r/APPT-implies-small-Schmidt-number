import SN2.Bridges
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A finite, positive, rational Gaussian cubature for the local board maps.
All mixed complex moments up to bidegree (5,5) are exact. No measure, random
variable, unitary design or numerical approximation enters the statement. -/
namespace SN2.Wick
open scoped BigOperators
open Finset

abbrev GI := ℤ × ℤ
def val (a : GI) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * Complex.I
def gm (a b : GI) : GI := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def gc (a : GI) : GI := (a.1,-a.2)
def gp (a : GI) : ℕ → GI
  | 0 => (1,0)
  | k+1 => gm (gp a k) a
def times (k : ℤ) (a : GI) : GI := (k*a.1,k*a.2)

theorem val_gm (a b : GI) : val (gm a b) = val a * val b := by
  apply Complex.ext <;> simp [val,gm,Complex.mul_re,Complex.mul_im]
theorem val_int (k : ℤ) : val (k,0) = (k:ℂ) := by simp [val]
theorem val_origin : val 0 = 0 := by simp [val]
theorem val_gc (a : GI) : val (gc a) = star (val a) := by
  apply Complex.ext <;> simp [val,gc,Complex.mul_re,Complex.mul_im]
theorem val_gp (a : GI) (k : ℕ) : val (gp a k) = val a ^ k := by
  induction k with
  | zero => simp [gp,val]
  | succ k ih => rw [gp,val_gm,ih,pow_succ]
theorem val_times (k : ℤ) (a : GI) : val (times k a) = (k:ℂ)*val a := by
  simp [times,val]; ring
def valAdd : GI →+ ℂ where
  toFun := val
  map_zero' := by simp [val]
  map_add' a b := by simp [val]; ring

def rNum (k : Fin 6) : ℤ := ![0,1,2,3,4,6] k
def rwNum (k : Fin 6) : ℤ := ![34125,20736,90720,14080,10287,152] k
def dNum (k : Fin 12) : GI :=
  ![(5,0),(0,5),(-5,0),(0,-5),(3,4),(3,-4),(-3,4),(-3,-4),
    (4,3),(4,-3),(-4,3),(-4,-3)] k
def dwNum (k : Fin 12) : ℤ := if k.val < 4 then 1054 else 625
abbrev Atom := Fin 6 × Fin 12
def pointNum (a : Atom) : GI := times (rNum a.1) (dNum a.2)
def weightNum (a : Atom) : ℤ := rwNum a.1*dwNum a.2
def den : ℤ := 170100*9216

/-- The kernel checks only integer arithmetic on the explicitly listed 72 atoms. -/
theorem integer_moments : ∀ p q : Fin 6,
    (∑ a : Atom, times (weightNum a)
      (gm (gp (pointNum a) p.val) (gp (gc (pointNum a)) q.val))) =
    if p=q then (den*(p.val.factorial:ℤ)*10^(p.val+q.val),0) else 0 := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 16000000 in
  decide +kernel

noncomputable def point (a : Atom) : ℂ := val (pointNum a) / 10
noncomputable def weight (a : Atom) : ℝ := (weightNum a:ℝ) / (den:ℝ)

theorem weight_pos (a : Atom) : 0 < weight a := by
  have hw : ∀ a : Atom, 0 < weightNum a := by decide
  exact div_pos (by exact_mod_cast hw a) (by norm_num [den])

theorem moment {p q : ℕ} (hp : p ≤ 5) (hq : q ≤ 5) :
    ∑ a : Atom, (weight a:ℂ) * point a ^ p * (star (point a))^q =
      if p=q then (p.factorial:ℂ) else 0 := by
  let ip : Fin 6 := ⟨p,by omega⟩
  let iq : Fin 6 := ⟨q,by omega⟩
  have h := congrArg valAdd (integer_moments ip iq)
  have hden : (den:ℂ) ≠ 0 := by norm_num [den]
  have hten : (10:ℂ)^(p+q) ≠ 0 := pow_ne_zero _ (by norm_num)
  have st : star (10:ℂ) = 10 := by norm_num [Complex.ext_iff]
  have scale (a : Atom) :
      (weight a:ℂ) * point a ^ p * (star (point a))^q =
      ((weightNum a : ℂ) * val (pointNum a)^p * (star (val (pointNum a)))^q) /
        ((den:ℂ)*10^(p+q)) := by
    simp only [weight,point,Complex.ofReal_div,Complex.ofReal_intCast,star_div₀,
      st,div_pow,pow_add]
    ring
  simp_rw [scale]
  rw [← Finset.sum_div]
  simp only [map_sum] at h
  change (∑ a : Atom, val _) = val _ at h
  simp only [val_times,val_gm,val_gp,val_gc,ip,iq,mul_assoc] at h
  by_cases e : p=q
  · subst q
    simp only [ite_true,val_int,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] at h ⊢
    apply (div_eq_iff (mul_ne_zero hden hten)).2
    calc
      _ = (den:ℂ) * (p.factorial:ℂ) * 10^(p+p) := by simpa only [mul_assoc] using h
      _ = _ := by ring
  · have ne : (⟨p,hp.trans_lt (by decide)⟩ : Fin 6) ≠ ⟨q,hq.trans_lt (by decide)⟩ :=
      fun h => e (congrArg Fin.val h)
    simp only [ne,e,ite_false,val_origin] at h ⊢
    simpa only [mul_assoc,h,zero_div]

end SN2.Wick
