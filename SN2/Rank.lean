import SN2.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Closedness of the two-product-vector condition by elimination. -/
open Matrix
open scoped ComplexOrder
noncomputable section
namespace SN2
set_option maxHeartbeats 1600000
variable {m n : ℕ}

theorem RankLeTwo.smul {x : Space m n → ℂ} (h : RankLeTwo x) (a : ℂ) :
    RankLeTwo (a • x) := by
  obtain ⟨u,v,b,d,e⟩ := h
  refine ⟨a • u,a • v,b,d,fun i j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, e]
  ring

def minor (x : Space m n → ℂ) (i k : Fin m) (j l : Fin n) :=
  x (i,j)*x (k,l) - x (i,l)*x (k,j)

theorem rank_iff_minors (x : Space m n → ℂ) :
    RankLeTwo x ↔ ∀ i k r j l s,
      minor x i k j l * x (r,s) =
        minor x r k j l * x (i,s) + minor x i r j l * x (k,s) := by
  constructor
  · rintro ⟨a,c,b,d,h⟩ i k r j l s
    simp only [minor,h]
    ring
  intro h
  by_cases hp : ∃ i k j l, minor x i k j l ≠ 0
  · obtain ⟨i,k,j,l,hp⟩ := hp
    refine ⟨fun r => minor x r k j l / minor x i k j l,
      fun r => minor x i r j l / minor x i k j l, fun s => x (i,s), fun s => x (k,s),
      fun r s => ?_⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← h, mul_div_cancel_left₀ _ hp]
  push Not at hp
  by_cases hx : ∃ i j, x (i,j) ≠ 0
  · obtain ⟨i,j,hn⟩ := hx
    refine ⟨fun r => x (r,j)/x (i,j),0,fun s => x (i,s),0,fun r s => ?_⟩
    have e := sub_eq_zero.mp (hp i r j s)
    simp only [Pi.zero_apply,zero_mul,add_zero]
    rw [div_mul_eq_mul_div, eq_div_iff hn, mul_comm, e, mul_comm]
  push Not at hx
  exact ⟨0,0,0,0,fun i j => by simp [hx]⟩

theorem rank_closed (m n : ℕ) : IsClosed {x : Space m n → ℂ | RankLeTwo x} := by
  simp only [rank_iff_minors, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun r =>
    isClosed_iInter fun j => isClosed_iInter fun l => isClosed_iInter fun s =>
      isClosed_eq (by unfold minor; fun_prop) (by unfold minor; fun_prop)

theorem rank_single (p : Space m n) :
    RankLeTwo (Pi.single p 1 : Space m n → ℂ) := by
  refine ⟨Pi.single p.1 1,0,Pi.single p.2 1,0,fun i j => ?_⟩
  obtain ⟨k,l⟩ := p
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi,hj]

theorem SchmidtLeTwo.zero : SchmidtLeTwo (0 : Op m n) :=
  ⟨0,fun k => k.elim0,fun k => k.elim0,by simp⟩

theorem SchmidtLeTwo.add {R S : Op m n} (hr : SchmidtLeTwo R) (hs : SchmidtLeTwo S) :
    SchmidtLeTwo (R+S) := by
  obtain ⟨k,x,h,rfl⟩ := hr
  obtain ⟨l,y,g,rfl⟩ := hs
  refine ⟨k+l,Fin.append x y,fun i => ?_,?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using h j
    · simpa only [Fin.append_right] using g j
  · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right]

theorem SchmidtLeTwo.smul {R : Op m n} (hr : SchmidtLeTwo R) {t : ℝ} (ht : 0 ≤ t) :
    SchmidtLeTwo (t • R) := by
  obtain ⟨k,x,h,rfl⟩ := hr
  refine ⟨k,fun i => (Real.sqrt t : ℂ) • x i, fun i => (h i).smul _, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext a b
  simp only [Matrix.smul_apply,Complex.real_smul, vecMulVec_apply,Pi.smul_apply,
    smul_eq_mul, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  have e : (t : ℂ) = (Real.sqrt t : ℂ) * Real.sqrt t := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  conv_lhs => rw [e]
  ring

end SN2
