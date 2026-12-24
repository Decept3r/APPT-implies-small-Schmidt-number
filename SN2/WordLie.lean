import SN2.FerrersCasimir
import SN2.Polar
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Lie differentiation of genuine unitary word actions. -/
noncomputable section
namespace SN2.WordLie
set_option maxHeartbeats 1800000
open Matrix Finset Filter NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Topology
variable {K J D : Type} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D]
abbrev Sq (K : Type) := Matrix K K ℂ

def kernel (A : Sq K) (f : (J→K)→ℂ) (p : J→K) : ℂ :=
  ∑ q, (∏ t, A (p t) (q t)) * f q

def delta (H : Sq K) (f : (J→K)→ℂ) (p : J→K) : ℂ :=
  ∑ t, ∑ j, H (p t) j * f (Function.update p t j)

theorem word_deriv (γ : ℝ→Sq K) (H : Sq K) (f : (J→K)→ℂ)
    (h0 : γ 0=1) (hd : ∀ a b, HasDerivAt (fun x => γ x a b) (H a b) 0) :
    HasDerivAt (fun t => kernel (γ t) f) (delta H f) 0 := by
  apply hasDerivAt_pi.mpr; intro p
  let C (q : J→K) (t : J) :=
    (∏ j ∈ univ.erase t, (1:Sq K) (p j) (q j)) * H (p t) (q t)
  have hq (q : J→K) :
      HasDerivAt (fun t => (∏ k, γ t (p k) (q k))*f q) ((∑ t,C q t)*f q) 0 := by
    simpa only [C,h0,smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u:=univ) (fun i _ => hd (p i) (q i))).mul_const (f q)
  have he : (∑ q : J→K, (∑ t,C q t)*f q)=delta H f p := by
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro t _
    have mid (q : J→K) : C q t*f q=
        ∑ j : K, if q=Function.update p t j then H (p t) j*f q else 0 := by
      rw [sum_eq_single (q t)]
      · have eq : (∀ j∈ univ.erase t, p j=q j) ↔ q=Function.update p t (q t) := by
          constructor
          · intro h; funext j; by_cases hj : j=t
            · subst j; simp
            · simpa [hj] using (h j (mem_erase.mpr ⟨hj,mem_univ _⟩)).symm
          · intro e j hj
            have jn := (mem_erase.mp hj).1
            simpa only [Function.update_of_ne jn] using (congrFun e j).symm
        simp only [C,Matrix.one_apply,Finset.prod_boole,eq,ite_mul,zero_mul,one_mul]
      · intro b _ hn
        have ne : q≠Function.update p t b := by
          intro e
          have h' := congrFun e t
          exact hn (by simpa using h'.symm)
        simp [ne]
      · simp
    simp_rw [mid]
    rw [sum_comm]
    simp
  simpa only [kernel,he] using HasDerivAt.fun_sum (u:=univ) (fun q _ => hq q)

theorem deriv_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (V : Submodule ℂ E) (f : ℝ→E) (x : E)
    (hf : ∀t,f t∈V) (hd : HasDerivAt f x 0) : x∈V := by
  apply V.closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope
  apply Eventually.of_forall; intro t
  rw [slope_def_module]
  exact (V.restrictScalars ℝ).smul_mem _ (V.sub_mem (hf t) (hf 0))

theorem delta_map (L : Sq D →ₗ[ℂ] Sq K) (hL : L 1=1)
    (V : Submodule ℂ ((J→K)→ℂ)) (f : (J→K)→ℂ)
    (hin : ∀u : unitaryGroup D ℂ, kernel (L (u:Sq D)) f∈V) :
    ∀ H : Sq D, delta (L H) f∈V := by
  let d : Sq D →ₗ[ℂ] ((J→K)→ℂ) :=
    { toFun := fun H => delta (L H) f
      map_add' := fun x y => by ext p; simp [delta,add_mul,Finset.sum_add_distrib]
      map_smul' := fun a x => by ext p; simp [delta,mul_assoc,Finset.mul_sum] }
  have skew (H : Sq D) (hH : H ∈ skewAdjoint (Sq D)) : d H∈V := by
    let γ (t : ℝ) := L (exp (t • H))
    have he : HasDerivAt (fun t : ℝ => exp (t • H)) H 0 := by
      simpa using hasDerivAt_exp_smul_const H (0:ℝ)
    have hγ : ∀a b, HasDerivAt (fun t => γ t a b) ((L H) a b) 0 := by
      intro a b
      let E := ((Matrix.entryLinearMap ℂ ℂ a b).comp L).restrictScalars ℝ
      exact E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 he
    apply deriv_mem V (fun t => kernel (γ t) f) _ _ (word_deriv γ (L H) f (by simp [γ,hL]) hγ)
    intro t
    let +nondep : NormedAlgebra ℚ (Sq D) := .restrictScalars ℚ ℂ (Sq D)
    exact hin ⟨_,exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t hH)⟩
  intro H
  let X := H-star H
  let Y := Complex.I • (H+star H)
  have hX : X∈skewAdjoint (Sq D) := by simp [X,skewAdjoint.mem_iff,neg_sub]
  have hY : Y∈skewAdjoint (Sq D) := by
    simp [Y,skewAdjoint.mem_iff,star_smul,Complex.star_def,add_comm]
  have eq : H = (1/2:ℂ) • X + (-Complex.I/2) • Y := by
    ext a b
    simp only [X,Y,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    linear_combination (norm := ring_nf) (-(H a b + star H a b)/2)*Complex.I_mul_I
    rw [Complex.I_sq]; ring
  change d H ∈ V
  rw [eq,map_add,map_smul,map_smul]
  exact V.add_mem (V.smul_mem _ (skew _ hX)) (V.smul_mem _ (skew _ hY))

open SN2.Ferrers
variable {m n : ℕ}
theorem row_mem (V : Submodule ℂ ((J→Space m n)→ℂ)) (f : (J→Space m n)→ℂ)
    (h : ∀u : unitaryGroup (Fin m) ℂ, kernel ((u:Sq (Fin m)) ⊗ₖ (1:Sq (Fin n))) f∈V)
    (a b : Fin m) : raiseRow f a b∈V := by
  let L : Sq (Fin m)→ₗ[ℂ] Sq (Space m n) := (Matrix.kroneckerBilinear.flip) (1:Sq (Fin n))
  have hd := delta_map L (by exact one_kronecker_one) V f h (Matrix.single a b 1)
  convert hd using 1
  funext p
  unfold raiseRow delta
  apply sum_congr rfl; intro t _
  change _=∑ j : Space m n, ((Matrix.single a b (1:ℂ)) (p t).1 j.1*(1:Sq (Fin n)) (p t).2 j.2)*_
  rw [Fintype.sum_prod_type]
  simp only [Matrix.single_apply,Matrix.one_apply,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero]
  by_cases he : (p t).1=a <;> simp [he,eq_comm,setRow]
  simp [Ne.symm he]

theorem col_mem (V : Submodule ℂ ((J→Space m n)→ℂ)) (f : (J→Space m n)→ℂ)
    (h : ∀u : unitaryGroup (Fin n) ℂ, kernel ((1:Sq (Fin m)) ⊗ₖ (u:Sq (Fin n))) f∈V)
    (a b : Fin n) : (fun p => raiseRow (fun v=>f (swapShore v)) a b (swapShore p))∈V := by
  let L : Sq (Fin n)→ₗ[ℂ] Sq (Space m n) := Matrix.kroneckerBilinear (1:Sq (Fin m))
  have hd := delta_map L (by exact one_kronecker_one) V f h (Matrix.single a b 1)
  convert hd using 1
  funext p
  unfold raiseRow delta
  apply sum_congr rfl; intro t _
  change _=∑ j : Space m n, ((1:Sq (Fin m)) (p t).1 j.1*(Matrix.single a b (1:ℂ)) (p t).2 j.2)*_
  rw [Fintype.sum_prod_type]
  simp only [Matrix.single_apply,Matrix.one_apply,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero]
  have ee : swapShore (setRow (swapShore p) t b)=Function.update p t ((p t).1,b) := by
    funext k; by_cases hk : k=t <;> simp [setRow,swapShore,hk]
  by_cases he : (p t).2=a <;> simp [ee,he,eq_comm,swapShore]
  simp [Ne.symm he]

end SN2.WordLie
