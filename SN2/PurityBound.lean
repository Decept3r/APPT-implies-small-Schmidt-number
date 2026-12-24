import SN2.GammaBallComplete
import SN2.GeneralSpectralCone
import SN2.OrderFive

/-! The sufficiency part of Theorem 12. The general statement has exactly the
Theorem 6 witness-cone premise. Orders k=1 and k=2 have unconditional versions
using the proved low orders and order-five witness theorem. The native trace
form includes unnormalized positive semidefinite operators, even trace zero. -/
open Matrix Finset SN2.Polar
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace SN2
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem gammaDual_purity (r : ℕ) (hr : 1≤r) (hd : r≤Fintype.card ι)
    {p : ι→ℝ} (hp : ∀ i,0≤p i)
    (hf : ((Fintype.card ι:ℝ)-(r:ℝ)+1)*(∑ i,p i*p i)≤(∑ i,p i)^2) :
    GammaDual r p := by
  intro x hx
  let T := ∑ i,p i
  have hT : 0≤T := sum_nonneg (fun i _ => hp i)
  by_cases ht0 : T=0
  · have hz (i : ι) : p i=0 :=
      le_antisymm ((single_le_sum (s:=univ) (fun j _ => hp j) (mem_univ i)).trans
        ht0.le) (hp i)
    simp [hz]
  · have ht : 0<T := lt_of_le_of_ne hT (Ne.symm ht0)
    let q (i : ι) := p i/T
    have hq : ∀ i,0≤q i := fun i => div_nonneg (hp i) ht.le
    have hqt : ∑ i,q i=1 := by
      simp only [q,←sum_div]
      exact div_self ht0
    have hqF : ((Fintype.card ι:ℝ)-(r:ℝ)+1)*(∑ i,q i*q i)≤1 := by
      have eq (i : ι) : q i*q i=(p i*p i)/T^2 := by dsimp [q]; ring
      rw [show (∑ i,q i*q i)=(∑ i,p i*p i)/T^2 from by simp_rw [eq]; rw [sum_div],
        ←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos ht),one_mul]
      exact hf
    have H := gamma_ball r hr hd hx hq hqt hqF
    rw [show (∑ i,x i*q i)=(∑ i,x i*p i)/T from by
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      dsimp [q]
      rw [mul_div_assoc]] at H
    simpa only [zero_mul] using (le_div_iff₀ ht).mp H

namespace Weighted

variable {k m n : ℕ}

theorem orders_valid (hk : 1≤k) (hm : k<m) (hn : k<n) :
    1≤(k+2).choose 2-1 ∧ (k+2).choose 2-1 ≤ m*n := by
  have lo : 3≤(k+2).choose 2 := by
    have h := Nat.choose_le_choose 2 (show 3≤k+2 by omega)
    simpa using h
  have up : (k+2).choose 2 ≤ (k+1)*(k+1) := by
    rw [Nat.choose_two_right,show k+2-1=k+1 by omega]
    apply Nat.div_le_of_le_mul
    nlinarith
  exact ⟨by omega,(Nat.sub_le _ _).trans (up.trans (Nat.mul_le_mul (by omega) (by omega)))⟩

theorem native_eigenvalues₀_nonneg {R : Op m n} (hr : R.PosSemidef)
    (i : Index (Space m n)) : 0≤hr.isHermitian.eigenvalues₀ i := by
  simpa only [Matrix.IsHermitian.eigenvalues,Equiv.symm_apply_apply] using
    hr.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) i)

theorem native_purity {R : Op m n} (hR : R.IsHermitian) :
    (R*R).trace.re=∑ i,hR.eigenvalues₀ i*hR.eigenvalues₀ i := by
  have e : R=synthesis hR hR.eigenvalues₀ := spectral_sum hR
  exact (congrArg (fun A=>tr (A*A)) e).trans (by rw [synthesis_mul,synthesis_trace])

/-- The manuscript's homogeneous Theorem 12 sufficiency, with exactly
its general witness-cone assertion as the only external hypothesis. -/
theorem theorem12_homogeneous (hk : 1≤k) (hm : k<m) (hn : k<n)
    (g : WitnessCone k ((k+2).choose 2-1) m n)
    {R : Op m n} (hr : R.PosSemidef)
    (hP : (((m*n:ℕ):ℝ)-((k+2).choose 2:ℕ)+2)*(R*R).trace.re≤(R.trace.re)^2) :
    ∀ U ∈ unitaryGroup (Space m n) ℂ, SchmidtLe k (U*R*Uᴴ) := by
  apply cor11 hk g hr
  obtain ⟨ha,hb⟩ := orders_valid hk hm hn
  apply gammaDual_purity ((k+2).choose 2-1) ha (by simpa [Fintype.card_prod] using hb)
    (native_eigenvalues₀_nonneg hr)
  rw [←native_purity hr.isHermitian,←trace_eigen hr.isHermitian]
  simp only [Fintype.card_fin,Fintype.card_prod]
  have hc : 1≤(k+2).choose 2 := by omega
  push_cast [Nat.cast_sub hc]
  push_cast at hP
  convert hP using 1 <;> ring

/-- The sufficiency part of Theorem 12 in the paper's normalized convention. -/
theorem theorem12 (hk : 1≤k) (hm : k<m) (hn : k<n)
    (g : WitnessCone k ((k+2).choose 2-1) m n)
    {R : Op m n} (hr : R.PosSemidef) (ht : R.trace=1)
    (hP : (R*R).trace.re ≤ 1/(((m*n:ℕ):ℝ)-((k+2).choose 2:ℕ)+2)) :
    ∀ U ∈ unitaryGroup (Space m n) ℂ, SchmidtLe k (U*R*Uᴴ) := by
  have H := (orders_valid hk hm hn).2
  have hc : 1≤(k+2).choose 2 := by have := (orders_valid hk hm hn).1; omega
  have ht' : (((k+2).choose 2:ℕ):ℝ) - 1 ≤ (m*n:ℕ) := by
    have e : (((k+2).choose 2-1:ℕ):ℝ) ≤ ((m*n:ℕ):ℝ) := by exact_mod_cast H
    rwa [Nat.cast_sub hc,Nat.cast_one] at e
  have hden : 0 < ((m*n:ℕ):ℝ)-((k+2).choose 2:ℕ)+2 := by linarith
  apply theorem12_homogeneous hk hm hn g hr
  rw [ht,Complex.one_re,one_pow,mul_comm]
  exact (le_div_iff₀ hden).mp hP

theorem witnessCone_one : WitnessCone 1 ((1+2).choose 2-1) m n := by
  intro W hw hb _
  change InGamma hw.eigenvalues₀ univ 2
  apply gamma_two hw
  intro x y
  let v : Space m n → ℂ := fun z=>x z.1*y z.2
  have hv : RankLe 1 v := ⟨fun _=>x,fun _=>y,by simp [v]⟩
  have e : proj x ⊗ₖ proj y=proj v := by
    ext i j
    simp only [Matrix.kroneckerMap_apply,proj,vecMulVec_apply,Pi.star_apply,star_mul',v]
    ring
  rw [e,pair_proj]
  exact hb v hv

theorem witnessCone_two : WitnessCone 2 ((2+2).choose 2-1) m n := by
  intro W hw hb _
  have h2 : BlockPositiveTwo W := fun x hx => hb x ((rank_two_iff x).mpr hx)
  change InGamma hw.eigenvalues₀ univ 5
  intro j hj
  by_cases h : j≤2
  · exact gamma_two hw h2.product j h
  · exact gamma_three_to_five hw h2 (by omega) hj

/-- Unconditional purity ball k=1, including arbitrary PSD normalization. -/
theorem purity_one (hm : 1<m) (hn : 1<n)
    {R : Op m n} (hr : R.PosSemidef)
    (hP : (((m*n:ℕ):ℝ)-1)*(R*R).trace.re≤(R.trace.re)^2) :
    ∀ U ∈ unitaryGroup (Space m n) ℂ, SchmidtLe 1 (U*R*Uᴴ) := by
  apply theorem12_homogeneous (k:=1) (by norm_num) hm hn witnessCone_one hr
  rw [show (1+2:ℕ).choose 2=3 by decide]
  push_cast
  convert hP using 1 <;> push_cast <;> ring

/-- Unconditional purity ball k=2, including arbitrary PSD normalization. -/
theorem purity_two (hm : 2<m) (hn : 2<n)
    {R : Op m n} (hr : R.PosSemidef)
    (hP : (((m*n:ℕ):ℝ)-4)*(R*R).trace.re≤(R.trace.re)^2) :
    ∀ U ∈ unitaryGroup (Space m n) ℂ, SchmidtLeTwo (U*R*Uᴴ) := by
  have h := theorem12_homogeneous (k:=2) (by norm_num) hm hn witnessCone_two hr
    (by rw [show (2+2:ℕ).choose 2=6 by decide]; push_cast; convert hP using 1 <;> push_cast <;> ring)
  exact fun U hU => (schmidt_two_iff _).mp (h U hU)

end Weighted
end SN2
#print axioms SN2.Weighted.theorem12
#print axioms SN2.Weighted.purity_one
#print axioms SN2.Weighted.purity_two
