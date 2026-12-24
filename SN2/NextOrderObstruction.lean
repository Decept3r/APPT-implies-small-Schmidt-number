import SN2.SharpPerturbation
import SN2.PurityBound
import SN2.SchurPropagation

/-! Independent, unconditional obstruction at the order immediately above
the triangular cone bound. An admissible k-block-positive witness whose
spectrum fails that stronger cone exists on *each* cut m,n>k. -/
open Matrix Finset SN2.Polar
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2.Weighted
variable {k m n : ℕ}

theorem next_order_fails (hk : 1≤k) (hm : k<m) (hn : k<n) :
    ¬ WitnessCone k ((k+2).choose 2) m n := by
  intro g
  let t := (k+2).choose 2
  let d := m*n
  have ht : 1≤t := by
    have h := (orders_valid hk hm hn).1
    dsimp [t]
    omega
  have hd : t ≤ d := by
    apply le_trans _ (Nat.mul_le_mul (show k+1≤m by omega) (show k+1≤n by omega))
    dsimp [t]
    rw [Nat.choose_two_right,show k+2-1=k+1 by omega]
    apply Nat.div_le_of_le_mul
    nlinarith
  have h0 : 0<((d-t+1 : ℕ):ℝ) := by positivity
  have hc : 1/((d-(t-1)+1 : ℕ):ℝ) < 1/((d-t+1 : ℕ):ℝ) := by
    apply one_div_lt_one_div_of_lt h0
    exact_mod_cast (by omega : d-t+1<d-(t-1)+1)
  obtain ⟨R,hr,htr,hP,hN⟩ := theorem12_sharp hk hm hn hc
  have hp : GammaDual t hr.isHermitian.eigenvalues₀ := by
    apply gammaDual_purity t ht (by simpa [d,Fintype.card_prod] using hd) (native_eigenvalues₀_nonneg hr)
    rw [←native_purity hr.isHermitian,←trace_eigen hr.isHermitian]
    simp only [Fintype.card_fin,Fintype.card_prod]
    rw [htr,Complex.one_re,one_pow]
    have e : (((d-t+1):ℕ):ℝ)=(m*n:ℕ)-(t:ℝ)+1 := by simp [Nat.cast_sub hd,d]
    rw [←e,mul_comm]
    exact (le_div_iff₀ h0).mp hP.le
  have hs := absolute_from_cone hk g hr hp 1 (one_mem _)
  exact hN (by simpa using hs)

/-- The negated cone assertion expressed by an actual normalized Hermitian
witness, rather than by a failed proof obligation. -/
theorem next_order_witness (hk : 1≤k) (hm : k<m) (hn : k<n) :
    ∃ (W : Op m n) (hw : W.IsHermitian), BlockPos k W ∧ W.trace=1 ∧
      ∃ j≤(k+2).choose 2, elem hw.eigenvalues₀ univ j < 0 := by
  classical
  by_contra! h
  apply next_order_fails hk hm hn
  intro W hw hb ht j hj
  exact h W hw hb ht j hj

/-- The verified lower order and failed upper cone hold on the very same
witness. At k=2 this isolates the sixth elementary symmetric value. -/
theorem bounded_failure (hk : 2≤k) (hm : k<m) (hn : k<n) :
    ∃ (W : Op m n) (hw : W.IsHermitian), BlockPos k W ∧ W.trace=1 ∧
      ∃ j, k+3<j ∧ j≤(k+2).choose 2 ∧ elem hw.eigenvalues₀ univ j<0 := by
  obtain ⟨W,hw,hb,ht,j,hj,he⟩ := next_order_witness (by omega : 1≤k) hm hn
  exact ⟨W,hw,hb,ht,j,lt_of_not_ge (fun h => (gamma_linear hk hw hb j h).not_gt he),hj,he⟩

theorem sixth_negative (hm : 2<m) (hn : 2<n) :
    ∃ (W : Op m n) (hw : W.IsHermitian), BlockPos 2 W ∧ W.trace=1 ∧
      InGamma hw.eigenvalues₀ univ 5 ∧ elem hw.eigenvalues₀ univ 6<0 := by
  obtain ⟨W,hw,hb,ht,j,hj,hj',he⟩ := bounded_failure (k:=2) le_rfl hm hn
  have hh : j=6 := by change j≤6 at hj'; omega
  exact ⟨W,hw,hb,ht,gamma_linear le_rfl hw hb,hh ▸ he⟩

end SN2.Weighted
