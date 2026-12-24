import SN2.Trace
import SN2.Opposite

/-! Use the sign of W as the unitary test, and remove a single eigenvector. -/
open Matrix SN2.Polar
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace SN2
set_option maxHeartbeats 1200000
variable {K : Type} [Fintype K] [DecidableEq K] {W : Mat K}

abbrev Index (K : Type) [Fintype K] := Fin (Fintype.card K)
abbrev Tail {D : ℕ} (k : Fin D) := {i : Fin D // i ≠ k}

theorem split_top {D : ℕ} (k : Fin D) (f : Fin D → ℝ) :
    ∑ i, f i = f k + ∑ i : Tail k, f i := by
  rw [← Finset.sum_subtype (Finset.univ.erase k) (p := fun i => i ≠ k) (fun i => by simp) f]
  exact (Finset.add_sum_erase _ f (Finset.mem_univ k)).symm

def atom (h : W.IsHermitian) (i : Index K) := proj (eigVec h i)

theorem atom_mul (h : W.IsHermitian) (i j : Index K) :
    atom h i * atom h j = if i = j then atom h j else 0 := by
  unfold atom proj
  rw [mul_vecMulVec,vecMulVec_mulVec,eigVec_dot]
  by_cases he : i = j <;> simp [he]

theorem atom_trace (h : W.IsHermitian) (i : Index K) : tr (atom h i) = 1 := by
  simp [tr,atom,proj,trace_vecMulVec,dotProduct_comm (eigVec h i),eigVec_dot]

def synthesis (h : W.IsHermitian) (a : Index K → ℝ) := ∑ i, a i • atom h i

theorem synthesis_trace (h : W.IsHermitian) (a : Index K → ℝ) :
    tr (synthesis h a) = ∑ i, a i := by
  unfold synthesis tr
  rw [trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change tr (a i • atom h i) = a i
  rw [trs,atom_trace,mul_one]

theorem synthesis_atom (h : W.IsHermitian) (a : Index K → ℝ) (i : Index K) :
    synthesis h a * atom h i = a i • atom h i := by
  simp [synthesis, Matrix.sum_mul,atom_mul,smul_ite]

theorem synthesis_mul (h : W.IsHermitian) (a b : Index K → ℝ) :
    synthesis h a * synthesis h b = synthesis h (fun i => a i*b i) := by
  unfold synthesis at *
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul]
  change b i • (synthesis h a * atom h i) = _
  rw [synthesis_atom, smul_smul,mul_comm]

theorem synthesis_herm (h : W.IsHermitian) (a : Index K → ℝ) :
    (synthesis h a)ᴴ = synthesis h a := by
  unfold synthesis
  rw [conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact ((posSemidef_vecMulVec_self_star (eigVec h i)).isHermitian.smul
    (IsSelfAdjoint.all (a i))).eq

def signList (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem sign_unitary (h : W.IsHermitian) :
    synthesis h (fun i => signList (h.eigenvalues₀ i)) ∈ unitaryGroup K ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, synthesis_herm,synthesis_mul]
  have e (x : ℝ) : signList x * signList x = 1 := by unfold signList; split <;> norm_num
  simp only [synthesis,e,one_smul,atom,resolution]

theorem sign_abs (h : W.IsHermitian) :
    W*synthesis h (fun i => signList (h.eigenvalues₀ i)) =
      synthesis h (fun i => |h.eigenvalues₀ i|) := by
  have e (x : ℝ) : x*signList x = |x| := by
    unfold signList
    split
    next h => rw [abs_of_nonneg h,mul_one]
    next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]
  have eq : W = synthesis h h.eigenvalues₀ := spectral_sum h
  exact (congrArg (fun X => X*synthesis h (fun i => signList (h.eigenvalues₀ i))) eq).trans
    (by rw [synthesis_mul]; simp only [e])

theorem top_quad (h : W.IsHermitian) (k : Index K) :
    quad W (eigVec h k) = h.eigenvalues₀ k := by
  rw [← pair_proj]
  change tr (W*atom h k) = _
  have eq := congrArg (fun X => tr (X*atom h k)) (show W = synthesis h h.eigenvalues₀ from spectral_sum h)
  exact eq.trans (by rw [synthesis_atom, trs,atom_trace,mul_one])

theorem trace_tail {m n : ℕ} {B : Op m n} (hw : B.IsHermitian) (hb : BlockPositiveTwo B)
    (ht : B.trace = 1) (k : Index (Space m n)) (hk : 0 ≤ hw.eigenvalues₀ k) :
    2*(hw.eigenvalues₀ k + ∑ i : Tail k, max (hw.eigenvalues₀ i) 0) - 1 - hw.eigenvalues₀ k ≤
      Real.sqrt (m*(1-hw.eigenvalues₀ k)) := by
  have h := trace_test hw hb ht (sign_unitary hw) (v := eigVec hw k) (by simp [eigVec_dot])
  rw [sign_abs, top_quad, Matrix.mul_sub, Matrix.mul_one, trd,synthesis_trace] at h
  change ( _ - tr (synthesis hw _ * atom hw k))^2 ≤ _ at h
  rw [synthesis_atom,trs,atom_trace,mul_one,abs_of_nonneg hk] at h
  have he : ∑ i, |hw.eigenvalues₀ i| =
      2*(hw.eigenvalues₀ k + ∑ i : Tail k, max (hw.eigenvalues₀ i) 0) - 1 := by
    have ht' : ∑ i, hw.eigenvalues₀ i = 1 := by rw [← trace_eigen hw,ht,Complex.one_re]
    have e (x : ℝ) : |x| = 2*max x 0-x := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h,max_eq_left h]; ring
      · rw [abs_of_nonpos h,max_eq_right h]; ring
    simp only [e,Finset.sum_sub_distrib,← Finset.mul_sum,ht']
    rw [split_top k (fun i => max (hw.eigenvalues₀ i) 0),max_eq_left hk]
  rw [he] at h
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h)

end SN2
