import SN2.WeightedTrace
import Mathlib.Algebra.QuadraticDiscriminant

/-! Equation (12) without trace normalization, including the zero-trace boundary.
We do not divide by the witness trace; the quadratic discriminant also gives the
homogeneous weight estimate. -/
open Matrix SN2.Polar
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace SN2.Weighted
variable {m n r l : ℕ}

/-- Genuine homogeneous quadratic discriminant of the weighted unitary tests. -/
theorem homogeneous_test_left [NeZero m] (hl0 : 0<l) (hl : l≤m) {W R U : Op m n}
    (hw : W.IsHermitian) (hb : BlockPos (r+l) W)
    (hr : R.IsHermitian) (hs : SchmidtLe r (R*R)) (hu : (1-U*Uᴴ).PosSemidef) :
    (l:ℝ)*(tr (W*U*R))^2 ≤ (m:ℝ)*(pair W (R*R))*tr W := by
  let x := tr (W*U*R)
  have hquad (t : ℝ) :
      0 ≤ ((l:ℝ)*tr W)*(t*t) + (-2*(l:ℝ)*x)*t + (m:ℝ)*pair W (R*R) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      group_bound hw hb hr hs hu (cycleRows hl i) t
    have e1 : (∑ i : Fin m, tr (W*(rows (cycleRows hl i)*U)*R)) = (l:ℝ)*x := by
      simp only [tr,← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,
        cycle_sum,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul]
      exact trs _ _
    have e2 : (∑ i : Fin m, tr (W*rows (cycleRows hl i))) = (l:ℝ)*tr W := by
      simp only [tr,← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,cycle_sum,Matrix.mul_smul,
        Matrix.mul_one]
      exact trs _ _
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum,e1,e2] at h
    linarith only [h]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have hlp : (0:ℝ)<l := by exact_mod_cast hl0
  apply (mul_le_mul_iff_right₀ (show (0:ℝ)<4*l by positivity)).mp
  change (4*(l:ℝ))*((l:ℝ)*x^2) ≤ _
  linarith only [hd]

theorem homogeneous_test_right [NeZero n] (hl0 : 0<l) (hl : l≤n) {W R U : Op m n}
    (hw : W.IsHermitian) (hb : BlockPos (r+l) W)
    (hr : R.IsHermitian) (hs : SchmidtLe r (R*R)) (hu : (1-U*Uᴴ).PosSemidef) :
    (l:ℝ)*(tr (W*U*R))^2 ≤ (n:ℝ)*(pair W (R*R))*tr W := by
  have hs' := schmidt_swap hs
  rw [swap_mul] at hs'
  have hu' : (swapOp (1-U*Uᴴ)).PosSemidef := hu.submatrix _
  rw [swap_one_sub] at hu'
  have h := homogeneous_test_left hl0 hl (hw.submatrix Prod.swap) (block_swap hb)
    (hr.submatrix Prod.swap) hs' hu'
  change (l:ℝ)* (tr (swapOp W*swapOp U*swapOp R))^2 ≤
    (n:ℝ)*pair (swapOp W) (swapOp R*swapOp R)*tr (swapOp W) at h
  simpa only [tr,pair,← swap_mul,swapTrace] using h

theorem homogeneous_traceNorm {k : ℕ} (hrk : r<k) (hkm : k≤m) (hkn : k≤n)
    {W R : Op m n} (hw : W.IsHermitian) (hb : BlockPos k W)
    (hr : R.IsHermitian) (hs : SchmidtLe r (R*R)) :
    (traceNorm (R*W))^2 ≤ ((min m n:ℕ):ℝ)/(k-r:ℕ)*pair W (R*R)*tr W := by
  let : NeZero m := ⟨by omega⟩
  let : NeZero n := ⟨by omega⟩
  have h0 : (0:ℝ)<(k-r:ℕ) := by exact_mod_cast (show 0<k-r by omega)
  obtain ⟨U,hu,e⟩ := polar_contraction (R*W)
  have t : tr (W*U*R)=traceNorm (R*W) := by rw [Matrix.mul_assoc,trm,Matrix.mul_assoc,e]
  have hb' : BlockPos (r+(k-r)) W := by simpa only [Nat.add_sub_of_le hrk.le] using hb
  have h : ((k-r:ℕ):ℝ)*(traceNorm (R*W))^2 ≤ ((min m n:ℕ):ℝ)*pair W (R*R)*tr W := by
    cases le_total m n with
    | inl hm =>
      rw [min_eq_left hm,←t]
      exact homogeneous_test_left (by omega) (by omega) hw hb' hr hs hu
    | inr hn =>
      rw [min_eq_right hn,←t]
      exact homogeneous_test_right (by omega) (by omega) hw hb' hr hs hu
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ h0]
  linarith only [h]

theorem eq12_sq {k : ℕ} (hk : 1<k) (hm : k≤m) (hn : k≤n)
    {W : Op m n} (hw : W.IsHermitian) (hb : BlockPos k W) :
    (traceNorm W)^2 ≤ ((min m n:ℕ):ℝ)/(k-1:ℕ)*(tr W)^2 := by
  have hs : SchmidtLe 1 ((1 : Op m n)*1) := by simpa using (identity_schmidt (m:=m) (n:=n))
  have h := homogeneous_traceNorm (r:=1) hk hm hn hw hb isHermitian_one hs
  simpa [pair,tr,pow_two,mul_assoc] using h

theorem rank_mono {k : ℕ} (h : r≤k) {x : Space m n → ℂ} (hx : RankLe r x) : RankLe k x := by
  have := rank_add hx (rank_zero (m:=m) (n:=n) (k-r))
  simpa only [add_zero,Nat.add_sub_of_le h] using this

theorem positive_schmidt_pair {k : ℕ} (h : r≤k) {W S : Op m n}
    (hb : BlockPos k W) (hs : SchmidtLe r S) : 0 ≤ pair W S := by
  obtain ⟨L,x,hx,rfl⟩ := hs
  rw [pairing_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [pair_proj]
  exact hb _ (rank_mono h (hx i))

/-- The literal, unsquared homogeneous equation (12) of the article. -/
theorem eq12 {k : ℕ} (hk : 1<k) (hm : k≤m) (hn : k≤n)
    {W : Op m n} (hw : W.IsHermitian) (hb : BlockPos k W) :
    traceNorm W ≤ Real.sqrt (((min m n:ℕ):ℝ)/(k-1:ℕ))*tr W := by
  have ht : 0 ≤ tr W := by
    simpa [pair,tr] using positive_schmidt_pair hk.le hb identity_schmidt
  have h := Real.sqrt_le_sqrt (eq12_sq hk hm hn hw hb)
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (by positivity),Real.sqrt_sq ht] at h
  exact (le_abs_self _).trans h

end SN2.Weighted
