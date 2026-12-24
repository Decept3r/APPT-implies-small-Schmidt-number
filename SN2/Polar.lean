import Mathlib.Analysis.Matrix.Order
/- Adapted from A1-UA-Scalar.zip, PolarFrobenius.lean, absolute-ppt-research. -/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! # An elementary Frobenius polar estimate from four Hermitian tests -/
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder
noncomputable section
namespace SN2.Polar
set_option maxHeartbeats 3000000
variable {I J : Type*} [Fintype I] [Fintype J]

abbrev Mat (I : Type*) := Matrix I I ℂ
def tr (M : Mat I) := M.trace.re
def frob (B : Matrix I J ℂ) := tr (B*Bᴴ)

theorem tra (M N : Mat I) : tr (M+N)=tr M+tr N := by simp [tr]
theorem trn (M : Mat I) : tr (-M) = -tr M := by simp [tr]
theorem trd (M N : Mat I) : tr (M-N)=tr M-tr N := by simp [tr]
theorem trs (t : ℝ) (M : Mat I) : tr (t • M)=t*tr M := by
  rw [tr,tr,Matrix.trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
theorem trm (M : Matrix I J ℂ) (N : Matrix J I ℂ) : tr (M*N)=tr (N*M) := by
  rw [tr,tr,Matrix.trace_mul_comm]
theorem trh (M : Mat I) : tr Mᴴ=tr M := by simp [tr]
theorem tr_nonneg {A : Mat I} (h : A.PosSemidef) : 0 ≤ tr A :=
  (Complex.nonneg_iff.mp h.trace_nonneg).1

theorem frob_eq (B : Matrix I J ℂ) :
    frob B=∑ i, ∑ j, ‖B i j‖^2 := by
  simp only [frob,tr,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,Complex.re_sum,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem frob_nonneg (B : Matrix I J ℂ) : 0 ≤ frob B :=
  tr_nonneg (Matrix.posSemidef_self_mul_conjTranspose B)

theorem trace_product {A B : Mat I} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ tr (A*B) := by
  classical
  obtain ⟨Y,hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [hy,Matrix.star_eq_conjTranspose,Matrix.mul_assoc,trm Yᴴ]
  exact tr_nonneg (hb.mul_mul_conjTranspose_same Y)

theorem purity {A : Mat I} (ha : A.PosSemidef) : tr (A*A) ≤ (tr A)^2 := by
  classical
  let U : Mat I := ha.isHermitian.eigenvectorUnitary
  let m := ha.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i => (m i:ℂ))
  have hu : U ∈ Matrix.unitaryGroup I ℂ := ha.isHermitian.eigenvectorUnitary.property
  have huh : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hu
  have hs : A=U*D*Uᴴ := ha.isHermitian.spectral_theorem
  have h1 : tr A=∑ i, m i := by
    rw [hs,trm,← Matrix.mul_assoc,huh,Matrix.one_mul,tr,Matrix.trace_diagonal,Complex.re_sum]
    simp only [Complex.ofReal_re]
  have h2 : tr (A*A)=∑ i, m i*m i := by
    rw [hs,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U*D) Uᴴ U,huh,
      Matrix.mul_one,trm,← Matrix.mul_assoc,← Matrix.mul_assoc,huh,Matrix.one_mul,
      tr,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum]
    simp only [← Complex.ofReal_mul,Complex.ofReal_re]
  rw [h2,h1,sq,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha.eigenvalues_nonneg i)
  exact Finset.single_le_sum (fun k _ => ha.eigenvalues_nonneg k) (Finset.mem_univ i)

theorem trace_real {B : Mat I} (h : B.IsHermitian) (v : I → ℂ) :
    (star v ⬝ᵥ B *ᵥ v).im=0 := h.im_star_dotProduct_mulVec_self v

theorem qstar (B : Mat I) (v : I → ℂ) :
    star v ⬝ᵥ Bᴴ *ᵥ v = star (star v ⬝ᵥ B *ᵥ v) := by
  rw [star_dotProduct, Matrix.star_mulVec,conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec]

def H (B : Mat I) (z : ℂ) := z • B + star z • Bᴴ

omit [Fintype I] in
theorem H_herm (B : Mat I) (z : ℂ) : (H B z).IsHermitian := by
  rw [H,IsHermitian,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
    star_star,conjTranspose_conjTranspose,add_comm]

theorem H_expect (B : Mat I) (z : ℂ) (v : I → ℂ) :
    (star v ⬝ᵥ H B z *ᵥ v).re = 2*(z*(star v ⬝ᵥ B *ᵥ v)).re := by
  rw [H,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,qstar,mul_comm (star z),
    ← star_mul,Complex.add_re,Complex.star_def,Complex.conj_re]
  ring

theorem H_trace (B : Mat I) (z : ℂ) : tr (H B z)=2*(z*B.trace).re := by
  rw [H,tr,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_conjTranspose,
    smul_eq_mul,smul_eq_mul,mul_comm (star z),← star_mul,Complex.add_re,Complex.star_def,
    Complex.conj_re]
  ring

end SN2.Polar
end

open Matrix
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder
noncomputable section
namespace SN2.Polar
set_option maxHeartbeats 3000000

theorem real_part_bound {x y : ℝ} {u : ℂ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : Complex.normSq u ≤ x*y) (z : ℂ) :
    0 ≤ x + Complex.normSq z*y + 2*(z*u).re := by
  have h0 := Complex.normSq_nonneg z
  have hr := Complex.re_sq_le_normSq (z*u)
  rw [map_mul] at hr
  have hu' := hr.trans (mul_le_mul_of_nonneg_left hu h0)
  have h1 : 0 ≤ x+Complex.normSq z*y := add_nonneg hx (mul_nonneg h0 hy)
  have h2 : (2*(z*u).re)^2 ≤ (x+Complex.normSq z*y)^2 := by
    linarith only [hu',sq_nonneg (x-Complex.normSq z*y)]
  nlinarith only [h1,h2]

theorem phase (t : ℂ) (s : ℝ) (hs : 0 ≤ s) :
    ∃ z : ℂ, Complex.normSq z = s ∧ (z*t).im=0 := by
  by_cases ht : t=0
  · refine ⟨(Real.sqrt s:ℂ),?_,by simp [ht]⟩
    rw [Complex.normSq_ofReal,← sq,Real.sq_sqrt hs]
  let d := s / Complex.normSq t
  have hd := div_nonneg hs (Complex.normSq_nonneg t)
  refine ⟨(Real.sqrt d:ℂ)*conj t,?_,?_⟩
  · rw [map_mul,Complex.normSq_conj,Complex.normSq_ofReal,← sq,Real.sq_sqrt hd]
    exact div_mul_cancel₀ _ (by simpa using ht : Complex.normSq t ≠ 0)
  · rw [mul_assoc,mul_comm (conj t),Complex.mul_conj]
    simp

variable {I : Type*} [Fintype I] {A B C : Mat I}

def Numeric (A B C : Mat I) : Prop :=
  ∀ v : I → ℂ, Complex.normSq (star v ⬝ᵥ B *ᵥ v) ≤
      (star v ⬝ᵥ A *ᵥ v).re * (star v ⬝ᵥ C *ᵥ v).re

theorem input_psd (ha : A.PosSemidef) (hc : C.PosSemidef) (hn : Numeric A B C) (z : ℂ) :
    (A+Complex.normSq z • C + H B z).PosSemidef := by
  have hh := (ha.1.add (hc.1.smul (star_trivial (Complex.normSq z)))).add (H_herm B z)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh
  intro v
  refine Complex.nonneg_iff.mpr ⟨?_,(hh.im_star_dotProduct_mulVec_self v).symm⟩
  rw [Matrix.add_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    dotProduct_add,dotProduct_add,dotProduct_smul,Complex.add_re,Complex.add_re,
    H_expect,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  exact real_part_bound (Complex.nonneg_iff.mp (ha.dotProduct_mulVec_nonneg v)).1
    (Complex.nonneg_iff.mp (hc.dotProduct_mulVec_nonneg v)).1 (hn v) z

theorem split_square (B : Mat I) (z : ℂ) :
    tr (H B z*H B z)+tr (H B (Complex.I*z)*H B (Complex.I*z)) =
      4*Complex.normSq z*frob B := by
  let X := z • B
  have h : H B z=X+Xᴴ := by rw [H,show X=z • B from rfl,conjTranspose_smul]
  have h' : H B (Complex.I*z)=Complex.I • (X-Xᴴ) := by
    unfold H X
    rw [conjTranspose_smul,star_mul,(show star Complex.I = -Complex.I from by simp),smul_sub,
      smul_smul,smul_smul,mul_comm (star z),neg_mul,neg_smul,sub_eq_add_neg]
  have ht : tr (X*Xᴴ)=Complex.normSq z*frob B := by
    unfold X
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.star_def,
      Complex.mul_conj,frob]
    simp [tr,Matrix.trace_smul]
  rw [h,h',Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,
    neg_smul,one_smul,trn,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,tra,tra,tra,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trd,trd,trd,trm Xᴴ X,ht]
  ring

theorem four_tests (D H K : Mat I) (hp : (D+H).PosSemidef) (hm : (D-H).PosSemidef)
    (kp : (D+K).PosSemidef) (km : (D-K).PosSemidef) (hk : tr K=0) :
    tr (H*H)+tr (K*K) ≤ (tr D)^2 := by
  have h0 := trace_product hp hm
  rw [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_sub,tra,trd,trd,trm H D] at h0
  have h1 := purity kp
  have h2 := purity km
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,tra,tra,tra,tra,hk] at h1
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trd,trd,trd,trd,hk] at h2
  linarith only [h0,h1,h2]

theorem radial_tests (h : ∀ z : ℂ, (A+Complex.normSq z • C + H B z).PosSemidef)
    (s : ℝ) (hs : 0 ≤ s) :
    4*s*frob B ≤ (tr A+s*tr C)^2 := by
  obtain ⟨z,hz,hi⟩ := phase B.trace s hs
  have he (w : ℂ) (hw : Complex.normSq w=s) :
      (A+s • C+H B w).PosSemidef ∧ (A+s • C-H B w).PosSemidef := by
    have hp := h w
    have hm := h (-w)
    rw [hw] at hp
    rw [Complex.normSq_neg,hw,H,star_neg,neg_smul,neg_smul,← neg_add,← sub_eq_add_neg] at hm
    exact ⟨hp,hm⟩
  obtain ⟨hp,hm⟩ := he z hz
  obtain ⟨kp,km⟩ := he (Complex.I*z) (by rw [map_mul,Complex.normSq_I,one_mul,hz])
  have hk : tr (H B (Complex.I*z))=0 := by
    rw [H_trace,mul_assoc,Complex.I_mul_re,hi,neg_zero,mul_zero]
  have ht := four_tests _ _ _ hp hm kp km hk
  rwa [split_square,hz,tra,trs] at ht

theorem radial (ha : A.PosSemidef) (hc : C.PosSemidef) (hn : Numeric A B C)
    (s : ℝ) (hs : 0 ≤ s) :
    4*s*frob B ≤ (tr A+s*tr C)^2 := radial_tests (input_psd ha hc hn) s hs

end SN2.Polar
end

open Matrix
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder
noncomputable section
namespace SN2.Polar
set_option maxHeartbeats 3000000

theorem minimize {r t m : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : ∀ s : ℝ, 0 ≤ s → 4*s*m ≤ (r+s*t)^2) : m ≤ r*t := by
  by_contra! h0
  have hm := (mul_nonneg hr ht).trans_lt h0
  rcases ht.eq_or_lt with htz|htp
  · subst t
    have hp : 0 ≤ (r^2+1)/(4*m) := by positivity
    have hx := h _ hp
    have he := div_mul_cancel₀ (r^2+1) (by positivity : (4*m:ℝ) ≠ 0)
    linarith only [hx,he]
  let s := m/t^2
  have hs : 0 < s := div_pos hm (sq_pos_of_pos htp)
  have he : s*t^2=m := div_mul_cancel₀ _ (pow_ne_zero 2 htp.ne')
  have hx := mul_le_mul_of_nonneg_right (h s hs.le) (sq_nonneg t)
  have hw : 4*m*m ≤ (r*t+m)^2 := by
    calc 4*m*m = 4*s*m*t^2 := by rw [← he]; ring
         _ ≤ _ := hx
         _ = (r*t+m)^2 := by rw [← he]; ring
  linarith only [hw,mul_pos (sub_pos.mpr h0)
    (show 0 < 3*m+r*t by linarith only [hm,mul_nonneg hr ht])]

variable {I : Type*} [Fintype I] {A B C : Matrix I I ℂ}

theorem frobenius_tests (ha : A.PosSemidef) (hc : C.PosSemidef)
    (h : ∀ z : ℂ, (A+Complex.normSq z • C + H B z).PosSemidef) :
    frob B ≤ tr A*tr C := minimize (tr_nonneg ha) (tr_nonneg hc) (radial_tests h)

theorem frobenius_trace (ha : A.PosSemidef) (hc : C.PosSemidef) (hn : Numeric A B C) :
    frob B ≤ tr A*tr C := minimize (tr_nonneg ha) (tr_nonneg hc) (radial ha hc hn)

/-- The Frobenius block inequality. No unitary polar decomposition or
nonsingularity assumptions on either diagonal block are used. -/
theorem frobenius (ha : A.PosSemidef) (hc : C.PosSemidef)
    (hn : ∀ v : I → ℂ, Complex.normSq (star v ⬝ᵥ B *ᵥ v) ≤
      (star v ⬝ᵥ A *ᵥ v).re * (star v ⬝ᵥ C *ᵥ v).re) :
    (∑ i, ∑ j, ‖B i j‖^2) ≤ A.trace.re*C.trace.re := by
  rw [← frob_eq]
  exact frobenius_trace ha hc hn

end SN2.Polar
