import SN2.PrincipalRankBounds
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Increasing the Schmidt test rank propagates every established order
of elementary symmetric positivity by one. Pivots are true product coordinates;
the Schur complement is padded on the original, unchanged tensor cut.
Zero pivots are handled exactly, without dividing by a zero diagonal. -/
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2.Weighted
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {m n k j : ℕ}

def pivotRest (W : Op m n) (p : Space m n) : Op m n :=
  W - (W p p)⁻¹ • vecMulVec (W.col p) (W p)

def pivotMap (W : Op m n) (p : Space m n) : Op m n :=
  1 - (W p p)⁻¹ • vecMulVec (Pi.single p 1) (W p)

theorem pivot_congruence (W : Op m n) (p : Space m n) :
    (pivotMap W p)ᴴ * W * pivotMap W p = pivotRest W p := by
  classical
  have e : W * pivotMap W p = pivotRest W p := by
    simp only [pivotMap,pivotRest,mul_sub,Matrix.mul_one,Matrix.mul_smul,mul_vecMulVec,mulVec_single_one]
  by_cases hp : W p p = 0
  · simp [pivotMap,pivotRest,hp]
  have hr : (pivotRest W p).row p = 0 := by
    funext q
    change W p q - (W p p)⁻¹*(W p p*W p q)=0
    field_simp <;> ring
  rw [Matrix.mul_assoc,e]
  simp [pivotMap,sub_mul,Matrix.smul_mul,vecMulVec_mul,hr]

theorem pivot_physical {W : Op m n} (hw : W.IsHermitian) (hb : BlockPos (k+1) W)
    (p : Space m n) : (pivotRest W p).IsHermitian ∧ BlockPos k (pivotRest W p) := by
  rw [←pivot_congruence]
  refine ⟨isHermitian_conjTranspose_mul_mul _ hw,?_⟩
  intro x hx
  rw [conjugate_quad]
  apply hb
  have h := rank_add hx (rank_smul (rank_single (r:=1) le_rfl p)
    (-((W p p)⁻¹*((W p) ⬝ᵥ x))))
  convert h using 1
  congr 1
  funext q
  simp only [pivotMap,sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec,Pi.sub_apply,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul,op_smul_eq_smul,neg_mul]
  ring

theorem null_pivot_row {W : Op m n} (hw : W.IsHermitian) (hb : BlockPos (k+1) W)
    (hk : 1≤k) (p : Space m n) (hp : W p p=0) : ∀ q, W q p=0 := by
  intro q
  let s : Finset (Space m n) := {p,q}
  have hc : s.card≤k+1 := by
    have h := Finset.card_insert_le p {q}
    simp only [card_singleton] at h
    change (insert p {q} : Finset (Space m n)).card ≤ k+1
    omega
  let a : s := ⟨p,by simp [s]⟩
  let b : s := ⟨q,by simp [s]⟩
  have hd := (principal_psd hw hb s hc).dotProduct_mulVec_zero_iff (x:=Pi.single a 1)
  have hz := hd.mp (by simpa [Pi.star_single,mulVec_single_one,single_dotProduct,a] using hp)
  simpa only [mulVec_single_one,Pi.zero_apply,Matrix.col_apply,Matrix.submatrix_apply,a,b] using congrFun hz b

theorem pivot_word (W : Op m n) (p : Space m n) (x : Fin j → Space m n)
    (hz : W p p=0 → ∀ q, W q p=0) :
    (W.submatrix (Fin.snoc x p) (Fin.snoc x p)).det =
      W p p*((pivotRest W p).submatrix x x).det := by
  classical
  by_cases hp : W p p=0
  · rw [hp,zero_mul]
    apply det_eq_zero_of_column_eq_zero (Fin.last j)
    intro i
    rw [submatrix_apply,Fin.snoc_last]
    apply hz hp
  let A : Matrix (Fin j) (Fin j) ℂ := W.submatrix x x
  let B : Matrix (Fin j) (Fin 1) ℂ := fun i _ => W (x i) p
  let C : Matrix (Fin 1) (Fin j) ℂ := fun _ i => W p (x i)
  let D : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => W p p
  letI : Invertible D := ⟨fun _ _ => (W p p)⁻¹, by
    ext i l
    change (∑ _ : Fin 1, (W p p)⁻¹ * W p p) = (1 : Matrix (Fin 1) (Fin 1) ℂ) i l
    simp [hp,Matrix.one_apply,Subsingleton.elim i l],by
    ext i l
    change (∑ _ : Fin 1, W p p * (W p p)⁻¹) = (1 : Matrix (Fin 1) (Fin 1) ℂ) i l
    simp [hp,Matrix.one_apply,Subsingleton.elim i l]⟩
  let L := W.submatrix (Fin.snoc x p) (Fin.snoc x p)
  have hleft (i : Fin j) : Fin.castAdd 1 i=i.castSucc := rfl
  have hright (i : Fin 1) : Fin.natAdd j i=Fin.last j := Fin.ext (by simp [Subsingleton.elim i 0])
  have e : L.submatrix finSumFinEquiv finSumFinEquiv=fromBlocks A B C D := by
    ext i l
    cases i with
    | inl i => cases l with
      | inl t => simp [L,A,hleft]
      | inr t => fin_cases t; simp only [L,submatrix_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,hleft,hright,Fin.snoc_castSucc,Fin.snoc_last]; rfl
    | inr i => fin_cases i; cases l with
      | inl t => simp only [L,submatrix_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,hleft,hright,Fin.snoc_castSucc,Fin.snoc_last]; rfl
      | inr t => fin_cases t; simp only [L,submatrix_apply,finSumFinEquiv_apply_right,hright,Fin.snoc_last]; rfl
  have d : D.det=W p p := by rw [det_unique]
  have h : A-B*⅟D*C=(pivotRest W p).submatrix x x := by
    ext i l
    change W (x i) (x l) - (∑ z : Fin 1, (∑ t : Fin 1, _ * (W p p)⁻¹) * _) = _
    simp [A,B,C,pivotRest,submatrix_apply,vecMulVec_apply]
    ring
  change L.det=_
  rw [←det_submatrix_equiv_self finSumFinEquiv L,e,det_fromBlocks₂₂,d,h]

theorem word_re_eigen {W : Op m n} (hw : W.IsHermitian) (j : ℕ) :
    (∑ x : Fin j → Space m n, (W.submatrix x x).det.re) =
    (j.factorial:ℝ)*elem hw.eigenvalues₀ univ j := by
  have e := congrArg Complex.re (word_sum_minors W j)
  simp only [Complex.mul_re, Complex.natCast_im, Complex.natCast_re,zero_mul,sub_zero,Complex.re_sum] at e
  rw [e]
  by_cases h : j ≤ Fintype.card (Space m n)
  · rw [elem_eq_sum_minors hw j h]
  have h₁ : (univ : Finset (Space m n)).card < j := by simpa using Nat.lt_of_not_ge h
  have h₂ : (univ : Finset (Index (Space m n))).card < j := by simpa using Nat.lt_of_not_ge h
  simp [elem,powersetCard_eq_empty.mpr h₁,powersetCard_eq_empty.mpr h₂]

theorem schur_step (hk : 1≤k) {s : ℕ}
    (g : ∀ {V : Op m n} (hv : V.IsHermitian), BlockPos k V → InGamma hv.eigenvalues₀ univ s)
    {W : Op m n} (hw : W.IsHermitian) (hb : BlockPos (k+1) W) :
    InGamma hw.eigenvalues₀ univ (s+1) := by
  classical
  intro j hj
  cases j with
  | zero => simp
  | succ j =>
    have P : 0 ≤ ∑ x : Fin (j+1) → Space m n, (W.submatrix x x).det.re := by
      let E := Fin.snocEquiv (n:=j) (fun _ => Space m n)
      rw [←E.sum_comp (fun x => (W.submatrix x x).det.re),Fintype.sum_prod_type]
      apply sum_nonneg
      intro p _
      change 0 ≤ ∑ x : Fin j → Space m n, (W.submatrix (Fin.snoc x p) (Fin.snoc x p)).det.re
      have hp : 0 ≤ W p p := by
        let T : Finset (Space m n) := {p}
        let a : T := ⟨p,by simp [T]⟩
        exact (principal_psd hw hb T (by simp [T])).diag_nonneg (i:=a)
      obtain ⟨ha,hb'⟩ := pivot_physical hw hb p
      simp only [pivot_word W p _ (null_pivot_row hw hb hk p),Complex.mul_re,
        (Complex.nonneg_iff.mp hp).2.symm,zero_mul,sub_zero,←mul_sum]
      rw [word_re_eigen ha]
      exact mul_nonneg (Complex.nonneg_iff.mp hp).1 (mul_nonneg (by positivity) (g ha hb' _ (by omega)))
    rw [word_re_eigen hw] at P
    exact nonneg_of_mul_nonneg_right P (by exact_mod_cast Nat.factorial_pos (j+1))

/-- Full unconditional linear ladder above the verified quadratic and quintic base cases. -/
theorem gamma_linear (hk : 2≤k) {W : Op m n} (hw : W.IsHermitian)
    (hb : BlockPos k W) : InGamma hw.eigenvalues₀ univ (k+3) := by
  induction k, hk using Nat.le_induction generalizing W with
  | base => exact gamma_verifiedOrder (k:=2) (by decide) hw hb
  | succ k hk ih => exact schur_step (by omega) (fun hv h => ih hv h) hw hb

theorem absolute_linear (hk : 2≤k) {R : Op m n} (hr : R.PosSemidef)
    (h : GammaDual (k+3) hr.isHermitian.eigenvalues₀) :
    ∀ U ∈ unitaryGroup (Space m n) ℂ, SchmidtLe k (U*R*Uᴴ) :=
  absolute_from_cone (by omega) (fun hw hb _ => gamma_linear hk hw hb) hr h

end SN2.Weighted
