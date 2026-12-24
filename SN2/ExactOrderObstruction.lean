import SN2.NextOrderObstruction

/-! A negative lower elementary symmetric value can be raised to any
specified higher order by adding positive spectral mass and renormalizing.
In particular the very next triangular value itself can be strictly negative. -/
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2.Weighted
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Fintype K] [DecidableEq K]

theorem raise_negative_scalar {j s : ℕ} {x : K→ℝ} (hj : elem x univ j<0)
    (hs : j≤s) (hd : s≤Fintype.card K) : ∃ y : K→ℝ, x≤y ∧ elem y univ s<0 := by
  induction s, hs using Nat.le_induction with
  | base => exact ⟨x,le_rfl,hj⟩
  | succ s hs ih =>
    obtain ⟨y,hy,hh⟩ := ih (by omega)
    cases s with
    | zero => norm_num at hh
    | succ l =>
      have e (i : K) : elem y (univ.erase i) (l+1) =
          elem y univ (l+1)-y i*elem y (univ.erase i) l := by
        linarith only [elem_step (mem_univ i) y l]
      have H : ∑ i, elem y (univ.erase i) (l+1) < 0 := by
        simp_rw [e]
        rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,elem_count]
        have d' : (l+1:ℕ)<Fintype.card K := by omega
        have d'' : ((l+1:ℕ):ℝ)<(Fintype.card K:ℝ) := by exact_mod_cast d'
        nlinarith only [mul_neg_of_pos_of_neg (sub_pos.mpr d'') hh]
      obtain ⟨i,hi⟩ : ∃ i : K, elem y (univ.erase i) (l+1) < 0 := by
        by_contra! h
        exact (sum_nonneg (fun i _ => h i)).not_gt H
      let L := (|elem y univ (l+2)|+1)/(-elem y (univ.erase i) (l+1))
      have hL : 0<L := div_pos (by positivity) (neg_pos.mpr hi)
      let z (a : K) := if a=i then y i+L else y a
      refine ⟨z,hy.trans (fun a => by by_cases h:a=i <;> simp [z,h,hL.le]),?_⟩
      have he (q : ℕ) : elem z (univ.erase i) q=elem y (univ.erase i) q := by
        apply sum_congr rfl
        intro t ht
        apply prod_congr rfl
        intro a ha
        exact ite_eq_right (mem_erase.mp ((mem_powersetCard.mp ht).1 ha)).1
      have hh' := elem_step (mem_univ i) y (l+1)
      rw [elem_step (mem_univ i) z (l+1),he,he]
      have hLi : L*(-elem y (univ.erase i) (l+1))=|elem y univ (l+2)|+1 :=
        div_mul_cancel₀ _ (neg_ne_zero.mpr hi.ne)
      simp only [z,ite_eq_left rfl]
      nlinarith only [hh',hLi,le_abs_self (elem y univ (l+2))]

def realDiag (x : K→ℝ) : Matrix K K ℂ := diagonal (fun i => (x i:ℂ))

theorem spectral_elem_of_charpoly {M : Matrix K K ℂ} (hm : M.IsHermitian)
    (x : K→ℝ) (cp : M.charpoly=(realDiag x).charpoly) (s : ℕ) (hd : s≤Fintype.card K) :
    elem hm.eigenvalues₀ univ s=elem x univ s := by
  have e := charpoly_coeff_eq_sum_minors M s hd
  rw [cp,charpoly_coeff_eq_sum_minors (realDiag x) s hd] at e
  have h := mul_left_cancel₀ (pow_ne_zero s (neg_ne_zero.mpr (one_ne_zero: (1:ℂ)≠0))) e
  rw [elem_eq_sum_minors hm s hd]
  have er := congrArg Complex.re h.symm
  simp only [Complex.re_sum] at er
  rw [er]
  apply sum_congr rfl
  intro t ht
  rw [realDiag,submatrix_diagonal _ _ Subtype.val_injective,det_diagonal]
  rw [Finset.prod_subtype t (p:=fun i => i∈t) (fun _ => Iff.rfl)]
  · simp only [Function.comp_apply,←Complex.ofReal_prod,Complex.ofReal_re]
  · infer_instance

def inBasis (U : Matrix K K ℂ) (x : K→ℝ) : Matrix K K ℂ := U*realDiag x*Uᴴ

theorem inBasis_herm (U : Matrix K K ℂ) (x : K→ℝ) : (inBasis U x).IsHermitian :=
  isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_of_self_adjoint _
    (funext fun i => by simp))

theorem inBasis_add (U : Matrix K K ℂ) (x y : K→ℝ) :
    inBasis U (x+y)=inBasis U x+inBasis U y := by
  have e : realDiag (x+y)=realDiag x+realDiag y := by
    unfold realDiag
    simp only [Pi.add_apply,Complex.ofReal_add,diagonal_add]
  simp only [inBasis,e,Matrix.mul_add,Matrix.add_mul]

theorem inBasis_scale (U : Matrix K K ℂ) (c : ℝ) (y : K→ℝ) :
    inBasis U (fun i => c*y i)=c • inBasis U y := by
  have e : realDiag (fun i => c*y i)=c • realDiag y := by
    unfold realDiag
    rw [←diagonal_smul]
    congr 1; funext i; simp [Complex.real_smul]
  simp only [inBasis,e,Matrix.mul_smul,Matrix.smul_mul]

theorem inBasis_elem {U : Matrix K K ℂ} (hU : Uᴴ*U=1) (x : K→ℝ) (s : ℕ)
    (hd : s≤Fintype.card K) :
    elem (inBasis_herm U x).eigenvalues₀ univ s=elem x univ s := by
  apply spectral_elem_of_charpoly _ _ _ _ hd
  rw [inBasis,Matrix.charpoly_mul_comm,←Matrix.mul_assoc,hU,Matrix.one_mul]

theorem inBasis_trace {U : Matrix K K ℂ} (hU : Uᴴ*U=1) (x : K→ℝ) :
    (inBasis U x).trace=(∑ i,x i:ℝ) := by
  rw [inBasis,trace_mul_comm,← Matrix.mul_assoc,hU,Matrix.one_mul,realDiag,trace_diagonal]
  simp

variable {m n k : ℕ}

theorem raise_negative_witness {j s : ℕ} {W : Op m n} (hw : W.IsHermitian)
    (hb : BlockPos k W) (ht : W.trace=1) (he : elem hw.eigenvalues₀ univ j<0)
    (hjs : j≤s) (hs : s≤Fintype.card (Space m n)) :
    ∃ (V : Op m n) (hv : V.IsHermitian), BlockPos k V ∧ V.trace=1 ∧ elem hv.eigenvalues₀ univ s<0 := by
  let U : Op m n := hw.eigenvectorUnitary
  let x := hw.eigenvalues
  have hx : W=inBasis U x := hw.spectral_theorem
  have hU : Uᴴ*U=1 := mem_unitaryGroup_iff'.mp hw.eigenvectorUnitary.property
  have h0 : elem x univ j<0 := by
    have cp := hw.charpoly_eq.trans (charpoly_diagonal (fun i => (x i:ℂ))).symm
    exact (spectral_elem_of_charpoly hw x cp j (hjs.trans hs)) ▸ he
  obtain ⟨y,hy,hey⟩ := raise_negative_scalar h0 hjs hs
  let T := ∑ i,y i
  have htx : ∑ i,x i=1 := by
    have e := inBasis_trace hU x
    rw [←hx,ht] at e
    exact_mod_cast e.symm
  have hT : 0<T := lt_of_lt_of_le (by rw [htx]; norm_num) (sum_le_sum (fun i _ => hy i))
  let z (i : Space m n) := T⁻¹*y i
  refine ⟨inBasis U z,inBasis_herm U z,?_,?_,?_⟩
  · have hp : (inBasis U (y-x)).PosSemidef := (Matrix.PosSemidef.diagonal
      (fun i => by change (0:ℂ)≤((y i-x i:ℝ):ℂ); exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hy i),by simp⟩)).mul_mul_conjTranspose_same U
    have hY : inBasis U y=W+inBasis U (y-x) := by
      rw [hx,←inBasis_add]
      congr 1; abel
    intro v hv
    have hh := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg v)).1
    change 0≤quad (inBasis U (fun i => T⁻¹*y i)) v
    rw [inBasis_scale,hY]
    change 0≤((star v ⬝ᵥ ((T⁻¹ • (W+inBasis U (y-x))) *ᵥ v)).re)
    rw [smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul,add_mulVec,dotProduct_add,Complex.add_re]
    exact mul_nonneg (inv_nonneg.mpr hT.le) (add_nonneg (hb v hv) hh)
  · rw [inBasis_trace hU]
    simp only [z,←mul_sum]
    exact_mod_cast inv_mul_cancel₀ hT.ne'
  · rw [inBasis_elem hU z s hs,show z=(fun i => T⁻¹*y i) by rfl,elem_scale]
    exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr hT) _) hey

theorem triangular_negative (hk : 1≤k) (hm : k<m) (hn : k<n) :
    ∃ (W : Op m n) (hw : W.IsHermitian), BlockPos k W ∧ W.trace=1 ∧
      elem hw.eigenvalues₀ univ ((k+2).choose 2)<0 := by
  obtain ⟨W,hw,hb,ht,j,hj,he⟩ := next_order_witness hk hm hn
  apply raise_negative_witness hw hb ht he hj
  simp only [Fintype.card_prod,Fintype.card_fin]
  apply le_trans _ (Nat.mul_le_mul (show k+1≤m by omega) (show k+1≤n by omega))
  rw [Nat.choose_two_right,show k+2-1=k+1 by omega]
  apply Nat.div_le_of_le_mul
  nlinarith

end SN2.Weighted
