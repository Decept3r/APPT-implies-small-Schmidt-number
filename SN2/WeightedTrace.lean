import SN2.Sign
import SN2.Swap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! The finite-product decomposition and the weighted unitary-test inequality.
The test matrix is never presumed to commute with either factor. -/
open Matrix SN2.Polar
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace SN2.Weighted
set_option maxHeartbeats 1600000
variable {m n r l : ℕ}

def RankLe (r : ℕ) (x : Space m n → ℂ) : Prop :=
  ∃ (a : Fin r → Fin m → ℂ) (b : Fin r → Fin n → ℂ),
    ∀ i j, x (i,j) = ∑ k, a k i * b k j

def SchmidtLe (r : ℕ) (S : Op m n) : Prop :=
  ∃ (L : ℕ) (x : Fin L → Space m n → ℂ), (∀ i, RankLe r (x i)) ∧ S = ∑ i, proj (x i)

def BlockPos (r : ℕ) (W : Op m n) : Prop := ∀ x, RankLe r x → 0 ≤ quad W x

theorem rank_add {u v : Space m n → ℂ} (hu : RankLe r u) (hv : RankLe l v) :
    RankLe (r+l) (u+v) := by
  obtain ⟨a,b,e⟩ := hu
  obtain ⟨c,d,f⟩ := hv
  refine ⟨Fin.append a c,Fin.append b d,fun i j => ?_⟩
  simp [Fin.sum_univ_add,e,f]

theorem rank_zero (r : ℕ) : RankLe r (0 : Space m n → ℂ) := by
  exact ⟨0,0,by simp⟩

theorem rank_smul {v : Space m n → ℂ} (hv : RankLe r v) (z : ℂ) :
    RankLe r (z • v) := by
  obtain ⟨a,b,h⟩ := hv
  refine ⟨fun k i => z*a k i,b,fun i j => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,h,Finset.mul_sum,mul_assoc]

def rows (e : Fin l → Fin m) : Op m n := ∑ j, rowP (e j)

theorem rows_rank (e : Fin l → Fin m) (v : Space m n → ℂ) :
    RankLe l (rows e *ᵥ v) := by
  refine ⟨fun k i => if i = e k then 1 else 0, fun k j => v (e k,j), fun i j => ?_⟩
  simp only [rows, Matrix.sum_mulVec, Finset.sum_apply, row_action]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i=e k <;> simp [h]

theorem rank_shift (e : Fin l → Fin m) (D : Op m n) (t : ℝ)
    {v : Space m n → ℂ} (hv : RankLe r v) :
    RankLe (r+l) ((1-t • (rows e*D)) *ᵥ v) := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec]
  have h := rank_add hv (rank_smul (rows_rank e (D *ᵥ v)) (-(t:ℂ)))
  simpa [sub_eq_add_neg,Complex.real_smul] using h

theorem schmidt_pair {W : Op m n} (hb : BlockPos (r+l) W)
    {S : Op m n} (hs : SchmidtLe r S) (e : Fin l → Fin m) (D : Op m n) (t : ℝ) :
    0 ≤ pair ((1-t • (rows e*D))ᴴ*W*(1-t • (rows e*D))) S := by
  obtain ⟨K,x,hx,rfl⟩ := hs
  rw [pairing_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [pair_proj,conjugate_quad]
  exact hb _ (rank_shift e D t (hx i))



theorem rows_herm (e : Fin l → Fin m) : (rows e : Op m n)ᴴ=rows e := by
  unfold rows
  rw [conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold rowP
  rw [diagonal_conjTranspose]
  congr 1
  funext k
  by_cases h : k.1 = e i <;> simp [h]

theorem row_pair (i j : Fin m) : (rowP i : Op m n)*rowP j = if i=j then rowP i else 0 := by
  by_cases h : i=j
  · subst j
    simp [rowP,diagonal_mul_diagonal]
  · simp only [h,reduceIte]
    simp only [rowP,diagonal_mul_diagonal]
    ext k z
    by_cases a : k=z
    · subst z
      by_cases b : k.1=i <;> simp [b,h]
    · simp [a]

theorem rows_idem (e : Fin l ↪ Fin m) : (rows e : Op m n)*rows e=rows e := by
  unfold rows
  simp [Matrix.sum_mul, Matrix.mul_sum,row_pair,e.injective.eq_iff]

theorem compress_psd {W : Op m n} (hw : W.IsHermitian) (hb : BlockPos (r+l) W)
    (e : Fin l ↪ Fin m) (U : Op m n) :
    ((rows e*U)ᴴ*W*(rows e*U)).PosSemidef := by
  apply positive_functional (isHermitian_conjTranspose_mul_mul _ hw)
  intro v
  rw [pair_proj,conjugate_quad,← mulVec_mulVec]
  apply hb
  simpa using rank_add (rank_zero (m:=m) (n:=n) r) (rows_rank e (U *ᵥ v))

def pinv {R : Op m n} (h : R.IsHermitian) := synthesis h (fun i => (h.eigenvalues₀ i)⁻¹)

theorem pinv_square {R : Op m n} (h : R.IsHermitian) : pinv h*(R*R)=R := by
  have hr : R=synthesis h h.eigenvalues₀ := spectral_sum h
  unfold pinv
  conv_lhs => arg 2; rw [hr]
  rw [synthesis_mul,synthesis_mul]
  apply Eq.trans _ hr.symm
  congr 1
  funext i
  by_cases z : h.eigenvalues₀ i=0 <;> simp [z]

theorem pinv_defect {R : Op m n} (h : R.IsHermitian) : (1-R*pinv h).PosSemidef := by
  have hr : R=synthesis h h.eigenvalues₀ := spectral_sum h
  have hu : (1 : Op m n)=synthesis h (fun _ => 1) := by simp [synthesis,atom,resolution]
  have hp : R*pinv h = synthesis h (fun i => h.eigenvalues₀ i*(h.eigenvalues₀ i)⁻¹) :=
    (congrArg (fun X => X * pinv h) hr).trans (synthesis_mul _ _ _)
  rw [hp,hu]
  unfold synthesis
  rw [← Finset.sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro i _
  rw [← sub_smul]
  apply (posSemidef_vecMulVec_self_star _).smul
  by_cases hz : h.eigenvalues₀ i=0 <;> simp [hz]

theorem group_bound {W U R : Op m n} (hw : W.IsHermitian) (hb : BlockPos (r+l) W)
    (hr : R.IsHermitian) (hs : SchmidtLe r (R*R)) (hu : (1-U*Uᴴ).PosSemidef)
    (e : Fin l ↪ Fin m) (t : ℝ) :
    2*t*tr (W*(rows e*U)*R) ≤ pair W (R*R)+t^2*tr (W*rows e) := by
  let A := rows e * U
  let V := pinv hr
  have vherm : Vᴴ=V := synthesis_herm _ _
  have ve : V*(R*R)=R := pinv_square hr
  have h := schmidt_pair hb hs e (U*V) t
  rw [← Matrix.mul_assoc (rows e) U V] at h
  change 0 ≤ pair ((1-t • (A*V))ᴴ*W*(1-t • (A*V))) (R*R) at h
  have rr : (R*R).IsHermitian := by simp [IsHermitian,conjTranspose_mul,hr.eq]
  rw [test_expand hw rr] at h
  have eq1 : W*(A*V)*(R*R)=W*A*R := by simp only [Matrix.mul_assoc,ve]
  rw [eq1] at h
  have pw := compress_psd hw hb e (1 : Op m n)
  simp only [Matrix.mul_one,rows_herm] at pw
  have pc := trace_product pw hu
  rw [Matrix.mul_sub,Matrix.mul_one,trd] at pc
  have eq2 : pair ((A*V)ᴴ*W*(A*V)) (R*R)=tr ((Aᴴ*W*A)*(R*V)) := by
    change tr (_*_) = _
    rw [conjTranspose_mul,vherm]
    simp only [Matrix.mul_assoc,ve]
    rw [trm V]
    simp [Matrix.mul_assoc]
  have tt : tr (Aᴴ*W*A)≤tr (W*rows e) := by
    have ep : tr (rows e*W*rows e)=tr (W*rows e) := by
      rw [Matrix.mul_assoc,trm,Matrix.mul_assoc,rows_idem]
    have ec : tr (Aᴴ*W*A)=tr ((rows e*W*rows e)*(U*Uᴴ)) := by
      unfold A
      rw [conjTranspose_mul,rows_herm]
      simp only [Matrix.mul_assoc]
      rw [trm Uᴴ]
      simp [Matrix.mul_assoc]
    rw [ep] at pc
    rw [ec]
    linarith only [pc]
  have hc := trace_product (compress_psd hw hb e U) (pinv_defect hr)
  change 0 ≤ tr ((Aᴴ*W*A)*(1-R*V)) at hc
  rw [Matrix.mul_sub,Matrix.mul_one,trd] at hc
  rw [eq2] at h
  linarith only [h,mul_nonneg (sq_nonneg t) hc,mul_le_mul_of_nonneg_left tt (sq_nonneg t)]

def cycleRows [NeZero m] (hl : l≤m) (i : Fin m) : Fin l ↪ Fin m :=
  ⟨fun j => Fin.castLE hl j + i, fun a b eq => Fin.ext (congrArg (fun v : Fin m => v.val) (show Fin.castLE hl a = Fin.castLE hl b from add_right_cancel eq))⟩

theorem cycle_sum [NeZero m] (hl : l≤m) :
    (∑ i : Fin m, rows (cycleRows hl i) : Op m n) = (l:ℝ) • (1 : Op m n) := by
  unfold rows
  rw [Finset.sum_comm]
  have e (j : Fin l) : (∑ i : Fin m, rowP (cycleRows hl i j) : Op m n)=1 :=
    (Equiv.sum_comp (Equiv.addLeft (Fin.castLE hl j)) (fun i => (rowP i : Op m n))).trans row_sum
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm

theorem unitary_test_left [NeZero m] (hl : l≤m) {W R U : Op m n}
    (hw : W.IsHermitian) (hb : BlockPos (r+l) W) (ht : W.trace=1)
    (hr : R.IsHermitian) (hs : SchmidtLe r (R*R)) (hu : (1-U*Uᴴ).PosSemidef) :
    (l:ℝ)*(tr (W*U*R))^2 ≤ (m:ℝ)*pair W (R*R) := by
  let t := tr (W*U*R)
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => group_bound hw hb hr hs hu (cycleRows hl i) t
  have e1 : (∑ i : Fin m, tr (W*(rows (cycleRows hl i)*U)*R)) = (l:ℝ)*t := by
    simp only [tr,← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,
      cycle_sum,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul]
    exact trs _ _
  have e2 : (∑ i : Fin m, tr (W*rows (cycleRows hl i))) = (l:ℝ) := by
    simp only [tr,← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,cycle_sum,Matrix.mul_smul,
      Matrix.trace_smul,ht,Complex.real_smul,mul_one,Complex.ofReal_re]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,e1,e2] at h
  change (l:ℝ)*t^2 ≤ _
  linarith only [h]

open scoped Matrix.Norms.L2Operator

/-- Nuclear norm, as the trace of the positive square root of the Gram matrix. -/
def traceNorm (A : Op m n) : ℝ := tr (CFC.sqrt (Aᴴ*A))

theorem polar_contraction (A : Op m n) :
    ∃ U : Op m n, (1-U*Uᴴ).PosSemidef ∧ tr (U*A)=traceNorm A := by
  let B := CFC.sqrt (Aᴴ*A)
  have bp : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have be : B*B=Aᴴ*A := CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg
  let V := pinv bp.isHermitian
  have vh : Vᴴ=V := synthesis_herm _ _
  have vb : V*(B*B)=B := pinv_square bp.isHermitian
  refine ⟨V*Aᴴ,?_,?_⟩
  · rw [conjTranspose_mul,vh,conjTranspose_conjTranspose,← Matrix.mul_assoc,
        Matrix.mul_assoc V Aᴴ A,← be,vb]
    exact pinv_defect _
  · rw [Matrix.mul_assoc,← be,vb]
    rfl

theorem traceNorm_left [NeZero m] (hl : l≤m) {W R : Op m n}
    (hw : W.IsHermitian) (hb : BlockPos (r+l) W) (ht : W.trace=1)
    (hr : R.IsHermitian) (hs : SchmidtLe r (R*R)) :
    (l:ℝ)*(traceNorm (R*W))^2 ≤ (m:ℝ)*pair W (R*R) := by
  obtain ⟨U,hu,e⟩ := polar_contraction (R*W)
  have h := unitary_test_left hl hw hb ht hr hs hu
  have t : tr (W*U*R)=traceNorm (R*W) := by
    rw [Matrix.mul_assoc,trm,Matrix.mul_assoc,e]
  rwa [t] at h

theorem rank_swap {v : Space m n → ℂ} (h : RankLe r v) : RankLe r (v ∘ Prod.swap) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨b,a,fun i j => by simpa [mul_comm] using h j i⟩

theorem schmidt_swap {S : Op m n} (h : SchmidtLe r S) : SchmidtLe r (swapOp S) := by
  obtain ⟨k,x,hx,rfl⟩ := h
  refine ⟨k,fun i => x i ∘ Prod.swap,fun i => rank_swap (hx i),?_⟩
  ext a b
  simp [swapOp,Matrix.sum_apply,proj,vecMulVec_apply]

theorem swap_test_quad (W : Op m n) (v : Space n m → ℂ) :
    quad (swapOp W) v=quad W (v ∘ Prod.swap) := by
  unfold quad dotProduct Matrix.mulVec
  simp only [Fintype.sum_prod_type,swapOp,Matrix.submatrix_apply,Prod.swap_prod_mk,
    Function.comp_apply,Pi.star_apply]
  conv_lhs => arg 1; rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp only [dotProduct,Fintype.sum_prod_type,Function.comp_apply,Prod.swap_prod_mk]
  rw [Finset.sum_comm]

theorem block_swap {W : Op m n} (h : BlockPos r W) : BlockPos r (swapOp W) := by
  intro v hv
  rw [swap_test_quad]
  exact h _ (rank_swap hv)

theorem swapTrace (W : Op m n) : (swapOp W).trace=W.trace := by
  simp only [Matrix.trace,Fintype.sum_prod_type,Matrix.diag_apply,swapOp,Matrix.submatrix_apply]
  apply Finset.sum_comm

theorem swap_one_sub (U : Op m n) : swapOp (1-U*Uᴴ)=1-swapOp U*(swapOp U)ᴴ := by
  have e : swapOp (1 : Op m n)=1 := by
    ext ⟨i,j⟩ ⟨k,d⟩
    simp [swapOp,Matrix.one_apply,and_comm]
  rw [← swap_adjoint,← swap_mul,← e]
  rfl

theorem test_right [NeZero n] (hl : l≤n) {W R U : Op m n}
    (hw : W.IsHermitian) (hb : BlockPos (r+l) W) (ht : W.trace=1)
    (hr : R.IsHermitian) (hs : SchmidtLe r (R*R)) (hu : (1-U*Uᴴ).PosSemidef) :
    (l:ℝ)*(tr (W*U*R))^2 ≤ (n:ℝ)*pair W (R*R) := by
  have ht' : (swapOp W).trace=1 := (swapTrace _).trans ht
  have hs' := schmidt_swap hs
  rw [swap_mul] at hs'
  have hu' : (swapOp (1-U*Uᴴ)).PosSemidef := hu.submatrix _
  rw [swap_one_sub] at hu'
  have h := unitary_test_left hl (hw.submatrix Prod.swap) (block_swap hb) ht'
    (hr.submatrix Prod.swap) hs' hu'
  change (l:ℝ)* (tr (swapOp W*swapOp U*swapOp R))^2 ≤ (n:ℝ)*pair (swapOp W) (swapOp R*swapOp R) at h
  simpa only [tr,pair,← swap_mul,swapTrace] using h

/-- Theorem 13, including singular weights. The trace norm is the actual
`Tr sqrt (Xᴴ X)`, and neither a unitary polar completion nor a nonsingular
limiting approximation is required. -/
theorem theorem13 {k : ℕ} (hr1 : 1≤r) (hrk : r<k) (hkm : k≤m) (hkn : k≤n)
    {W R : Op m n} (hw : W.IsHermitian) (hb : BlockPos k W) (ht : W.trace=1)
    (hr : R.PosSemidef) (hs : SchmidtLe r (R*R)) :
    (traceNorm (R*W))^2 ≤ ((min m n:ℕ):ℝ)/(k-r:ℕ)*pair W (R*R) := by
  let : NeZero m := ⟨by omega⟩
  let : NeZero n := ⟨by omega⟩
  have h0 : (0:ℝ)<(k-r:ℕ) := by exact_mod_cast (show 0<k-r by omega)
  obtain ⟨U,hu,e⟩ := polar_contraction (R*W)
  have t : tr (W*U*R)=traceNorm (R*W) := by rw [Matrix.mul_assoc,trm,Matrix.mul_assoc,e]
  have hb' : BlockPos (r+(k-r)) W := by simpa only [Nat.add_sub_of_le hrk.le] using hb
  have h : ((k-r:ℕ):ℝ)*(traceNorm (R*W))^2 ≤ ((min m n:ℕ):ℝ)*pair W (R*R) := by
    cases le_total m n with
    | inl hm =>
      rw [min_eq_left hm,←t]
      exact unitary_test_left (by omega) hw hb' ht hr.isHermitian hs hu
    | inr hn =>
      rw [min_eq_right hn,←t]
      exact test_right (by omega) hw hb' ht hr.isHermitian hs hu
  rw [div_mul_eq_mul_div,le_div_iff₀ h0]
  linarith only [h]

theorem rank_two_iff (x : Space m n → ℂ) : RankLe 2 x ↔ RankLeTwo x := by
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨a 0,a 1,b 0,b 1,fun i j => by simpa only [Fin.sum_univ_two] using e i j⟩
  · rintro ⟨a,c,b,d,e⟩
    exact ⟨![a,c],![b,d],fun i j => by simpa [Fin.sum_univ_two] using e i j⟩

theorem schmidt_two_iff (S : Op m n) : SchmidtLe 2 S ↔ SchmidtLeTwo S := by
  constructor
  · rintro ⟨L,x,h,e⟩
    exact ⟨L,x,fun i => (rank_two_iff _).mp (h i),e⟩
  · rintro ⟨L,x,h,e⟩
    exact ⟨L,x,fun i => (rank_two_iff _).mpr (h i),e⟩

/-- The identity is separable as a sum over the actual product coordinate basis. -/
theorem identity_schmidt : SchmidtLe 1 (1 : Op m n) := by
  let E := (Fintype.equivFin (Space m n)).symm
  refine ⟨Fintype.card (Space m n),fun i => (1 : Op m n).col (E i),fun i => ?_,?_⟩
  · refine ⟨fun _ a => if a=(E i).1 then 1 else 0,
      fun _ b => if b=(E i).2 then 1 else 0,fun a b => ?_⟩
    by_cases h : a=(E i).1 <;> by_cases g : b=(E i).2 <;>
      simp [Matrix.col_apply,Prod.ext_iff,h,g]
  · rw [E.sum_comp (fun i => proj ((1 : Op m n).col i))]
    simpa using unit_expand (1 : Op m n)

/-- Equation (12) in trace-one normalization. -/
theorem normalized_traceNorm {k : ℕ} (hk : 1<k) (hm : k≤m) (hn : k≤n)
    {W : Op m n} (hw : W.IsHermitian) (hb : BlockPos k W) (ht : W.trace=1) :
    (traceNorm W)^2 ≤ ((min m n:ℕ):ℝ)/(k-1:ℕ) := by
  have hs : SchmidtLe 1 ((1 : Op m n)*1) := by simpa using (identity_schmidt (m:=m) (n:=n))
  simpa [pair,ht] using theorem13 (r:=1) le_rfl hk hm hn hw hb ht Matrix.PosSemidef.one hs

end SN2.Weighted

