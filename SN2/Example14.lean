import SN2.ExampleData
import SN2.ExampleNorm
import SN2.OrderFive

/-! The two independence witnesses of Example 14. The second weighted
trace inequality quantifies over all native weights, not just a sample. -/
namespace SN2.Ex14
open Matrix Finset SN2.Polar SN2.Weighted
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2048
theorem emb_smul (t : ℚ) (A : QMat) : emb (t • A) = (t:ℝ) • emb A := by
  ext i j
  simp [emb,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Complex.real_smul]

theorem f_action (x : K → ℂ) (i j : Fin 3) :
    (F *ᵥ x) (i,j) = if i.val<2 ∧ j.val<2 then x (j,i) else 0 := by
  by_cases hi : i.val<2 <;> by_cases hj : j.val<2 <;>
    simp [F,emb,Fq,RingHom.mapMatrix_apply,Matrix.map_apply,mulVec,dotProduct,hi,hj,apply_ite,ite_mul]

theorem f_block : BlockPos 1 F := by
  intro x hx
  obtain ⟨u,v,h⟩ := hx
  have e (i j : Fin 3) : x (i,j) = u 0 i*v 0 j := by simpa using h i j
  let z : ℂ := ∑ i : Fin 3, if i.val<2 then u 0 i*star (v 0 i) else 0
  have hdot : star x ⬝ᵥ (F *ᵥ x) = z*star z := by
    simp only [dotProduct,Fintype.sum_prod_type,Pi.star_apply,f_action,e,star_mul',z,
      star_sum,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    by_cases hi : i.val<2 <;> by_cases hj : j.val<2 <;> simp [hi,hj]; ring
  rw [quad,hdot,Complex.star_def,Complex.mul_conj]
  exact Complex.normSq_nonneg _

theorem P_proj : P.IsHermitian ∧ P*P=P ∧ P.PosSemidef := by
  obtain ⟨e1,_,_,e4,_⟩ := qdata
  have e : Fᴴ*F=P := by rw [herms.2.2.2.eq];exact (map_mul emb _ _).symm.trans (congrArg emb e1)
  have h : P.PosSemidef := e ▸ posSemidef_conjTranspose_mul_self _
  exact ⟨h.isHermitian,(map_mul emb _ _).symm.trans (congrArg emb e4),h⟩

theorem qp {A : Op 3 3} (h : A.PosSemidef) (x : K→ℂ) : 0≤quad A x :=
  (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg x)).1

theorem qb_add {A B : Op 3 3} (x : K→ℂ) : quad (A+B) x=quad A x+quad B x := by
  simp [quad,Matrix.add_mulVec,dotProduct_add]

theorem qb_smul (t : ℝ) (A : Op 3 3) (x : K→ℂ) : quad (t • A) x=t*quad A x := by
  simp [quad,Matrix.smul_mulVec,dotProduct_smul,Complex.real_smul]

theorem block_pair {A S : Op 3 3} (h : BlockPos 1 A) (hs : SchmidtLe 1 S) : 0≤pair A S := by
  obtain ⟨l,x,hx,rfl⟩ := hs
  simp only [pair,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => (pair_proj A _).ge.trans' (h (x i) (hx i))

theorem P_compl : (1-P).PosSemidef := by
  have e : (1-P)ᴴ*(1-P)=1-P := by
    simp only [conjTranspose_sub,conjTranspose_one,P_proj.1.eq,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.one_mul,Matrix.mul_one,P_proj.2.1]; abel
  exact e ▸ posSemidef_conjTranspose_mul_self _

theorem decompositions : W₁=(1/12:ℝ) • (F+(2:ℝ) • (1-P)) ∧
    W₂=(1/8:ℝ) • (P+(2:ℝ) • F) ∧
    (3:ℝ) • W₂-(4:ℝ) • (W₂*W₂)=(1/16:ℝ) • (P+(8:ℝ) • F) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hq,_⟩ := qdata
  have h := congrArg emb hq
  simp only [map_sub,map_add,map_nsmul,map_mul,emb_smul] at h
  constructor
  · unfold W₁ W1q
    rw [emb_smul,map_add,map_nsmul,map_sub,map_one]
    norm_num [F,P, two_smul]
  constructor
  · unfold W₂ W2q
    rw [emb_smul,map_add,map_nsmul]
    norm_num [F,P, two_smul]
  · norm_cast at h ⊢
    convert h using 1 <;> norm_num [W₂,P,F,← Nat.cast_smul_eq_nsmul ℝ]

theorem blocks : BlockPos 1 W₁ ∧ BlockPos 1 W₂ ∧ BlockPos 1 ((3:ℝ)•W₂-(4:ℝ)•(W₂*W₂)) := by
  rcases decompositions with ⟨h1,h2,h3⟩
  refine ⟨?_,?_,?_⟩ <;> intro x hx
  · rw [h1,qb_smul,qb_add,qb_smul]; have := qp P_compl x; have := f_block x hx; positivity
  · rw [h2,qb_smul,qb_add,qb_smul]; have := qp P_proj.2.2 x; have := f_block x hx; positivity
  · rw [h3,qb_smul,qb_add,qb_smul]; have := qp P_proj.2.2 x; have := f_block x hx; positivity
theorem first_norm : traceNorm (R*W₁)=1/12 := by
  have hp : (emb EqRoot).PosSemidef := by
    have ed : emb EqRoot=diagonal (fun i => if i=b then (1/12:ℂ) else 0) := by
      ext i j; by_cases hi:i=b <;> by_cases ij:i=j <;>
        simp [emb,RingHom.mapMatrix_apply,Matrix.map_apply,EqRoot,diagonal_apply,hi,ij,apply_ite] <;> split <;> norm_num
    rw [ed]
    apply PosSemidef.diagonal
    intro i
    change (0:ℂ)≤(if i=b then 1/12 else 0)
    split
    · rw [← show ((1/12:ℝ):ℂ)=1/12 by norm_num,Complex.nonneg_iff]
      norm_num
    · exact le_rfl
  have eg : (R*W₁)ᴴ*(R*W₁)=(emb EqRoot)^2 := by
    unfold R W₁
    rw [← map_mul,emb_transpose,← map_mul,exact_root.1,pow_two,map_mul]
  rw [traceNorm,eg,CFC.sqrt_sq _ hp.nonneg,tr,emb_trace,exact_root.2.1]
  norm_num

theorem first_weight : R.PosSemidef ∧ SchmidtLe 1 (R*R) ∧ pair W₁ (R*R)=0 := by
  obtain ⟨_,_,_,_,rr,_,_,_,_,_,_,_,_,_,_,_,hq,_⟩ := qdata
  have hR : R*R=R := (map_mul emb _ _).symm.trans (congrArg emb rr)
  have hp : R.PosSemidef := by
    have e : Rᴴ*R=R := by rw [herms.2.2.1.eq,hR]
    exact e ▸ posSemidef_conjTranspose_mul_self _
  let u : K→ℂ := fun p => if p=a then 1 else 0
  have he : R=proj u := by
    ext i j; by_cases hi:i=a <;> by_cases hj:j=a <;> by_cases ij:i=j <;>
      simp_all [R,emb,Rq,a,RingHom.mapMatrix_apply,Matrix.map_apply,proj,u,vecMulVec_apply]
  have hu : RankLe 1 u := by
    refine ⟨fun _ i => if i=0 then 1 else 0,fun _ j => if j=1 then 1 else 0,?_⟩
    intro i j; by_cases hi:i=0 <;> by_cases hj:j=1 <;> simp [u,a,hi,hj,Prod.ext_iff]
  refine ⟨hp,⟨1,fun _ => u,fun _ => hu,by simpa [hR] using he⟩,?_⟩
  unfold pair W₁ R
  rw [← map_mul,← map_mul,emb_trace,hq]; simp

theorem rankW₂ : W₂.rank ≤ 4 := by
  have hq := exact_root.2.2
  have e : W₂*P=W₂ := (map_mul emb _ _).symm.trans (congrArg emb hq)
  have ep : P=diagonal (fun i : K => if i.1.val<2 ∧ i.2.val<2 then (1:ℂ) else 0) := by
    ext i j; by_cases ij:i=j <;> by_cases hi:i.1.val<2 ∧ i.2.val<2 <;>
      simp [P,emb,Pq,RingHom.mapMatrix_apply,Matrix.map_apply,ij,apply_ite]
  have hp : P.rank=4 := by
    rw [ep,Matrix.rank_diagonal]
    simp only [ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not]
    decide +kernel
  exact e ▸ (rank_mul_le_right W₂ P).trans hp.le

/-- Despite its negative fourth elementary symmetric value, W₂ satisfies
the full claimed weighted trace-norm inequality, for every eligible weight. -/
theorem second_weight (S : Op 3 3) (hs : S.IsHermitian) (hsep : SchmidtLe 1 (S*S)) :
    (traceNorm (S*W₂))^2 ≤ 3*pair W₂ (S*S) := by
  have h := traceNorm_sq_le_rank_energy (S*W₂)
  have rk : (S*W₂).rank≤4 := (rank_mul_le_right S W₂).trans rankW₂
  have en := tr_nonneg (posSemidef_conjTranspose_mul_self (S*W₂))
  have bound := h.trans (mul_le_mul_of_nonneg_right (show (((S*W₂).rank:ℝ))≤4 by exact_mod_cast rk) en)
  have he : tr ((S*W₂)ᴴ*(S*W₂))=pair (W₂*W₂) (S*S) := by
    rw [conjTranspose_mul,herms.2.1.eq,hs.eq,Matrix.mul_assoc,← Matrix.mul_assoc S S W₂,trm,Matrix.mul_assoc]
    exact trm _ _
  have hp := block_pair blocks.2.2 hsep
  change 0≤tr (((3:ℝ)•W₂-(4:ℝ)•(W₂*W₂))*(S*S)) at hp
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,trd,trs,trs] at hp
  rw [he] at bound
  change _ ≤ 3*tr (W₂*(S*S))
  change _ ≤ 4*tr ((W₂*W₂)*(S*S)) at bound
  linarith

/-- Exact independence in both directions for Hermitian trace-one
one-block-positive operators. -/
theorem original_example :
    BlockPos 1 W₁ ∧ BlockPos 1 W₂ ∧ W₁.trace=1 ∧ W₂.trace=1 ∧
    InGamma herms.1.eigenvalues₀ univ 5 ∧
    R.PosSemidef ∧ SchmidtLe 1 (R*R) ∧ 3*pair W₁ (R*R)<(traceNorm (R*W₁))^2 ∧
    ¬ InGamma herms.2.1.eigenvalues₀ univ 5 ∧
    ∀ S : Op 3 3, S.PosSemidef → SchmidtLe 1 (S*S) → (traceNorm (S*W₂))^2≤3*pair W₂ (S*S) := by
  refine ⟨blocks.1,blocks.2.1,traces.1,traces.2,spectrum_test.1,first_weight.1,first_weight.2.1,?_,?_,?_⟩
  · rw [first_norm,first_weight.2.2]; norm_num
  · intro hg; have e := hg 4 (by decide); rw [spectrum_test.2] at e; norm_num at e
  · intro S hp; exact second_weight S hp.isHermitian
/-- Neither of the two independent necessary conditions forces two-block positivity. -/
theorem neither_two : ¬ BlockPos 2 W₁ ∧ ¬ BlockPos 2 W₂ := by
  constructor
  · intro h
    have hc := theorem13 (r:=1) (k:=2) (by decide) (by decide) (by decide) (by decide)
      herms.1 h traces.1 first_weight.1 first_weight.2.1
    rw [first_norm,first_weight.2.2] at hc
    norm_num at hc
  · intro h
    have hc := SN2.gamma_three_to_five (r:=4) herms.2.1
      (fun x hx => h x ((rank_two_iff x).mpr hx)) (by decide) (by decide)
    rw [spectrum_test.2] at hc
    norm_num at hc
end
end SN2.Ex14
