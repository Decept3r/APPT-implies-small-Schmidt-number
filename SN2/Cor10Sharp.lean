import SN2.Cor10Application
import SN2.SharpPerturbation

/-! Sharpness of the actual smallest-eigenvalue count in Corollary 10.
The triangular-support perturbation for Theorem 12 also gives a counterexample
to raising p by one, without any external optimality assertion. The key
point is that a sufficiently small perturbation stays *operator*-capped. -/
open Matrix Finset SN2.Polar
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2.Weighted
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

private theorem proj_compl {P : Matrix I I ℂ} (h : P.IsHermitian) (e : P*P=P) :
    (1-P).PosSemidef := by
  have hh := posSemidef_conjTranspose_mul_self (1-P)
  rw [conjTranspose_sub,conjTranspose_one,h.eq,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,e,sub_self,sub_zero] at hh
  exact hh

private theorem mix_cap {F T D : Finset I} (ht : T.Nonempty) (hd : Disjoint F T)
    (hD : D.Nonempty) (t : ℝ) (h0 : 0≤t) (h1 : t≤1) :
    ((((1-t)*((F.card:ℝ)+1)⁻¹+t) • (1 : Matrix I I ℂ))-mixedFace F T D t).PosSemidef := by
  have hh := (proj_compl (faceProj_pos F T).isHermitian (faceProj_idempotent ht hd)).smul
    (mul_nonneg (sub_nonneg.mpr h1) (by positivity : 0≤((F.card:ℝ)+1)⁻¹))
  have ha := (proj_compl (flat_pos D).isHermitian (flat_idempotent D hD)).smul h0
  convert hh.add ha using 1
  simp only [mixedFace,normalizedFace,add_smul,smul_sub,smul_smul]
  abel

private theorem eig_cap {M : Op n n} (hM : M.IsHermitian) {c : ℝ}
    (hc : (c • (1 : Op n n)-M).PosSemidef) (j : Index (Space n n)) :
    hM.eigenvalues₀ j≤c := by
  let x := eigVec hM j
  have hu : star x ⬝ᵥ x=1 := by simp [x,eigVec_dot]
  have h := (Complex.nonneg_iff.mp (hc.dotProduct_mulVec_nonneg x)).1
  have he : M *ᵥ x=(hM.eigenvalues₀ j : ℂ) • x := eigVec_eigen hM j
  rw [sub_mulVec,smul_mulVec,one_mulVec,he,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,hu] at h
  simpa [Complex.real_smul,sub_nonneg] using h

/-- Every set of at least p+1 spectral slots covers even the largest
eigenvalue, but the normalized state fails Schmidt≤n−1 in its native
orientation. Thus no larger count can replace p. -/
theorem cor10_sharp (hn : 2≤n) :
    ∃ (R : Op n n) (hR : R.PosSemidef), R.trace=1 ∧ ¬SchmidtLe (n-1) R ∧
      ∀ (j : Index (Space n n)) (L : Finset (Index (Space n n))),
        (n+1).choose 2 ≤ L.card →
        hR.isHermitian.eigenvalues₀ j ≤ ∑ i ∈ L, hR.isHermitian.eigenvalues₀ i := by
  obtain ⟨k,hk⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  subst n
  let a : Fin (k+2) ↪ Fin (k+2) := Function.Embedding.refl _
  let F := freeSlots a a
  let T := tailSlots a a
  let D := diagSlots a a
  let f : ℝ := F.card
  let t : ℝ := ((f+2)^2)⁻¹
  have hf : 0≤f := by dsimp [f]; positivity
  have ht : 0<t := by dsimp [t]; positivity
  have h1 : t≤1 := by
    dsimp [t]
    apply (inv_le_one₀ (by positivity)).mpr
    nlinarith [sq_nonneg f]
  let R := mixedFace F T D t
  have hR := mix_pos F T D (t:=t) ht.le h1
  have htr := mix_trace F T D (tail_nonempty a a) (diag_nonempty a a) t
  refine ⟨R,hR,htr,?_,?_⟩
  · intro hs
    have h' : k+2-1=k+1 := by omega
    rw [h'] at hs
    have hz := eq11 hs (mixed_range a a t)
    change mixedFace (freeSlots a a) (tailSlots a a) (diagSlots a a) t (a 0,a 0) (a 1,a 1)=0 at hz
    rw [mixed_offdiag] at hz
    have htt : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
    have hdd : ((diagSlots a a).card:ℂ)≠0 := by exact_mod_cast (diag_nonempty a a).card_pos.ne'
    exact (mul_ne_zero htt (inv_ne_zero hdd)) hz
  · intro j L hL
    let c := (1-t)*(f+1)⁻¹+t
    have hc : 0≤c := add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (by positivity)) ht.le
    have cap : (c • (1:Op (k+2) (k+2))-R).PosSemidef :=
      mix_cap (tail_nonempty a a) (free_disjoint_tail a a) (diag_nonempty a a) t ht.le h1
    have spectral i := eig_cap hR.isHermitian cap i
    have budget : f*c≤1 := by
      dsimp [c,t]
      field_simp [show f+2≠0 by linarith,show f+1≠0 by linarith]
      nlinarith [sq_nonneg f]
    have hvalid : (k+3).choose 2 ≤ (k+2)*(k+2) := by
      rw [Nat.choose_two_right,show k+3-1=k+2 by omega]
      apply Nat.div_le_of_le_mul
      nlinarith
    have hx := free_card a a
    change F.card+1=(k+2)*(k+2)-((k+3).choose 2-1)+1 at hx
    change (k+3).choose 2 ≤ L.card at hL
    have hnz : 0<(k+3).choose 2 := Nat.choose_pos (by omega)
    have eL : Lᶜ.card+1≤F.card := by
      rw [card_compl]
      simp only [Index,Space,Fintype.card_fin,Fintype.card_prod]
      omega
    have cash := mul_le_mul_of_nonneg_right (show ((Lᶜ.card:ℝ)+1) ≤ f by dsimp [f]; exact_mod_cast eL) hc
    have tr1 : ∑ i, hR.isHermitian.eigenvalues₀ i=1 := by rw [← trace_eigen hR.isHermitian,htr,Complex.one_re]
    have hcompl := sum_le_sum (s:=Lᶜ) (fun i _ => spectral i)
    rw [sum_const,nsmul_eq_mul] at hcompl
    have hs := sum_add_sum_compl L hR.isHermitian.eigenvalues₀
    linarith only [cash,budget,spectral j,tr1,hs,hcompl]

end SN2.Weighted
#print axioms SN2.Weighted.cor10_sharp
