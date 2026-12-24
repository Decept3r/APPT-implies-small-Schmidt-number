import SN2.Foundation
import SN2.Polar

/-! Adapted from OppositeTrace and RowMoments in APPT-A2-pair-cap-replay.zip
and RankTwoSpread in APPT-verified-kernels-replay.zip. -/
open Matrix SN2.Polar
open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate
namespace SN2
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {J : Type*} [Fintype J] [DecidableEq J]
theorem diag_expand (N : Mat J) (a : J → ℂ) :
    N*Matrix.diagonal a*Nᴴ=∑ k, a k • proj (N.col k) := by
  ext p q
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.diagonal_apply,
    Matrix.smul_apply,smul_eq_mul,proj,vecMulVec_apply, Pi.star_apply,Matrix.col_apply,
    Matrix.conjTranspose_apply,Complex.star_def]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [DecidableEq J] in
theorem unit_expand (N : Mat J) : N*Nᴴ=∑ k, proj (N.col k) := by
  ext p q
  simp only [Matrix.mul_apply,Matrix.sum_apply,proj,vecMulVec_apply, Pi.star_apply,
    Matrix.col_apply,Matrix.conjTranspose_apply,Complex.star_def]

omit [DecidableEq J] in
theorem pairing_sum (W : Mat J) {ι : Type*} [Fintype ι] (X : ι → Mat J) :
    pair W (∑ i, X i) = ∑ i, pair W (X i) := by
  simp [pair, Matrix.mul_sum, trace_sum]

theorem prices {n : ℕ} {u v : Fin n → ℝ} (hu : Monotone u) (hv : Antitone v) :
    ∃ s : Fin n → ℝ, ∀ i j, s j-s i ≤ u i*(v j-v i) := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨0,?_⟩
      intro i j
      rw [show i=j from by omega]
      simp
    | succ m =>
      obtain ⟨s,hs⟩ := ih (u:=fun i => u i.succ) (v:=fun i => v i.succ)
        (fun _ _ h => hu (Nat.succ_le_succ h)) (fun _ _ h => hv (Nat.succ_le_succ h))
      let k := (0 : Fin (m+1)).succ
      let a := s 0-u 0*(v k-v 0)
      refine ⟨Fin.cons (α:=fun _ => ℝ) a s,?_⟩
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero,Fin.cons_succ]
      · simp
      · rename_i j
        have hj := hs 0 j
        have ht := mul_le_mul_of_nonpos_right (hu (show 0 ≤ k from Nat.zero_le _))
          (sub_nonpos.mpr (hv (show k ≤ j.succ from Nat.succ_le_succ (Nat.zero_le _))))
        unfold a k at *
        linarith only [hj,ht]
      · rename_i i
        have hi := hs i 0
        have ht := mul_le_mul_of_nonneg_right (hu (show 0 ≤ i.succ from Nat.zero_le _))
          (sub_nonneg.mpr (hv (show 0 ≤ k from Nat.zero_le _)))
        unfold a k at *
        linarith only [hi,ht]
      exact hs _ _

theorem rearrange {n : ℕ} {u v : Fin n → ℝ} (hu : Monotone u) (hv : Antitone v)
    {w : Fin n → Fin n → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hr : ∀ i, ∑ j, w i j=1) (hc : ∀ j, ∑ i, w i j=1) :
    ∑ i, u i*v i ≤ ∑ i, ∑ j, u i*v j*w i j := by
  obtain ⟨s,hs⟩ := prices hu hv
  have ht : ∑ i, ∑ j, ((u i*v i-s i)*w i j+s j*w i j)=∑ i, u i*v i := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,hr,mul_one,Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f:=fun i j => s j*w i j)]
    simp only [← Finset.mul_sum,hc,mul_one,sub_add_cancel]
  rw [← ht]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hs i j]) (hw i j)

variable {K : Type*} [Fintype K] [DecidableEq K] {M W : Matrix K K ℂ}


def eigVec (h : M.IsHermitian) (i : Fin (Fintype.card K)) : K → ℂ :=
  ⇑(h.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _ ) i))

theorem eigVec_dot (h : M.IsHermitian) (i j : Fin (Fintype.card K)) :
    star (eigVec h i) ⬝ᵥ eigVec h j = if i=j then (1:ℂ) else 0 := by
  let E : Fin (Fintype.card K) ≃ K := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he := orthonormal_iff_ite.mp h.eigenvectorBasis.orthonormal (E i) (E j)
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at he
  simp only [Equiv.apply_eq_iff_eq] at he
  exact he

theorem spectral_sum (h : M.IsHermitian) :
    M = ∑ i, h.eigenvalues₀ i • proj (eigVec h i) := by
  let e : Fin (Fintype.card K) ≃ K := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hm := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,diag_expand] at hm
  apply hm.trans
  symm
  apply Fintype.sum_equiv e
  intro i
  have he : h.eigenvalues (e i) = h.eigenvalues₀ i := by
    change h.eigenvalues₀ (e.symm (e i)) = _
    rw [e.symm_apply_apply]
  rw [Function.comp_apply,he]
  ext p q
  simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  rfl

theorem resolution (h : M.IsHermitian) :
    ∑ i, proj (eigVec h i) = 1 := by
  let e : Fin (Fintype.card K) ≃ K := Fintype.equivOfCardEq (Fintype.card_fin _)
  let U : Matrix K K ℂ := h.eigenvectorUnitary
  have hu : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property
  rw [unit_expand] at hu
  apply Eq.trans _ hu
  apply Fintype.sum_equiv e
  intro i
  rfl

omit [DecidableEq K] in
theorem pair_comm (X Y : Matrix K K ℂ) : pair X Y=pair Y X := by
  rw [pair,pair,Matrix.trace_mul_comm]

theorem unit_ket_pair {x : K → ℂ} (h : star x ⬝ᵥ x=1) :
    pair (proj x) 1=1 := by
  rw [pair_comm, pair_proj,quad, Matrix.one_mulVec,h,Complex.one_re]

theorem trace_eigen (h : M.IsHermitian) : M.trace.re=∑ i, h.eigenvalues₀ i := by
  have hw : pair 1 M=M.trace.re := by simp [pair]
  rw [← hw]
  have hs := congrArg (pair 1) (spectral_sum h)
  rw [pairing_sum] at hs
  apply hs.trans
  apply Finset.sum_congr rfl
  intro i _
  rw [pair_smul_right, pair_comm, unit_ket_pair (by rw [eigVec_dot,ite_eq_left rfl]),mul_one]

omit [DecidableEq K] in
theorem pair_sum {T : Type*} [Fintype T] (v : T → ℝ) (X : T → Matrix K K ℂ)
    (Y : Matrix K K ℂ) :
    pair (∑ i, v i • X i) Y=∑ i, v i*pair (X i) Y := by
  rw [pair_comm,pairing_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pair_smul_right,pair_comm]

theorem pair_floor {n : ℕ} {u v : Fin n → ℝ} (hu : Monotone u) (hv : Antitone v)
    {x y : Fin n → K → ℂ}
    (hx : ∀ i, star (x i) ⬝ᵥ x i=1) (hy : ∀ j, star (y j) ⬝ᵥ y j=1)
    (sx : ∑ i, proj (x i)=1) (sy : ∑ j, proj (y j)=1) :
    ∑ i, u i*v i ≤ pair (∑ i, u i • proj (x i)) (∑ j, v j • proj (y j)) := by
  let w := fun i j => pair (proj (x i)) (proj (y j))
  have hw (i j) : 0 ≤ w i j := trace_product (posSemidef_vecMulVec_self_star _) (posSemidef_vecMulVec_self_star _)
  have hr (i) : ∑ j, w i j=1 := by
    unfold w
    rw [← pairing_sum,sy,unit_ket_pair (hx i)]
  have hc (j) : ∑ i, w i j=1 := by
    unfold w
    simp_rw [pair_comm _ (proj (y j))]
    rw [← pairing_sum,sx,unit_ket_pair (hy j)]
  apply (rearrange hu hv hw hr hc).trans_eq
  rw [pair_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pairing_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pair_smul_right,mul_assoc]

theorem opposite (hw : W.IsHermitian) (hm : M.IsHermitian) :
    ∑ i, hw.eigenvalues₀ i.rev * hm.eigenvalues₀ i ≤ pair W M := by
  let x := fun i => eigVec hw (Fin.rev i)
  have sx : ∑ i, proj (x i)=1 := by
    exact (Fintype.sum_equiv Fin.revPerm _ (fun i => proj (eigVec hw i))
      (fun i => rfl)).trans (resolution hw)
  have hu : Monotone (fun i => hw.eigenvalues₀ (Fin.rev i)) :=
    fun _ _ h => hw.eigenvalues₀_antitone (Fin.rev_le_rev.mpr h)
  have he : ∑ i, hw.eigenvalues₀ (Fin.rev i) • proj (x i) = W := by
    exact (Fintype.sum_equiv Fin.revPerm _ (fun i => hw.eigenvalues₀ i • proj (eigVec hw i))
      (fun i => rfl)).trans (spectral_sum hw).symm
  have ht := pair_floor hu hm.eigenvalues₀_antitone (x:=x) (y:=eigVec hm)
    (by intro i; simp [x,eigVec_dot]) (by intro i; simp [eigVec_dot]) sx (resolution hm)
  exact ht.trans_eq (congrArg₂ pair he (spectral_sum hm).symm)

end
end SN2
