import SN2.Cor10Pencil
import SN2.GeneralSpectralCone
import SN2.PurityBound
import Mathlib.Order.Interval.Finset.Fin

/-! Section 2.2: square next-to-full absolute Schmidt number from the
largest eigenvalue versus the sum of the p smallest. The all-order theorem
uses only the specified witness-cone bound, not any separate inertia law. -/
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2.Weighted
variable {n : ℕ}

private theorem elem_congr_on {ι : Type} [Fintype ι] [DecidableEq ι]
    {f g : ι → ℝ} {s : Finset ι} (h : ∀ i∈s, f i=g i) (q : ℕ) :
    elem f s q = elem g s q := by
  exact sum_congr rfl (fun t ht => prod_congr rfl (fun i hi => h i ((mem_powersetCard.mp ht).1 hi)))

/-- One negative coordinate contributes the entire adverse score. All
other coordinates, including genuine zeroes, are priced without reordering. -/
theorem one_loss_budget {d : ℕ} {μ w : Fin d → ℝ} {k cut : Fin d}
    (hp : 0<cut.val) (hk : μ k < 0) (hn : ∀ i, i≠k → 0≤μ i)
    (hg : InGamma μ univ cut.val) (hw : ∀ i, 0 ≤ w i) (hm : Monotone w)
    (hpay : w k ≤ ∑ i ∈ Iio cut, w i) : 0 ≤ ∑ i, w i * μ i := by
  let x (i : Fin d) := if i=k then (0:ℝ) else μ i
  let a := -μ k
  have ha : 0<a := neg_pos.mpr hk
  have hx i : 0≤x i := by
    by_cases h:i=k
    · simp [x,h]
    · simpa [x,h] using hn i h
  have he (q : ℕ) : elem x (univ.erase k) q = elem μ (univ.erase k) q :=
    elem_congr_on (fun i hi => ite_eq_right (mem_erase.mp hi).1) q
  have he' (q : ℕ) : elem x univ q = elem x (univ.erase k) q := by
    cases q with
    | zero => simp
    | succ q => rw [elem_step (mem_univ k) x q]; simp [x]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hmass := cor9_clipped hx ha j (by
    intro r hr
    rw [he' r,he' (r+1),he r,he (r+1)]
    have h := hg (r+1) (by omega)
    rw [elem_step (mem_univ k) μ r] at h
    dsimp [a]; linarith)
  have hcut : ((Iio cut).card:ℝ)*a ≤ ∑ i, min (x i) a := by
    rw [Fin.card_Iio, hj]; exact_mod_cast hmass
  have pay := cor10_scalar hx ha.le hw (Iio cut) (fun i hi => hm (mem_Iio.mp hi).le)
    (fun i hi => hm (le_of_not_gt (fun h => hi (mem_Iio.mpr h)))) (hw cut) hcut hpay
  have hs : (∑ i, w i * μ i) = -a*w k + ∑ i, w i*x i := by
    rw [← add_sum_erase univ _ (mem_univ k), ← add_sum_erase univ (fun i => w i*x i) (mem_univ k)]
    simp only [x,ite_eq_left rfl,mul_zero,zero_add,a,neg_neg]
    rw [mul_comm (μ k) (w k)]
    congr 1
    exact sum_congr rfl (fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1])
  rwa [hs]

/-- Native opposite-order pairing on an explicitly rotated density matrix. -/
theorem opposite_rotated {m n : ℕ} {R W : Op m n} (hw : W.IsHermitian) (hr : R.IsHermitian)
    {U : Op m n} (hU : U ∈ unitaryGroup (Space m n) ℂ) :
    ∑ i, hw.eigenvalues₀ i.rev * hr.eigenvalues₀ i ≤ pair W (U*R*Uᴴ) := by
  let x := fun i => eigVec hw (Fin.rev i)
  let y := fun i => U *ᵥ eigVec hr i
  have hx : ∀ i, star (x i) ⬝ᵥ x i = 1 := by
    intro i; simp [x,eigVec_dot]
  have hy (i : Index (Space m n)) : star (y i) ⬝ᵥ y i = 1 := by
    unfold y
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      show Uᴴ*U = 1 by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU,one_mulVec,eigVec_dot]
    simp
  have sx : ∑ i, proj (x i)=1 := by
    exact (Fintype.sum_equiv Fin.revPerm _ (fun i => proj (eigVec hw i))
      (fun i => rfl)).trans (resolution hw)
  have hu : Monotone (fun i => hw.eigenvalues₀ (Fin.rev i)) :=
    fun _ _ h => hw.eigenvalues₀_antitone (Fin.rev_le_rev.mpr h)
  have ex : ∑ i, hw.eigenvalues₀ (Fin.rev i) • proj (x i) = W := by
    exact (Fintype.sum_equiv Fin.revPerm _ (fun i => hw.eigenvalues₀ i • proj (eigVec hw i))
      (fun i => rfl)).trans (spectral_sum hw).symm
  have hproj (i : Index (Space m n)) :
      proj (y i) = U*proj (eigVec hr i)*Uᴴ := by
    rw [proj,proj,mul_vecMulVec,vecMulVec_mul,← star_mulVec]
  have sy : ∑ i, proj (y i) = 1 := by
    simp_rw [hproj,← Matrix.sum_mul,← Matrix.mul_sum,resolution,Matrix.mul_one]
    exact mem_unitaryGroup_iff.mp hU
  have ey : ∑ i, hr.eigenvalues₀ i • proj (y i) = U*R*Uᴴ := by
    conv_rhs => rw [spectral_sum hr]
    rw [Matrix.mul_sum,Matrix.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [hproj,Matrix.mul_smul,Matrix.smul_mul]
  have hh := pair_floor hu hr.eigenvalues₀_antitone (x:=x) (y:=y) hx hy sx sy
  rw [ex,ey] at hh
  exact hh

theorem cor10_of_witnessCone {R : Op n n} (hn : 2≤n) (hR : R.PosSemidef)
    (cut : Index (Space n n)) (hnp : 0<cut.val) (gc : WitnessCone (n-1) cut.val n n)
    (htop : ∀ j, hR.isHermitian.eigenvalues₀ j ≤
      ∑ i ∈ Iio cut, hR.isHermitian.eigenvalues₀ i.rev) :
    ∀ U ∈ unitaryGroup (Space n n) ℂ, SchmidtLe (n-1) (U*R*Uᴴ) := by
  intro U hU
  apply duality (by omega : 1 ≤ n-1) (hR.mul_mul_conjTranspose_same U)
  intro W hW hb htr
  by_cases hd : ∀ i, 0 ≤ hW.eigenvalues₀ i
  · exact (sum_nonneg (fun i _ => mul_nonneg (hd _) (native_eigenvalues₀_nonneg hR _))).trans
      (opposite_rotated hW hR.isHermitian hU)
  push Not at hd
  obtain ⟨k,hk⟩ := hd
  have hx (i : Index (Space n n)) (hi : i≠k) : 0≤hW.eigenvalues₀ i :=
    le_of_not_gt (fun h => hi (one_negative_eigen (by omega) hW hb h hk))
  have hm : Monotone (fun i : Index (Space n n) => hR.isHermitian.eigenvalues₀ i.rev) :=
    fun _ _ h => hR.isHermitian.eigenvalues₀_antitone (Fin.rev_le_rev.mpr h)
  have h := one_loss_budget hnp hk hx (gc hW hb htr) (fun i => native_eigenvalues₀_nonneg hR i.rev) hm (htop k.rev)
  have h' := Fintype.sum_equiv Fin.revPerm
    (fun i => hR.isHermitian.eigenvalues₀ i.rev * hW.eigenvalues₀ i)
    (fun i => hW.eigenvalues₀ i.rev * hR.isHermitian.eigenvalues₀ i)
    (fun i => by simp [mul_comm])
  exact (h.trans_eq h').trans (opposite_rotated hW hR.isHermitian hU)

/-- The literal p = binomial(n+1,2)-1 cutoff; first p indices after reversing
the descending spectrum are exactly the p smallest eigenvalues. -/
def cor10cut (hn : 2≤n) : Index (Space n n) := ⟨(n+1).choose 2-1,by
  simp only [Space,Fintype.card_prod,Fintype.card_fin]
  have hz : (n+1).choose 2 ≤ n*n := by
    rw [Nat.choose_two_right,show n+1-1=n by omega]
    apply Nat.div_le_of_le_mul
    nlinarith
  have H := Nat.choose_le_choose 2 (show 3≤n+1 by omega)
  norm_num at H
  omega⟩

def cor10Condition {R : Op n n} (hn : 2≤n) (hR : R.PosSemidef) : Prop :=
  hR.isHermitian.eigenvalues₀ ⟨0,by simp [Space]; omega⟩ ≤
  ∑ i ∈ Iio (cor10cut hn), hR.isHermitian.eigenvalues₀ i.rev

theorem cor10 (hn : 2≤n) {R : Op n n} (hR : R.PosSemidef)
    (gc : WitnessCone (n-1) ((n+1).choose 2-1) n n) (ht : cor10Condition hn hR) :
    ∀ U ∈ unitaryGroup (Space n n) ℂ, SchmidtLe (n-1) (U*R*Uᴴ) := by
  apply cor10_of_witnessCone hn hR (cor10cut hn) _ gc
  · intro j
    exact (hR.isHermitian.eigenvalues₀_antitone (show (⟨0,_⟩ : Index (Space n n))≤j from Nat.zero_le _)).trans ht
  · have H := Nat.choose_le_choose 2 (show 3≤n+1 by omega)
    change 0 < (n+1).choose 2-1
    norm_num at H
    omega

theorem cor10_two {R : Op 2 2} (hR : R.PosSemidef) (ht : cor10Condition le_rfl hR) :
    ∀ U ∈ unitaryGroup (Space 2 2) ℂ, SchmidtLe 1 (U*R*Uᴴ) :=
  cor10 le_rfl hR witnessCone_one ht

theorem cor10_three {R : Op 3 3} (hR : R.PosSemidef) (ht : cor10Condition (by decide) hR) :
    ∀ U ∈ unitaryGroup (Space 3 3) ℂ, SchmidtLe 2 (U*R*Uᴴ) :=
  cor10 (by decide) hR witnessCone_two ht

end SN2.Weighted
#print axioms SN2.Weighted.cor10
#print axioms SN2.Weighted.cor10_three
