import SN2.GeneralDuality
import SN2.SpectralConsequences

/-! Corollary 11 at all orders, conditional precisely on the
witness-spectrum assertion of Theorem 6. No extra separation or basis premise. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace SN2.Weighted
variable {m n k s : ℕ}

def WitnessCone (k s m n : ℕ) : Prop :=
  ∀ {W : Op m n} (hw : W.IsHermitian), BlockPos k W → W.trace=1 →
    InGamma hw.eigenvalues₀ univ s

theorem absolute_from_cone (hk : 1≤k) (g : WitnessCone k s m n) {R : Op m n}
    (hr : R.PosSemidef) (h : GammaDual s hr.isHermitian.eigenvalues₀) :
    ∀ U ∈ unitaryGroup (Space m n) ℂ, SchmidtLe k (U*R*Uᴴ) := by
  intro U hU
  have hR := hr.mul_mul_conjTranspose_same U
  apply duality hk hR
  intro W hw hb ht
  have hg := g hw hb ht
  have hd := h (hw.eigenvalues₀ ∘ Fin.revPerm) (hg.reindex Fin.revPerm)
  let x := fun i => eigVec hw (Fin.rev i)
  let y := fun i => U *ᵥ eigVec hr.isHermitian i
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
      proj (y i) = U*proj (eigVec hr.isHermitian i)*Uᴴ := by
    rw [proj,proj,mul_vecMulVec,vecMulVec_mul,← star_mulVec]
  have sy : ∑ i, proj (y i) = 1 := by
    simp_rw [hproj,← Matrix.sum_mul,← Matrix.mul_sum,resolution,Matrix.mul_one]
    exact mem_unitaryGroup_iff.mp hU
  have ey : ∑ i, hr.isHermitian.eigenvalues₀ i • proj (y i) = U*R*Uᴴ := by
    conv_rhs => rw [spectral_sum hr.isHermitian]
    rw [Matrix.mul_sum,Matrix.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [hproj,Matrix.mul_smul,Matrix.smul_mul]
  have hh := pair_floor hu hr.isHermitian.eigenvalues₀_antitone (x:=x) (y:=y) hx hy sx sy
  rw [ex,ey] at hh
  exact hd.trans hh


/-- The precise cone order in Corollary 11. -/
theorem cor11 (hk : 1≤k)
    (g : WitnessCone k ((k+2).choose 2-1) m n) {R : Op m n} (hr : R.PosSemidef)
    (h : GammaDual ((k+2).choose 2-1) hr.isHermitian.eigenvalues₀) :
    ∀ U ∈ unitaryGroup (Space m n) ℂ, SchmidtLe k (U*R*Uᴴ) :=
  absolute_from_cone hk g hr h

end SN2.Weighted
