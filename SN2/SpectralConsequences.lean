import SN2.Corollaries
import SN2.SlotCounts

/-! Section 2.2/2.3: weighted clipped-spectrum comparison and the dual
Gårding-cone test. Theorem 6's higher-order input remains explicit. -/
open Finset Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Fill the cheapest slots first. The full mass lower bound pays the
selected inexpensive subset, even when the individual prices tie. -/
theorem clipped_weighted {x w : ι → ℝ} {a b : ℝ}
    (hx : ∀ i, 0 ≤ x i) (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i)
    (S : Finset ι) (hcheap : ∀ i ∈ S, w i ≤ b)
    (hdear : ∀ i ∉ S, b ≤ w i) (hb : 0 ≤ b)
    (h : (S.card:ℝ)*a ≤ ∑ i, min (x i) a) :
    a*∑ i ∈ S, w i ≤ ∑ i, w i*x i := by
  let c (i : ι) := min (x i) a
  have hc (i : ι) : 0 ≤ c i := le_min (hx i) ha
  have hca (i : ι) : c i ≤ a := min_le_right _ _
  have hcx (i : ι) : c i ≤ x i := min_le_left _ _
  have hsplit : ∑ i, c i = (∑ i ∈ S, c i) + ∑ i ∈ Sᶜ, c i := by
    exact (sum_add_sum_compl S c).symm
  have hmass : ∑ i ∈ S, (a-c i) ≤ ∑ i ∈ Sᶜ, c i := by
    change (S.card:ℝ)*a ≤ ∑ i, c i at h
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith only [h,hsplit]
  have h0 : ∑ i ∈ S, w i*(a-c i) ≤ ∑ i ∈ Sᶜ, w i*c i := by
    calc
      _ ≤ ∑ i ∈ S, b*(a-c i) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hcheap i hi) (sub_nonneg.mpr (hca i))
      _ = b*(∑ i ∈ S, (a-c i)) := by rw [mul_sum]
      _ ≤ b*(∑ i ∈ Sᶜ, c i) := mul_le_mul_of_nonneg_left hmass hb
      _ = ∑ i ∈ Sᶜ, b*c i := by rw [mul_sum]
      _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (hdear i (mem_compl.mp hi)) (hc i)
  calc
    _ ≤ ∑ i, w i*c i := by
      rw [mul_sum,← sum_add_sum_compl S (fun i => w i*c i)]
      simp_rw [mul_sub] at h0
      rw [sum_sub_distrib] at h0
      simpa only [mul_comm a] using sub_le_iff_le_add'.mp h0
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcx i) (hw i)

/-- The scalar implication used for Corollary 10. The clipped-spectrum
bound from Corollary 9 supplies hmass. -/
theorem cor10_scalar {x w : ι → ℝ} {a b top : ℝ}
    (hx : ∀ i, 0 ≤ x i) (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i)
    (S : Finset ι) (hcheap : ∀ i ∈ S, w i ≤ b)
    (hdear : ∀ i ∉ S, b ≤ w i) (hb : 0 ≤ b)
    (hmass : (S.card:ℝ)*a ≤ ∑ i, min (x i) a)
    (htop : top ≤ ∑ i ∈ S, w i) :
    0 ≤ -a*top+∑ i, w i*x i := by
  have h := clipped_weighted hx ha hw S hcheap hdear hb hmass
  linarith only [h,mul_le_mul_of_nonneg_left htop ha]

/-- Dual Gårding-cone membership for an actual finite spectral list. -/
def GammaDual (s : ℕ) (a : ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, InGamma x univ s → 0 ≤ ∑ i, x i*a i

theorem InGamma.reindex {x : ι → ℝ} {s : ℕ} (h : InGamma x univ s)
    (f : ι ≃ ι) : InGamma (x ∘ f) univ s := by
  intro j hj
  change 0 ≤ elem (x ∘ f.toEmbedding) univ j
  rw [← elem_map f.toEmbedding, map_univ_equiv]
  exact h j hj

variable {m n : ℕ}

/-- The k=2 case of Corollary 11, conditional on the higher-order witness
cone theorem. The result certifies finite Schmidt-two decomposition,
not merely nonnegative pairing against selected witnesses. -/
theorem cor11_SN2 (g : OrderFiveInput) (hm : 4 ≤ m) (hn : m ≤ n)
    {R : Op m n} (hr : R.PosSemidef)
    (h : GammaDual 5 hr.isHermitian.eigenvalues₀) : SchmidtLeTwo R := by
  apply duality hr
  intro W hw hb ht
  by_cases hp : W.PosSemidef
  · exact Polar.trace_product hp hr
  have hg : InGamma hw.eigenvalues₀ univ 5 := by
    intro j hj
    by_cases hsmall : j ≤ 2
    · exact gamma_two hw hb.product j hsmall
    · exact g hm hn hw hb ht hp j (by omega) hj
  have hd := h (hw.eigenvalues₀ ∘ Fin.revPerm) (hg.reindex Fin.revPerm)
  exact hd.trans (opposite hw hr.isHermitian)


/-- Corollary 11 for k=2 and all global unitary orientations.
The spectral cone membership is supplied for the original state. -/
theorem cor11_absolute_SN2 (g : OrderFiveInput) (hm : 4 ≤ m) (hn : m ≤ n)
    {R : Op m n} (hr : R.PosSemidef)
    (h : GammaDual 5 hr.isHermitian.eigenvalues₀) :
    ∀ U ∈ unitaryGroup (Space m n) ℂ, SchmidtLeTwo (U*R*Uᴴ) := by
  intro U hU
  have hR := hr.mul_mul_conjTranspose_same U
  apply duality hR
  intro W hw hb ht
  by_cases hp : W.PosSemidef
  · exact Polar.trace_product hp hR
  have hg : InGamma hw.eigenvalues₀ univ 5 := by
    intro j hj
    by_cases hsmall : j ≤ 2
    · exact gamma_two hw hb.product j hsmall
    · exact g hm hn hw hb ht hp j (by omega) hj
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

end SN2
