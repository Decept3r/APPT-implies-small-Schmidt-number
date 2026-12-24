import SN2.Opposite
import Mathlib.Analysis.Convex.Birkhoff

/-! Spectral lifting of an arbitrary permutation-invariant convex set.
The change-of-basis matrix here consists of overlaps of the actual eigenprojectors;
Birkhoff's theorem is applied only to that physical overlap matrix. -/
open Matrix
open scoped Matrix MatrixOrder ComplexOrder
noncomputable section
namespace SN2.SpectralConvex

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

theorem doublyStochastic_image {C : Set (J → ℝ)} (hc : Convex ℝ C)
    (hs : ∀ x ∈ C, ∀ σ : Equiv.Perm J, x ∘ σ ∈ C)
    {D : Matrix J J ℝ} (hd : D ∈ doublyStochastic ℝ J) {x : J → ℝ} (hx : x ∈ C) :
    D *ᵥ x ∈ C := by
  rw [show D ∈ doublyStochastic ℝ J ↔ D ∈ (doublyStochastic ℝ J : Set (Matrix J J ℝ)) by rfl,
    doublyStochastic_eq_convexHull_permMatrix] at hd
  apply convexHull_min (s := {σ.permMatrix ℝ | σ : Equiv.Perm J})
    (t := {M : Matrix J J ℝ | M *ᵥ x ∈ C}) ?_ ?_ hd
  · rintro _ ⟨σ, rfl⟩
    simpa only [Set.mem_ofPred_eq, Matrix.permMatrix_mulVec] using hs x hx σ
  · intro A hA B hB a b ha hb hab
    change (a • A + b • B) *ᵥ x ∈ C
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    exact hc hA hB ha hb hab

theorem frame_image {C : Set (Fin (Fintype.card I) → ℝ)} (hc : Convex ℝ C)
    (hs : ∀ x ∈ C, ∀ σ : Equiv.Perm (Fin (Fintype.card I)), x ∘ σ ∈ C)
    {A : Matrix I I ℂ} (hA : A.IsHermitian) (h : hA.eigenvalues₀ ∈ C)
    (v : Fin (Fintype.card I) → I → ℂ) (hv : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (hv1 : ∑ i, proj (v i) = 1) :
    (fun i => pair (proj (v i)) A) ∈ C := by
  let D : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℝ :=
    fun i j => pair (proj (v i)) (proj (eigVec hA j))
  have hD : D ∈ doublyStochastic ℝ (Fin (Fintype.card I)) := by
    apply mem_doublyStochastic_iff_sum.mpr
    refine ⟨fun i j => Polar.trace_product (posSemidef_vecMulVec_self_star _)
      (posSemidef_vecMulVec_self_star _), ?_, ?_⟩
    · intro i
      change ∑ j, pair (proj (v i)) (proj (eigVec hA j)) = 1
      rw [← pairing_sum, resolution hA, unit_ket_pair (hv i)]
    · intro j
      change ∑ i, pair (proj (v i)) (proj (eigVec hA j)) = 1
      simp_rw [pair_comm _ (proj (eigVec hA j))]
      rw [← pairing_sum, hv1, unit_ket_pair (by simp [eigVec_dot])]
  have he : (fun i => pair (proj (v i)) A) = D *ᵥ hA.eigenvalues₀ := by
    funext i
    conv_lhs => rw [spectral_sum hA]
    simp only [pairing_sum, pair_smul_right, Matrix.mulVec, dotProduct, D]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  rw [he]
  exact doublyStochastic_image hc hs hD h

/-- Convexity of the set of Hermitian matrices with sorted spectral list in C. -/
theorem lift_sorted {C : Set (Fin (Fintype.card I) → ℝ)} (hc : Convex ℝ C)
    (hs : ∀ x ∈ C, ∀ σ : Equiv.Perm (Fin (Fintype.card I)), x ∘ σ ∈ C) :
    Convex ℝ {M : Matrix I I ℂ | ∃ h : M.IsHermitian, h.eigenvalues₀ ∈ C} := by
  rintro A ⟨hA,hAc⟩ B ⟨hB,hBc⟩ a b ha hb hab
  have hM : (a • A + b • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all a)).add (hB.smul (IsSelfAdjoint.all b))
  let v := eigVec hM
  have hv (i) : star (v i) ⬝ᵥ v i = 1 := by simp [v, eigVec_dot]
  have hv1 : ∑ i, proj (v i) = 1 := resolution hM
  refine ⟨hM, ?_⟩
  have hz := hc (frame_image hc hs hA hAc v hv hv1)
    (frame_image hc hs hB hBc v hv hv1) ha hb hab
  have he : hM.eigenvalues₀ =
      a • (fun i => pair (proj (v i)) A) + b • (fun i => pair (proj (v i)) B) := by
    funext i
    let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
    have h1 : hM.eigenvalues (e i) = hM.eigenvalues₀ i := by
      change hM.eigenvalues₀ (e.symm (e i)) = _
      rw [e.symm_apply_apply]
    have h2 : pair (proj (v i)) (a • A + b • B) = hM.eigenvalues₀ i := by
      rw [pair_comm, pair_proj, ← h1, hM.eigenvalues_eq]
      rfl
    rw [← h2, pair_add_right, pair_smul_right, pair_smul_right]
    rfl
  rwa [he]

/-- Equivalent version using the original coordinate type of the matrix for its spectrum. -/
theorem lift {C : Set (I → ℝ)} (hc : Convex ℝ C)
    (hs : ∀ x ∈ C, ∀ σ : Equiv.Perm I, x ∘ σ ∈ C) :
    Convex ℝ {M : Matrix I I ℂ | ∃ h : M.IsHermitian, h.eigenvalues ∈ C} := by
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  let D : Set (Fin (Fintype.card I) → ℝ) := {x | x ∘ e.symm ∈ C}
  have hd : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    exact hc hx hy ha hb hab
  have hp (x) (hx : x ∈ D) (σ : Equiv.Perm (Fin (Fintype.card I))) : x ∘ σ ∈ D := by
    have hm := hs (x ∘ e.symm) hx ((e.symm.trans σ).trans e)
    simpa [D, Function.comp_def] using hm
  exact lift_sorted hd hp

end SN2.SpectralConvex
