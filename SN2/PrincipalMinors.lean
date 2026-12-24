import SN2.Corollaries
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The elementary symmetric eigenvalue polynomial is the sum of actual
principal minors. This connects the manuscript's determinant averaging
argument to its spectral inequalities without an exterior-power axiom. -/
open Matrix Finset Polynomial
noncomputable section
namespace SN2
set_option maxHeartbeats 1200000

variable {K : Type} [Fintype K] [DecidableEq K]

/-- Exact characteristic-polynomial receipt for the spectral principal
minor identity, in an arbitrary finite indexed Hermitian matrix. -/
theorem elem_eq_sum_minors {W : Matrix K K ℂ} (hw : W.IsHermitian)
    (r : ℕ) (hr : r ≤ Fintype.card K) :
    elem hw.eigenvalues₀ univ r =
      ∑ s ∈ (univ : Finset K).powersetCard r,
        (W.submatrix (Subtype.val : s → K) (Subtype.val : s → K)).det.re := by
  let D := diagonal (fun i : Index K => (hw.eigenvalues₀ i : ℂ))
  have cp : W.charpoly = D.charpoly := by
    unfold D
    rw [hw.charpoly_eq,charpoly_diagonal]
    symm
    let E : Index K ≃ K := Fintype.equivOfCardEq (Fintype.card_fin _)
    apply Fintype.prod_equiv E
    intro i
    change (X : ℂ[X])-C (hw.eigenvalues₀ i : ℂ) =
      X-C (hw.eigenvalues₀ (E.symm (E i)) : ℂ)
    rw [E.symm_apply_apply]
  have hW := charpoly_coeff_eq_sum_minors W r hr
  have hD := charpoly_coeff_eq_sum_minors D r (by simpa using hr)
  rw [Fintype.card_fin] at hD
  rw [cp,hD] at hW
  have he : ∑ s ∈ (univ : Finset (Index K)).powersetCard r,
      (D.submatrix (Subtype.val : s → Index K) (Subtype.val : s → Index K)).det =
      (elem hw.eigenvalues₀ univ r : ℂ) := by
    unfold elem
    push_cast
    apply sum_congr rfl
    intro s _
    unfold D
    rw [submatrix_diagonal _ _ Subtype.val_injective,det_diagonal]
    rw [Finset.prod_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
    rfl
  rw [he] at hW
  have hcancel : (elem hw.eigenvalues₀ univ r : ℂ) = _ :=
    mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hW
  have hre := congrArg Complex.re hcancel
  simp only [Complex.ofReal_re,Complex.re_sum] at hre
  exact hre


/-- A word with repeated coordinates gives a singular principal matrix. -/
theorem det_word_zero {r : ℕ} (W : Matrix K K ℂ) (x : Fin r → K)
    (h : ¬ Function.Injective x) : (W.submatrix x x).det = 0 := by
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨i,j,he,hne⟩ := h
  exact det_zero_of_row_eq hne (by funext k; simp [submatrix_apply,he])

/-- Injective ordered words of length r are exactly a subset of cardinal r
together with a bijective enumeration of that subset. -/
def wordsEnumerated (r : ℕ) :
    (Σ s : {s : Finset K // s ∈ (univ : Finset K).powersetCard r}, Fin r ≃ s.val) ≃
      {x : Fin r → K // Function.Injective x} := by
  classical
  let f (p : Σ s : {s : Finset K // s ∈ (univ : Finset K).powersetCard r}, Fin r ≃ s.val) :
      {x : Fin r → K // Function.Injective x} :=
    ⟨Subtype.val ∘ p.2,Subtype.val_injective.comp p.2.injective⟩
  have hImage (p : Σ s : {s : Finset K // s ∈ (univ : Finset K).powersetCard r}, Fin r ≃ s.val) :
      univ.image (f p).val = p.1.val := by
    ext k
    constructor
    · intro hk
      obtain ⟨i,_,rfl⟩ := mem_image.mp hk
      exact (p.2 i).property
    · intro hk
      obtain ⟨i,hi⟩ := p.2.surjective ⟨k,hk⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨s,e⟩ ⟨t,g⟩ h
    have hst : s = t := Subtype.ext ((hImage ⟨s,e⟩).symm.trans
      ((congrArg (fun x : {x : Fin r → K // Function.Injective x} => univ.image x.val) h).trans
        (hImage ⟨t,g⟩)))
    subst t
    have heg : e = g := by
      ext i
      have he := congrArg (fun x : {x : Fin r → K // Function.Injective x} => x.val i) h
      exact he
    rw [heg]
  · intro x
    let s : Finset K := univ.image x.val
    have hs : s ∈ (univ : Finset K).powersetCard r := by
      exact mem_powersetCard.mpr ⟨subset_univ _,by
        change (univ.image x.val).card = r
        rw [card_image_of_injective _ x.property,card_univ,Fintype.card_fin]⟩
    let v : Fin r → s := fun i => ⟨x.val i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    have hv : Function.Bijective v := by
      constructor
      · intro i j e
        exact x.property (congrArg Subtype.val e)
      · intro k
        obtain ⟨i,_,hi⟩ := mem_image.mp k.property
        exact ⟨i,Subtype.ext hi⟩
    let e := Equiv.ofBijective v hv
    exact ⟨⟨⟨s,hs⟩,e⟩,rfl⟩

/-- Sum of all ordered principal determinants, including zero repeated
words. Each r-subset occurs r! times, with NO choice of ordering sign. -/
theorem word_sum_minors (W : Matrix K K ℂ) (r : ℕ) :
    (∑ x : Fin r → K, (W.submatrix x x).det) =
      (r.factorial:ℂ) * ∑ s ∈ (univ : Finset K).powersetCard r,
        (W.submatrix (Subtype.val : s → K) (Subtype.val : s → K)).det := by
  classical
  let S := (univ : Finset K).powersetCard r
  have hfilter : (∑ x : Fin r → K, (W.submatrix x x).det) =
      ∑ x : {x : Fin r → K // Function.Injective x}, (W.submatrix x.val x.val).det := by
    calc
      _ = ∑ x ∈ univ.filter (fun x : Fin r → K => Function.Injective x), (W.submatrix x x).det := by
        symm
        apply sum_subset (filter_subset _ _)
        intro x _ hx
        exact det_word_zero W x (by simpa using hx)
      _ = _ := Finset.sum_subtype _ (by simp) _
  rw [hfilter,← (wordsEnumerated (K:=K) r).sum_comp
    (fun x => (W.submatrix x.val x.val).det),Fintype.sum_sigma]
  have hterm (p : S) :
      (∑ e : Fin r ≃ p.val,
        (W.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e)).det) =
        (r.factorial:ℂ)*(W.submatrix (Subtype.val : p.val → K) (Subtype.val : p.val → K)).det := by
    have eCard : Fintype.card (Fin r) = Fintype.card p.val := by
      simp only [Fintype.card_fin,Fintype.card_coe, S]
      exact ((mem_powersetCard.mp p.property).2).symm
    have hdet (e : Fin r ≃ p.val) :
        (W.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e)).det =
          (W.submatrix (Subtype.val : p.val → K) (Subtype.val : p.val → K)).det := by
      simpa only [submatrix_submatrix] using
        det_submatrix_equiv_self e (W.submatrix (Subtype.val : p.val → K) (Subtype.val : p.val → K))
    simp_rw [hdet]
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_equiv (Fintype.equivOfCardEq eCard),Fintype.card_fin]
  -- The equivalence constructed above is definitionally the enumeration map.
  change (∑ p : S, ∑ e : Fin r ≃ p.val,
        (W.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e)).det) = _
  simp_rw [hterm,← mul_sum]
  rw [Finset.sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]

/-- The signed common-permutation contraction in the determinant
averaging argument (rows first, columns permuted). -/
theorem permutation_word_sum (W : Matrix K K ℂ) (r : ℕ) :
    (∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π •
      ∑ x : Fin r → K, ∏ i, W (x i) (x (π i))) =
      (r.factorial:ℂ) * ∑ s ∈ (univ : Finset K).powersetCard r,
        (W.submatrix (Subtype.val : s → K) (Subtype.val : s → K)).det := by
  simp_rw [Finset.smul_sum]
  rw [sum_comm]
  have he (x : Fin r → K) :
      (∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π •
        ∏ i, W (x i) (x (π i))) = (W.submatrix x x).det := by
    rw [← det_transpose,det_apply]
    rfl
  simp_rw [he]
  exact word_sum_minors W r

end SN2
