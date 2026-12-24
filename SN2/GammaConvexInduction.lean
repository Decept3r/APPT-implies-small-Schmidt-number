import SN2.GammaCompression
import SN2.GammaBallComplete
import SN2.SpectralConsequences
import SN2.SpectralConvex

/-! Dimension reduction of the elementary hyperbolicity cone by an exact
flat hyperplane compression. -/
noncomputable section
namespace SN2.GammaCompression
open Finset Matrix
variable {n s : ℕ}
theorem coeff_native {B : Matrix (Fin (n+1)) (Fin n) ℂ} (x : Fin (n+1)→ℝ)
    (hB : ∀ i j, (B*Bᴴ) i j=(1:Matrix (Fin (n+1)) _ ℂ) i j-((n+1:ℕ):ℂ)⁻¹) (r : ℕ) :
    elem (compress_herm B x).eigenvalues univ r =
      (1-(r:ℝ)/((n+1:ℕ):ℝ))*elem x univ r := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  change elem ((compress_herm B x).eigenvalues₀ ∘ e.toEmbedding) _ r=_
  rw [← elem_map e.toEmbedding,map_univ_equiv,coeff x hB]

theorem compress_gamma {B : Matrix (Fin (n+1)) (Fin n) ℂ} (x : Fin (n+1)→ℝ)
    (hB : ∀ i j, (B*Bᴴ) i j=(1:Matrix (Fin (n+1)) _ ℂ) i j-((n+1:ℕ):ℂ)⁻¹)
    (hs : s ≤ n) : InGamma x univ s ↔ InGamma (compress_herm B x).eigenvalues univ s := by
  have pos (r : ℕ) (hr : r ≤ s) : 0<1-(r:ℝ)/((n+1:ℕ):ℝ) := by
    apply sub_pos.mpr
    apply (div_lt_one (by positivity)).mpr
    exact_mod_cast (show r<n+1 by omega)
  constructor
  · intro h r hr; rw [coeff_native x hB r]; exact mul_nonneg (pos r hr).le (h r hr)
  · intro h r hr
    have he := h r hr
    rw [coeff_native x hB r] at he
    exact nonneg_of_mul_nonneg_right he (pos r hr)

theorem compress_mix (B : Matrix (Fin (n+1)) (Fin n) ℂ) (x y : Fin (n+1)→ℝ) (a b : ℝ) :
    compress B (a•x+b•y)=a•compress B x+b•compress B y := by
  have e : (fun i => (((a•x+b•y) i:ℝ):ℂ))=a•(fun i => (x i:ℂ))+b•(fun i => (y i:ℂ)) := by
    funext i; simp [Complex.real_smul]
  have add (u v : Fin (n+1)→ℂ) : diagonal (u+v)=diagonal u+diagonal v :=
    (diagonal_add _ _).symm
  simp only [compress,e,add,diagonal_smul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

/-- Inductive spectral lifting: only a general symmetric-convex spectral
function lemma remains to be supplied at this interface. -/
theorem induction_convex
    (lift : ∀ d r, Convex ℝ {x : Fin d→ℝ | InGamma x univ r} →
      Convex ℝ {M : Matrix (Fin d) (Fin d) ℂ | ∃h : M.IsHermitian, InGamma h.eigenvalues univ r})
    (n s : ℕ) (hs : s ≤ n) : Convex ℝ {x : Fin n→ℝ | InGamma x univ s} := by
  induction n generalizing s with
  | zero =>
    intro x hx y hy a b ha hb hab r hr; have h : r=0 := by omega
    simp [h]
  | succ n ih =>
    intro x hx y hy a b ha hb hab
    by_cases he:s≤n
    · obtain ⟨B,hB⟩ := flat_frame n
      have hv := lift n s (ih s he)
      have target := hv
        (show compress B x∈{M | ∃h : M.IsHermitian, InGamma h.eigenvalues univ s}
          from ⟨_,(compress_gamma x hB he).mp hx⟩)
        (show compress B y∈{M | ∃h : M.IsHermitian, InGamma h.eigenvalues univ s}
          from ⟨_,(compress_gamma y hB he).mp hy⟩) ha hb hab
      apply (compress_gamma _ hB he).mpr
      rw [← compress_mix] at target
      obtain ⟨hm,hh⟩ := target
      exact hh
    · have h : s=n+1 := by omega
      subst s
      intro j hj
      apply elem_nonneg_of_nonneg
      intro i
      have ex : InGamma x univ (univ : Finset (Fin (n+1))).card := by simpa using hx
      have ey : InGamma y univ (univ : Finset (Fin (n+1))).card := by simpa using hy
      exact add_nonneg (mul_nonneg ha (gamma_nonneg_full ex (mem_univ i)))
        (mul_nonneg hb (gamma_nonneg_full ey (mem_univ i)))

/-- Lemma 4 of the manuscript. The closed elementary Gårding cone
is convex in every finite dimension, at every order through that dimension. -/
theorem lemma4 (d r : ℕ) (hr : r≤d) : Convex ℝ {x : Fin d→ℝ | InGamma x univ r} :=
  induction_convex (fun d r hc => SpectralConvex.lift hc (fun _ hx σ => InGamma.reindex hx σ)) d r hr

end SN2.GammaCompression
#print axioms SN2.GammaCompression.lemma4
