import SN2.YoungCentral
import SN2.Boards

/-! Positivity for each rectangular Gaussian sample with the explicit finite
row/column labels. These maps need not be square, invertible, or unitary. -/
noncomputable section
namespace SN2.YoungFinite
open Matrix Finset
open scoped ComplexOrder MatrixOrder
variable {m n r : ℕ}

def Cut (s : Shape r) : Prop :=
  (∀ t, s.row t < 2) ∨ (∀ t, s.col t < 2) ∨ (∀ t, s.row t=0 ∨ s.col t=0)
instance (s : Shape r) : Decidable (Cut s) := by unfold Cut; infer_instance

private theorem shapeCut3 : ∀ j : Fin sh3.length, Cut sh3[j] ∧ ∀ t, (sh3[j]).row t<3 ∧ (sh3[j]).col t<3 := by decide +kernel

private theorem shapeCut4 : ∀ j : Fin sh4.length, Cut sh4[j] ∧ ∀ t, (sh4[j]).row t<4 ∧ (sh4[j]).col t<4 := by decide +kernel

private theorem shapeCut5 : ∀ j : Fin sh5.length, Cut sh5[j] ∧ ∀ t, (sh5[j]).row t<5 ∧ (sh5[j]).col t<5 := by decide +kernel

theorem cut_and_labels (hr : 3 ≤ r) (hr' : r ≤ 5) (s : Shape r) (hs : s ∈ shapes r) :
    Cut s ∧ ∀ i, s.row i < r ∧ s.col i < r := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hs
  subst s
  obtain h|h|h : r=3 ∨ r=4 ∨ r=5 := by omega
  · subst r
    exact shapeCut3 ⟨i,hi⟩
  · subst r
    exact shapeCut4 ⟨i,hi⟩
  · subst r
    exact shapeCut5 ⟨i,hi⟩

def columns (s : Shape r) (A : ℕ → Fin m → ℂ) (B : ℕ → Fin n → ℂ) :
    Matrix (Space m n) (Fin r) ℂ := fun p t => A (s.row t) p.1 * B (s.col t) p.2

theorem columns_rank (s : Shape r) (hc : Cut s) (A : ℕ → Fin m → ℂ) (B : ℕ → Fin n → ℂ)
    (x : Fin r → ℂ) : RankLeTwo (columns s A B *ᵥ x) := by
  rcases hc with h|h|h
  · refine ⟨A 0,A 1,fun j => ∑ t, if s.row t=0 then B (s.col t) j*x t else 0,
      fun j => ∑ t, if s.row t=1 then B (s.col t) j*x t else 0,?_⟩
    intro i j
    simp only [mulVec,dotProduct,columns,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    have ht := h t
    rcases (show s.row t=0 ∨ s.row t=1 by omega) with he|he <;> simp [he,mul_assoc]
  · refine ⟨fun i => ∑ t, if s.col t=0 then A (s.row t) i*x t else 0,
      fun i => ∑ t, if s.col t=1 then A (s.row t) i*x t else 0,B 0,B 1,?_⟩
    intro i j
    simp only [mulVec,dotProduct,columns,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    have ht := h t
    rcases (show s.col t=0 ∨ s.col t=1 by omega) with he|he <;> simp [he] <;> ring
  · refine ⟨A 0,fun i => ∑ t, if s.row t=0 then 0 else A (s.row t) i*x t,
      fun j => ∑ t, if s.row t=0 then B (s.col t) j*x t else 0,B 0,?_⟩
    intro i j
    simp only [mulVec,dotProduct,columns,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : s.row t=0
    · simp [ht,mul_assoc]
    · simp [ht,(h t).resolve_left ht]; ring

theorem columns_psd (s : Shape r) (hc : Cut s) (A : ℕ → Fin m → ℂ) (B : ℕ → Fin n → ℂ)
    (W : Op m n) (hw : W.IsHermitian) (hb : BlockPositiveTwo W) :
    ((columns s A B)ᴴ * W * columns s A B).PosSemidef := by
  let L := columns s A B
  apply positive_functional (isHermitian_conjTranspose_mul_mul _ hw)
  intro x
  rw [pair_proj,quad,Matrix.mul_assoc]
  have h := hb _ (columns_rank s hc A B x)
  rw [quad,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc] at h
  simpa only [mulVec_mulVec,Matrix.mul_assoc] using h

theorem columns_det (hr : 3 ≤ r) (hr' : r ≤ 5) (s : Shape r) (hs : s ∈ shapes r)
    (A : ℕ → Fin m → ℂ) (B : ℕ → Fin n → ℂ) (W : Op m n)
    (hw : W.IsHermitian) (hb : BlockPositiveTwo W) :
    0 ≤ ((columns s A B)ᴴ * W * columns s A B).det.re :=
  (Complex.nonneg_iff.mp (columns_psd s (cut_and_labels hr hr' s hs).1 A B W hw hb).det_nonneg).1
end SN2.YoungFinite
