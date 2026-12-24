import SN2.WeightExtract
import SN2.FerrersCasimir

/-! Extracting one genuine joint highest vector from a matrix-unit-invariant
subspace of the two-shore tensor word representation. No irreducible
decomposition, dominance hypothesis, or multiplicity-one theorem is used. -/
open Finset SN2.Ferrers
noncomputable section
namespace SN2.WeightHighest
variable {J : Type} [Fintype J] [DecidableEq J]
variable {m n : ℕ}
abbrev Word (J : Type) (m n : ℕ) := J→Space m n

def numA (p : Word J m n) (a : Fin m) := (univ.filter fun t => (p t).1=a).card
def numB (p : Word J m n) (b : Fin n) := (univ.filter fun t => (p t).2=b).card

def liftCol (f : Word J m n→ℂ) (a b : Fin n) (p : Word J m n) :=
  raiseRow (fun q => f (swapShore q)) a b (swapShore p)

theorem row_diag (a : Fin m) (f : Word J m n→ℂ) :
    raiseRow f a a = WeightExtract.number (fun p => numA p a) f := by
  funext p
  have ee (s : J) : (if (p s).1=a then f (setRow p s a) else 0) =
      (if (p s).1=a then f p else 0) := by
    split_ifs with h
    · have : setRow p s a=p := by rw [←h]; simp [setRow]
      rw [this]
    · rfl
  simp only [raiseRow,ee,WeightExtract.number,numA,← Finset.sum_filter]
  simp

theorem col_diag (b : Fin n) (f : Word J m n→ℂ) :
    liftCol f b b = WeightExtract.number (fun p => numB p b) f := by
  funext p
  change raiseRow (fun q => f (swapShore q)) b b (swapShore p) = _
  rw [row_diag]; rfl

def grade (p : Word J m n) : ℕ := ∑ t, ((p t).1.val+(p t).2.val)

theorem sum_count {d : ℕ} (x : J→Fin d) :
    (∑ i : Fin d, i.val * (univ.filter (fun t:J => x t=i)).card) = ∑ t, (x t).val := by
  classical
  calc
    _ = ∑ i : Fin d, ∑ t : J, if x t=i then i.val else 0 := by
      apply sum_congr rfl; intro i _
      rw [← Finset.sum_filter]; simp [Nat.mul_comm]
    _ = _ := by rw [sum_comm]; simp

theorem grade_count (p : Word J m n) : grade p =
    (∑ i, i.val * numA p i) + ∑ j, j.val * numB p j := by
  unfold grade numA numB; rw [sum_count,sum_count,sum_add_distrib]

theorem grade_swap (p : Word J m n) : grade (swapShore p) = grade p := by
  simp [grade,swapShore,Nat.add_comm]

theorem grade_edit (p : Word J m n) (t : J) (b : Fin m) :
    grade (setRow p t b) + (p t).1.val = grade p + b.val := by
  unfold grade
  rw [← Finset.sum_erase_add _ _ (mem_univ t), ← Finset.sum_erase_add _ _ (mem_univ t)]
  have ee : (∑ i ∈ univ.erase t, ((setRow p t b i).1.val+(setRow p t b i).2.val)) =
      (∑ i ∈ univ.erase t, ((p i).1.val+(p i).2.val)) := by
    apply sum_congr rfl; intro i hi
    simp [setRow,ne_of_mem_erase hi]
  rw [ee]
  simp only [setRow,Function.update_self]
  omega

/-- Actual nonzero row and column highest vector; the full support has the
same pair of row/column occupancies. Diagonal number operators suffice for
spectral isolation; canonical basis independence is not assumed. -/
theorem exists_highest (V : Submodule ℂ (Word J m n → ℂ)) (hV : V≠⊥)
    (hA : ∀ f∈V, ∀ a b, raiseRow f a b ∈V)
    (hB : ∀ f∈V, ∀ a b, liftCol f a b ∈V) :
    ∃ (p₀ : Word J m n) (f : Word J m n→ℂ), f∈V ∧ f p₀≠0 ∧
      (∀ p, f p≠0 → (∀ a, numA p a=numA p₀ a) ∧ (∀ b, numB p b=numB p₀ b)) ∧
      (∀ a b, a<b → ∀ p, raiseRow f a b p=0) ∧
      (∀ a b, a<b → ∀ q, raiseRow (fun v => f (swapShore v)) a b q=0) := by
  classical
  let T := univ.filter (fun p : Word J m n => ∃ g∈V, g p≠0)
  have Tne : T.Nonempty := by
    obtain ⟨g,hg,hn⟩ := V.ne_bot_iff.mp hV
    obtain ⟨p,hp⟩ : ∃ p, g p≠0 := by
      by_contra! hz
      exact hn (funext hz)
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,g,hg,hp⟩⟩
  obtain ⟨p₀,hp₀,hmin⟩ := T.exists_min_image grade Tne
  obtain ⟨g,hg,hg0⟩ := (mem_filter.mp hp₀).2
  let count : Fin m ⊕ Fin n → Word J m n→ℕ :=
    Sum.elim (fun a p => numA p a) (fun b p => numB p b)
  have hN : ∀ d f, f∈V → WeightExtract.number (count d) f∈V := by
    rintro (a|b) f hf
    · exact row_diag a f ▸ hA f hf a a
    · exact col_diag b f ▸ hB f hf b b
  obtain ⟨f,hf,he,hm⟩ := WeightExtract.isolate count V hN hg p₀
  have ht (p : Word J m n) (hz : f p≠0) :
      (∀ a, numA p a=numA p₀ a) ∧ (∀ b, numB p b=numB p₀ b) :=
    ⟨fun a => hm p hz (.inl a),fun b => hm p hz (.inr b)⟩
  have hgrade (p : Word J m n) (hz : f p≠0) : grade p=grade p₀ := by
    rw [grade_count p,grade_count p₀]
    simp only [(ht p hz).1,(ht p hz).2]
  have vanish (p : Word J m n) (hv : grade p < grade p₀) (g : Word J m n→ℂ) (hg : g∈V) :
      g p=0 := by
    by_contra hn
    exact (not_lt_of_ge (hmin p (mem_filter.mpr ⟨mem_univ _,g,hg,hn⟩))) hv
  refine ⟨p₀,f,hf,he ▸ hg0,ht,?_,?_⟩
  · intro a b hab p
    by_cases h : grade p < grade p₀
    · exact vanish p h _ (hA f hf a b)
    apply sum_eq_zero; intro t _
    split_ifs with hpa
    · by_contra hv
      have G := hgrade _ hv
      have E := grade_edit p t b
      change a.val<b.val at hab
      rw [hpa,G] at E
      omega
    · rfl
  · intro a b hab q
    by_cases h : grade (swapShore q)<grade p₀
    · exact vanish (swapShore q) h _ (hB f hf a b)
    apply sum_eq_zero; intro t _
    split_ifs with hqa
    · by_contra hv
      have G := hgrade _ hv
      rw [grade_swap] at G
      have E := grade_edit q t b
      change a.val<b.val at hab
      rw [hqa,G] at E; rw [grade_swap] at h
      omega
    · rfl
end SN2.WeightHighest
#print axioms SN2.WeightHighest.exists_highest
