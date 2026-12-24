import SN2.Foundation

/-! A nonzero joint weight vector in any finite coordinate representation.
The exact polynomial elimination does not assume an orthogonal projection
preserves a subspace. It uses only its invariant diagonal number operators. -/
open Finset
noncomputable section
namespace SN2.WeightExtract
variable {P D : Type*} [Fintype P]
def number (c : P→ℕ) (f : P→ℂ) : P→ℂ := fun p => (c p:ℂ)*f p

theorem isolate (c : D → P → ℕ) (V : Submodule ℂ (P→ℂ))
    (hN : ∀ d f, f∈V → number (c d) f ∈V) {f : P→ℂ} (hf : f∈V) (p₀ : P) :
    ∃ g∈V, g p₀=f p₀ ∧ ∀ p, g p≠0 → ∀ d, c d p=c d p₀ := by
  classical
  have aux (s : Finset P) : ∃ g∈V, g p₀=f p₀ ∧
      ∀ p∈s, g p≠0 → ∀ d, c d p=c d p₀ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f,hf,rfl,by simp⟩
    | @insert q s _ ih =>
      obtain ⟨g,hg,he,hc⟩ := ih
      by_cases hq : ∀ d, c d q=c d p₀
      · exact ⟨g,hg,he,fun p hp hn => (mem_insert.mp hp).elim (fun h => h ▸ hq) (fun h => hc p h hn)⟩
      push_neg at hq
      obtain ⟨d,hd⟩ := hq
      let z : ℂ := c d p₀ - c d q
      have hz : z ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd.symm)
      let g' := z⁻¹ • (number (c d) g - (c d q : ℂ) • g)
      have hv : g'∈V := V.smul_mem _ (V.sub_mem (hN d g hg) (V.smul_mem _ hg))
      have eval (p : P) : g' p = z⁻¹*((c d p:ℂ)-c d q)*g p := by
        simp [g',number,Pi.smul_apply,smul_eq_mul]; ring
      refine ⟨g',hv,?_,fun p hp hn => ?_⟩
      · simpa only [eval,←show z=(c d p₀:ℂ)-c d q from rfl,inv_mul_cancel₀ hz,one_mul] using he
      · rcases mem_insert.mp hp with rfl|hp
        · exact (hn (by simp [eval])).elim
        exact hc p hp (fun h => hn (by simp [eval,h]))
  obtain ⟨g,hg,he,hc⟩ := aux univ
  exact ⟨g,hg,he,fun p => hc p (mem_univ _)⟩

end SN2.WeightExtract
#print axioms SN2.WeightExtract.isolate
