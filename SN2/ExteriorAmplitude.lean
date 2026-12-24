import SN2.ExteriorMatrix
import SN2.WeightBoardRay
open Matrix Finset
open scoped Kronecker
noncomputable section
namespace SN2.Exterior
variable {m n r : ℕ}

def amplitudeLin (m n r : ℕ) : (Subsets (Space m n) r→ℂ) →ₗ[ℂ]
    ((Fin r→Space m n)→ℂ) where
  toFun := wordLift
  map_add' f g := by ext p; simp [wordLift,mul_add,sum_add_distrib]
  map_smul' c f := by ext p; simp [wordLift,mul_comm,mul_left_comm,mul_assoc,Finset.mul_sum]

abbrev ExtMat (m n r : ℕ) := Matrix (Subsets (Space m n) r) (Subsets (Space m n) r) ℂ

/-- True invariance under the local exterior representation is inherited on the
signed word image, for the original submodule and the original tensor action. -/
theorem amplitude_invariance
    (V : Submodule ℂ (Subsets (Space m n) r → ℂ))
    (hin : ∀ g, ∀x∈V, (localRepresentation m n r g : ExtMat m n r) *ᵥ x ∈ V)
    (f : (Fin r→Space m n)→ℂ) (hf : f∈V.map (amplitudeLin m n r))
    (u : unitaryGroup (Fin m) ℂ) (v : unitaryGroup (Fin n) ℂ) :
    (fun p => ∑ q : Fin r→Space m n, (∏ i,(u.val ⊗ₖ v.val) (p i) (q i))*f q)
     ∈ V.map (amplitudeLin m n r) := by
  obtain ⟨x,hx,rfl⟩ := hf
  refine ⟨_,hin (u,v) x hx,?_⟩
  funext p
  exact wordLift_action (u.val ⊗ₖ v.val) x p

theorem invariant_board_of_units
    (V : Submodule ℂ (Subsets (Space m n) r → ℂ)) (hV : V≠⊥)
    (hA : ∀ f∈V.map (amplitudeLin m n r), ∀ a b, Ferrers.raiseRow f a b ∈V.map (amplitudeLin m n r))
    (hB : ∀ f∈V.map (amplitudeLin m n r), ∀ a b, WeightHighest.liftCol f a b ∈V.map (amplitudeLin m n r)) :
    ∃ s, Board s.val ∧ Pi.single s (1:ℂ) ∈V := by
  have hi : Function.Injective (fun s : Subsets (Space m n) r => univ.image (word s)) := by
    intro s t e; exact Subtype.ext (by simpa only [word_image] using e)
  obtain ⟨s,hs,hs'⟩ := WeightHighest.invariant_board_ray word hi (amplitudeLin m n r)
    wordLift_alt wordLift_word V hV hA hB
  exact ⟨s,word_image s ▸ hs,hs'⟩
end SN2.Exterior
#print axioms SN2.Exterior.amplitude_invariance
#print axioms SN2.Exterior.invariant_board_of_units
