import SN2.WeightHighest
import SN2.FerrersHighest

/-! Pull the actual board basis ray back to the ORIGINAL exterior eigenspace.
No replacement state or projector is introduced. -/
open Finset SN2.Ferrers SN2.WeightHighest
noncomputable section
namespace SN2.WeightHighest
variable {J I : Type} [Fintype J] [DecidableEq J] [DecidableEq I]
variable {m n : ℕ}

theorem invariant_board_ray (w : I → Word J m n)
    (hw : Function.Injective (fun i => univ.image (w i)))
    (L : (I→ℂ) →ₗ[ℂ] (Word J m n→ℂ)) (ha : ∀ v, Alt (L v))
    (hval : ∀ v i, L v (w i)=v i)
    (V : Submodule ℂ (I→ℂ)) (hV : V≠⊥)
    (hA : ∀ f∈V.map L, ∀ a b, raiseRow f a b ∈ V.map L)
    (hB : ∀ f∈V.map L, ∀ a b, liftCol f a b ∈ V.map L) :
    ∃ i, Board (univ.image (w i)) ∧ Pi.single i (1 : ℂ) ∈ V := by
  classical
  have hn : V.map L ≠ ⊥ := by
    obtain ⟨v,hv,hz⟩ := V.ne_bot_iff.mp hV
    apply (V.map L).ne_bot_iff.mpr
    refine ⟨L v,⟨v,hv,rfl⟩,fun hh => hz (funext fun i => ?_)⟩
    rw [←hval v i,hh]; rfl
  obtain ⟨p₀,f,hf,hnf,hh,hr,hc⟩ := exists_highest (V.map L) hn hA hB
  obtain ⟨v,hv,rfl⟩ := hf
  have hv0 : v≠0 := by rintro rfl; exact hnf (by simp)
  obtain ⟨i,hi,hboard,he⟩ := highest_single w hw hv0 (L v) (ha v) (hval v)
    hr hc (numA p₀) (fun p hp i => (hh p hp).1 i)
  refine ⟨i,hboard,?_⟩
  have hs := V.smul_mem ((v i)⁻¹) hv
  have e : (v i)⁻¹ • v = Pi.single i 1 := by
    conv_lhs => arg 2; rw [he]
    ext j
    by_cases hj : j=i
    · subst j; simp [hi]
    · simp [Pi.single_eq_of_ne hj]
  simpa only [e] using hs
end SN2.WeightHighest
#print axioms SN2.WeightHighest.invariant_board_ray
