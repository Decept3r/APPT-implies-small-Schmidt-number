import SN2.Intervals
import SN2.Symmetric
import SN2.Pairing

/-! The analytic argument from normalized spectral data to the sign of the
oppositely ordered trace pairing. No finite subdivision is used. -/
open Finset
noncomputable section
namespace SN2
set_option maxHeartbeats 800000
variable {ι V E : Type} [Fintype ι] [Fintype V] [Fintype E] [DecidableEq V]

/-- Top eigenvalue u followed by the remaining witness spectrum x. -/
structure WitnessData (m u : ℝ) (x : ι → ℝ) where
  normalized : u + ∑ i, x i = 1
  top : ∀ i, x i ≤ u
  nonneg : 0 ≤ u
  negative : ∃ i, x i < 0
  two : ∀ i, u + x i ≤ 1
  gamma : GammaFive u x
  traceNorm : 2*(u + ∑ i, max (x i) 0) - 1 - u ≤ Real.sqrt (m*(1-u))

/-- v is the smallest eigenvalue, z contains all the others, p denotes
the *value* λ_p in the paper. y, g and p-d are the three groups of gaps.
The normalization is λ_(mn-p-m+1) = 1. -/
structure StateData (V E : Type) [Fintype V] [Fintype E] (m v : ℝ) (z : ι → ℝ) where
  p : ℝ
  y : V → ℝ
  d : V → ℝ
  g : E → ℝ
  dim : (Fintype.card V : ℝ) = m-1
  bottom : ∀ i, v ≤ z i
  pivot : 1 ≤ p
  uniform : (m-1)*(p-1) ≤ 2
  square : ∀ i, d i ≤ 1
  gaps : ∀ e, 0 ≤ g e
  nested : Chain p z (Sum.elim (Sum.elim y g) (fun i => p-d i))
  last : ℝ
  head : ∀ i, last ≤ y i
  tail : ∀ e, g e ≤ last
  rest : ∀ i, p-d i ≤ last
  base : p-1 ≤ last
  tests : ∀ w : ℝ, p-1 ≤ w → w ≤ last →
    ∃ (s : Finset V) (l b : E → V),
      ((s.card : ℝ)-2)^2 ≤ 2*((univ.filter fun e => w < g e).card : ℝ) ∧
      (∀ e, w < g e → l e ∈ s ∧ b e ∈ s) ∧
      (∀ i, w < p-d i → i ∈ s) ∧ Probe v y d g l b

theorem spectral_pairing {m u v : ℝ} {x z : ι → ℝ} (hm : 4 ≤ m)
    (W : WitnessData m u x) (A : StateData V E m v z) :
    0 ≤ v*u + ∑ i, z i*x i := by
  let w := width m A.p A.last
  have hw : A.p-1 ≤ w := le_max_left _ _
  have hw0 : 0 ≤ w := (sub_nonneg.mpr A.pivot).trans hw
  have hw' : w ≤ A.last := max_le A.base (min_le_left _ _)
  have cut : 0 < A.last-w → 1 ≤ 2*w*(Real.sqrt m+1) := by
    intro h
    have hmin : min A.last (1/(2*(Real.sqrt m+1))) ≤ w := le_max_right _ _
    have ht : 1/(2*(Real.sqrt m+1)) ≤ w := (min_le_iff.mp hmin).resolve_left (by linarith)
    linarith only [(div_le_iff₀ (by positivity : 0 < 2*(Real.sqrt m+1))).mp ht]
  have small (t : ℝ) (h : t ≤ A.last) : excess t w ≤ A.last-w :=
    max_le (sub_le_sub h le_rfl) (sub_nonneg.mpr hw')
  obtain ⟨s,l,b,hs,ha,hb,hprobe⟩ := A.tests w hw hw'
  have h16 := eq16 hm A.dim hw0 hw (sub_nonneg.mpr hw') cut
    (fun i => show w+(A.last-w) ≤ A.y i by linarith [A.head i])
    A.square A.gaps (fun e => small _ (A.tail e)) (fun i => small _ (A.rest i))
    s hs ha hb hprobe
  obtain ⟨q,c,hpc,hc,hc',hr⟩ := A.nested.approx A.pivot hw
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hr
  exact pairing hm W.normalized W.nonneg W.negative
    (fun i => by linarith [W.top i, W.two i]) W.top
    (W.gamma.capBound W.normalized W.nonneg) W.traceNorm
    hpc hc hc' A.bottom hr (eq15 hm A.pivot A.uniform) h16

end SN2
