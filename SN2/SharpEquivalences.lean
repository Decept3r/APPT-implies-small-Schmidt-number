import SN2.ExactOrderObstruction
import SN2.GeneralSix

/-! Exact if-and-only-if boundaries, with the unrestricted positive
direction and a genuine negative witness at every forbidden degree.
All bounds are on the original finite cut. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace SN2.Weighted
variable {m n k j : ℕ}

theorem exact_witnessCone (hk : 1≤k) (hm : k<m) (hn : k<n) :
    WitnessCone k j m n ↔ j<(k+2).choose 2 := by
  constructor
  · intro g
    obtain ⟨W,hw,hb,ht,he⟩ := triangular_negative hk hm hn
    exact lt_of_not_ge (fun h => (g hw hb ht _ h).not_gt he)
  · intro h W hw hb _ l hl
    exact SN2.theorem6 hw hb (hl.trans_lt h)

/-- A single degree, not just a whole prefix. The restriction j≤mn
excludes the identically-zero degrees beyond the ambient dimension. -/
theorem exact_elementary_order (hk : 1≤k) (hm : k<m) (hn : k<n) (hj : j≤m*n) :
    (∀ (W : Op m n) (hw : W.IsHermitian), BlockPos k W → W.trace=1 →
      0≤elem hw.eigenvalues₀ univ j) ↔ j<(k+2).choose 2 := by
  constructor
  · intro h
    by_contra! hn'
    obtain ⟨W,hw,hb,ht,he⟩ := triangular_negative hk hm hn
    obtain ⟨V,hv,hb',ht',he'⟩ := raise_negative_witness hw hb ht he hn'
      (show j≤Fintype.card (Space m n) by simpa [Fintype.card_prod] using hj)
    exact (h V hv hb' ht').not_gt he'
  exact fun h _ hw hb _ => SN2.theorem6 hw hb h

/-- All lower elementary values are nonnegative and the very next one is
negative on the same normalized witness. -/
theorem exact_triangular_boundary (hk : 1≤k) (hm : k<m) (hn : k<n) :
    ∃ (W : Op m n) (hw : W.IsHermitian), BlockPos k W ∧ W.trace=1 ∧
      InGamma hw.eigenvalues₀ univ ((k+2).choose 2-1) ∧
      elem hw.eigenvalues₀ univ ((k+2).choose 2)<0 := by
  obtain ⟨W,hw,hb,ht,he⟩ := triangular_negative hk hm hn
  exact ⟨W,hw,hb,ht,SN2.theorem6_gamma hw hb,he⟩

theorem exact_purity_radius (hk : 1≤k) (hm : k<m) (hn : k<n) (c : ℝ) :
    (∀ (R : Op m n), R.PosSemidef → R.trace=1 → (R*R).trace.re≤c →
        ∀ U ∈ unitaryGroup (Space m n) ℂ, SchmidtLe k (U*R*Uᴴ)) ↔
    c≤1/((m*n - ((k+2).choose 2-1)+1 : ℕ):ℝ) := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨R,hr,ht,hf,hn'⟩ := theorem12_sharp hk hm hn hc
    have hs := h R hr ht hf.le 1 (one_mem _)
    exact hn' (by simpa using hs)
  · intro hc R hr ht hP
    apply theorem12 hk hm hn witnessCone_verified hr ht
    have h := (orders_valid hk hm hn).2
    have he : 1≤(k+2).choose 2 := by have := (orders_valid hk hm hn).1; omega
    have e : (((m*n - ((k+2).choose 2-1)+1 : ℕ):ℝ))=
        ((m*n:ℕ):ℝ)-((k+2).choose 2:ℕ)+2 := by
      push_cast [Nat.cast_sub h,Nat.cast_sub he]
      ring
    exact hP.trans (e ▸ hc)

end SN2.Weighted
