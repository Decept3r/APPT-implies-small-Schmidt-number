import SN2.Spectral
import SN2.Deletion
import SN2.LowOrders
import SN2.Swap

/-! Matrix-level reduction of Theorem 3. All outstanding inputs are
propositions and explicit arguments of the reduction. -/
open Matrix SN2.Polar
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace SN2
set_option maxHeartbeats 1400000

theorem gamma_top {D : ℕ} {x : Fin D → ℝ} (k : Fin D)
    (ht : ∑ i, x i = 1) (hg : InGamma x Finset.univ 5) :
    (∀ i : Tail k, x k + x i ≤ 1) ∧
    Nonempty (GammaFive (x k) (fun i : Tail k => x i)) := by
  have h1 : elem x Finset.univ 1 = 1 := by rw [elem_one,ht]
  have hd (i : Fin D) : InGamma x (Finset.univ.erase i) 4 :=
    InGamma.erase (Finset.mem_univ i) hg
  constructor
  · intro i
    have hi : i.val ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨i.property,Finset.mem_univ _⟩
    have h2 : InGamma x ((Finset.univ.erase k).erase i.val) 3 := InGamma.erase hi (hd k)
    rw [elem_step (Finset.mem_univ k) x 0,elem_step hi x 0,elem_zero,elem_zero] at h1
    linarith only [h1,h2 1 (by decide)]
  let f : Option (Tail k) → Fin D := fun o => o.elim k Subtype.val
  refine ⟨⟨elem x Finset.univ, fun r o => elem x (Finset.univ.erase (f o)) r,
    h1,fun i => elem_zero _ _, hg, fun r hr o => hd _ r (by omega), ?_, ?_⟩⟩
  · intro r _ o
    cases o with
    | none => exact elem_step (Finset.mem_univ k) x r
    | some i => exact elem_step (Finset.mem_univ i.val) x r
  · intro r _
    have h := elem_count x Finset.univ r
    rw [split_top k] at h
    exact h

/-- Only Theorem 6 for k = 2, in the dimensions needed by Section 4. -/
def OrderFiveInput : Prop :=
  ∀ {m n : ℕ}, 4 ≤ m → m ≤ n → ∀ {W : Op m n} (hw : W.IsHermitian),
    BlockPositiveTwo W → W.trace = 1 → ¬ W.PosSemidef →
    ∀ r : ℕ, 3 ≤ r → r ≤ 5 → 0 ≤ elem hw.eigenvalues₀ Finset.univ r

/-- Lemma 16, spectrum construction. The bottom slot is k.rev, c is
the reciprocal of the positive normalization eigenvalue. -/
def APPTTestsInput : Prop :=
  ∀ {m n : ℕ}, 4 ≤ m → m ≤ n → ∀ {ρ : Op m n} (ha : APPT ρ), ρ ≠ 0 →
    ∀ k : Index (Space m n), k.val = 0 →
    ∃ c : ℝ, 0 < c ∧
      Nonempty (StateData (Fin (m-1)) (Fin ((m-1).choose 2)) m
        (c*ha.1.isHermitian.eigenvalues₀ k.rev)
        (fun i : Tail k => c*ha.1.isHermitian.eigenvalues₀ i.val.rev))

/-- The dimension-three case cited at the start of Section 4. -/
def QutritInput : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ ρ : Op 3 n, APPT ρ → SchmidtLeTwo ρ

theorem large_of_inputs (g : OrderFiveInput) (p : APPTTestsInput)
    {m n : ℕ} (hm : 4 ≤ m) (hn : m ≤ n) {ρ : Op m n} (ha : APPT ρ) :
    SchmidtLeTwo ρ := by
  by_cases h0 : ρ = 0
  · rw [h0]; exact SchmidtLeTwo.zero
  apply duality ha.1
  intro W hw hb ht
  by_cases hp : W.PosSemidef
  · exact trace_product hp ha.1
  have hd : 0 < Fintype.card (Space m n) := by
    simp only [Space,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos (by omega) (by omega)
  let k : Index (Space m n) := ⟨0,hd⟩
  have htop (i : Index (Space m n)) : hw.eigenvalues₀ i ≤ hw.eigenvalues₀ k :=
    hw.eigenvalues₀_antitone (show k ≤ i from Nat.zero_le _)
  have htr : ∑ i, hw.eigenvalues₀ i = 1 := by rw [← trace_eigen hw,ht,Complex.one_re]
  have hk : 0 ≤ hw.eigenvalues₀ k := by
    by_contra! h
    have hsum := Finset.sum_nonpos (s := Finset.univ) (fun i _ => (htop i).trans h.le)
    linarith
  have hneg : ∃ i : Tail k, hw.eigenvalues₀ i < 0 := by
    by_contra! h
    apply hp
    apply hw.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Space m n))) :
      Index (Space m n) ≃ Space m n).symm i
    change 0 ≤ hw.eigenvalues₀ j
    by_cases e : j = k
    · rwa [e]
    · exact h ⟨j,e⟩
  have hg : InGamma hw.eigenvalues₀ Finset.univ 5 := by
    intro r hr
    by_cases h : r ≤ 2
    · exact gamma_two hw hb.product r h
    exact g hm hn hw hb ht hp r (by omega) hr
  obtain ⟨htwo,⟨G⟩⟩ := gamma_top k htr hg
  rw [split_top k] at htr
  let D : WitnessData m (hw.eigenvalues₀ k) (fun i : Tail k => hw.eigenvalues₀ i) :=
    ⟨htr,fun i => htop i,hk,hneg,htwo,G,trace_tail hw hb ht k hk⟩
  obtain ⟨c,hc,⟨A⟩⟩ := p hm hn ha h0 k rfl
  have hs := spectral_pairing (by exact_mod_cast hm) D A
  have hr := ha.1.isHermitian
  have h := opposite hr hw
  rw [pair_comm] at h
  apply le_trans _ h
  apply nonneg_of_mul_nonneg_right _ hc
  rw [split_top k, mul_add, Finset.mul_sum]
  simpa only [mul_assoc] using hs

theorem theorem3_of_inputs (q : QutritInput) (g : OrderFiveInput) (p : APPTTestsInput) :
    MainTheorem := by
  have ordered {m n : ℕ} (hmn : m ≤ n) {ρ : Op m n} (ha : APPT ρ) : SchmidtLeTwo ρ := by
    by_cases hm : m ≤ 2
    · exact small ha.1 (Or.inl hm)
    by_cases he : m = 3
    · subst m
      exact q hmn ρ ha
    exact large_of_inputs g p (by omega) hmn ha
  intro m n ρ ha U hu
  rcases le_total m n with h | h
  · exact ordered h (ha.conjugate hu)
  · exact (ordered h (ha.conjugate hu).swap).swap

end SN2
