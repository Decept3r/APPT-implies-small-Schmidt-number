import SN2.WickOrbit
import SN2.YoungSamples
import SN2.YoungConvolution
import SN2.PrincipalMinors

/-! Unconditional order-three, -four and -five positivity for 2-block-positive
Hermitian matrices. This file uses the actual positive cubature on rectangular
local sample matrices; no Haar disintegration or representation-theoretic
hypothesis is imported. -/
open Matrix Finset
noncomputable section
namespace SN2
open YoungFinite Wick
variable {m n r : ℕ}

theorem boardAverage_eq_response (hr : 3 ≤ r) (hr' : r ≤ 5) (s : Shape r)
    (hs : s ∈ shapes r) (W : Op m n) :
    boardAverage W s = localSum (Wick.M W) s := by
  have hrow : Wick.stabs (rowLabel s) = stab s.row := by
    ext g
    simp only [Wick.stabs,mem_filter,mem_univ,true_and,mem_stab]
    exact forall_congr' fun t => labels_row hr hr' hs _ _
  have hcol : Wick.stabs (colLabel s) = stab s.col := by
    ext g
    simp only [Wick.stabs,mem_filter,mem_univ,true_and,mem_stab]
    exact forall_congr' fun t => labels_col hr hr' hs _ _
  unfold boardAverage
  rw [finite_board_convolution _ _ _ (by simpa using hr')]
  simp only [hrow,hcol,localSum,zsmul_eq_mul]

theorem young_spectral_identity (hr : 3 ≤ r) (hr' : r ≤ 5)
    (W : Op m n) :
    ((shapes r).map (fun s => ((s.dim:ℤ)^2) • boardAverage W s)).sum =
      (r.factorial:ℂ)^2 * ∑ s ∈ (univ : Finset (Space m n)).powersetCard r,
        (W.submatrix (Subtype.val : s → Space m n) (Subtype.val : s → Space m n)).det := by
  let F := Wick.M (J := Fin r) W
  have hcl : ConjPair F := fun g k u => M_conj W u g k
  have hc := young_convolution hr hr' F hcl
  have hw : (∑ k : G r, (k.sign:ℤ) • F k k) =
      (r.factorial:ℂ) * ∑ s ∈ (univ : Finset (Space m n)).powersetCard r,
        (W.submatrix (Subtype.val : s → Space m n) (Subtype.val : s → Space m n)).det := by
    simpa only [F,Wick.M,mixWord,Prod.mk.eta,Units.smul_def] using permutation_word_sum W r
  rw [hw,zsmul_eq_mul] at hc
  have hm : (shapes r).map (fun s => ((s.dim:ℤ)^2) • boardAverage W s) =
      (shapes r).map (fun s => ((s.dim:ℤ)^2) • localSum F s) := by
    apply List.map_congr_left
    intro s hs
    rw [boardAverage_eq_response hr hr' s hs]
  rw [hm,hc]
  push_cast
  ring

/-- All three higher-order inequalities needed in the paper, on every cut. -/
theorem gamma_three_to_five {W : Op m n} (hw : W.IsHermitian)
    (hb : BlockPositiveTwo W) (hr : 3 ≤ r) (hr' : r ≤ 5) :
    0 ≤ elem hw.eigenvalues₀ univ r := by
  classical
  by_cases hdim : r ≤ Fintype.card (Space m n)
  · have nonnel (l : List (Shape r)) (h : ∀ s ∈ l, s ∈ shapes r) :
        0 ≤ (l.map (fun s => ((s.dim : ℤ)^2) • boardAverage W s)).sum.re := by
      induction l with
      | nil => simp
      | cons a l ih =>
        have h₁ := boardAverage_nonneg hr hr' a (h a (by simp)) W hw hb
        have h₂ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
        simp only [List.map_cons,List.sum_cons,Complex.add_re]
        apply add_nonneg _ h₂
        rw [zsmul_eq_mul]
        have e : (((a.dim:ℤ)^2 : ℤ):ℂ) = (((a.dim:ℝ)^2 : ℝ):ℂ) := by norm_cast
        rw [e,Complex.re_ofReal_mul]
        exact mul_nonneg (sq_nonneg _) h₁
    have h := nonnel (shapes r) (fun _ hs => hs)
    rw [young_spectral_identity hr hr' W] at h
    have cf : (r.factorial:ℂ)^2 = (((r.factorial:ℝ)^2 : ℝ):ℂ) := by norm_cast
    rw [cf,Complex.re_ofReal_mul,Complex.re_sum] at h
    rw [elem_eq_sum_minors hw r hdim]
    exact nonneg_of_mul_nonneg_right h (sq_pos_of_pos (by exact_mod_cast Nat.factorial_pos r))
  · have hlt : (univ : Finset (Index (Space m n))).card < r := by simpa using Nat.lt_of_not_ge hdim
    simp [elem,Finset.powersetCard_eq_empty.mpr hlt]

theorem orderFive_verified : OrderFiveInput := by
  intro m n _ _ W hw hb _ _ r hr hr'
  exact gamma_three_to_five hw hb hr hr'

end SN2
