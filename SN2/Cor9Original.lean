import SN2.PurityBound

/-! Corollary 9 on the original spectrum, with arbitrary many negative
coordinates including ties. No assumption about a separately clipped
witness or its eigenvalues is required. -/
open Finset Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2
variable {I : Type} [Fintype I] [DecidableEq I]

theorem cor9_original {x : I→ℝ} {s : ℕ} (hg : InGamma x univ s)
    (hd : s ≤ Fintype.card I) (k : I) (hk : ∀ i, x k ≤ x i) :
    (s:ℝ)*|x k| ≤ ∑ i ∈ univ.filter (fun i => 0<x i), min (x i) |x k| := by
  by_cases hn : x k < 0
  · let a := -(x k)
    have ha : 0<a := neg_pos.mpr hn
    let w (i:I) := max (x i) 0
    let v (i:I) := if i=k then x k else w i
    have hw i : 0≤w i := le_max_right _ _
    have hgv : InGamma v univ s := hg.coordinatewise (by
      intro i _; by_cases h:i=k
      · subst i; simp [v]
      · simpa [v,w,h] using le_max_left (x i) 0)
    have hk0 : w k=0 := max_eq_right hn.le
    have hvk : v k = -a := by simp [v,a]
    have hdel (q:ℕ) : elem w (univ.erase k) q=elem v (univ.erase k) q :=
      elem_congr_on (fun i hi => (ite_eq_right (mem_erase.mp hi).1).symm) q
    have hdel' (q:ℕ) : elem w univ q = elem v (univ.erase k) q := by
      cases q with
      | zero => simp
      | succ q => rw [elem_step (mem_univ k) w q,hk0,zero_mul,add_zero,hdel]
    have hs : (s:ℝ)*a ≤ ∑ i, min (w i) a := by
      cases s with
      | zero => simp; exact sum_nonneg (fun i _ => le_min (hw i) ha.le)
      | succ j =>
        have hh := cor9_clipped hw ha j (by
          intro r hr
          rw [hdel',hdel']
          have h := hgv (r+1) (by omega)
          rw [elem_step (mem_univ k) v r,hvk] at h
          linarith)
        simpa only [Nat.cast_succ] using hh
    rw [abs_of_neg hn]
    refine hs.trans_eq ?_
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : 0 < x i
    · simp [h,w,max_eq_left h.le,a]
    · simp [h,w,max_eq_right (le_of_not_gt h),a,hn.le]
  · have hkn := le_of_not_gt hn
    rw [abs_of_nonneg hkn]
    by_cases he : x k=0
    · simp [he]
      apply sum_nonneg
      intro i hi
      exact le_min (mem_filter.mp hi).2.le le_rfl
    · have hp : 0 < x k := lt_of_le_of_ne hkn (Ne.symm he)
      have hpos i : 0<x i := hp.trans_le (hk i)
      have he : univ.filter (fun i => 0<x i)=univ := by ext i; simp [hpos]
      rw [he]
      simp only [min_eq_right (hk _),sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hkn

namespace Weighted
variable {m n : ℕ}

/-- The statement for an actual Hermitian k-block-positive witness once
its (homogeneous) spectral Gårding bound has been established. -/
theorem cor9_native {W : Op m n} (hw : W.IsHermitian) {s : ℕ}
    (hg : InGamma hw.eigenvalues₀ univ s) (hd : s ≤ Fintype.card (Space m n))
    (j : Index (Space m n)) (hmin : ∀ i, i ≤ j) :
    (s:ℝ)*|hw.eigenvalues₀ j| ≤
      ∑ i ∈ univ.filter (fun i => 0<hw.eigenvalues₀ i), min (hw.eigenvalues₀ i) |hw.eigenvalues₀ j| :=
  cor9_original hg (by simpa using hd) j (fun i => hw.eigenvalues₀_antitone (hmin i))

/-- Witness-level form of Corollary 9. The sole general-k premise is the
positive-order assertion of Theorem 6 for this actual unnormalized witness.
In particular no data about replacing negative eigenvalues is a hypothesis. -/
theorem cor9_of_theorem6 {k : ℕ} (hk : 1≤k) (hm : k<m) (hn : k<n)
    {W : Op m n} (hw : W.IsHermitian) (hb : BlockPos k W)
    (g : ∀ {V : Op m n} (hv : V.IsHermitian), BlockPos k V →
      InGamma hv.eigenvalues₀ univ ((k+2).choose 2-1))
    (j : Index (Space m n)) (hmin : ∀ i, i ≤ j) :
    (((k+2).choose 2-1:ℕ):ℝ)*|hw.eigenvalues₀ j| ≤
      ∑ i ∈ univ.filter (fun i => 0<hw.eigenvalues₀ i), min (hw.eigenvalues₀ i) |hw.eigenvalues₀ j| :=
  cor9_native hw (g hw hb) (by simpa [Space] using (orders_valid hk hm hn).2) j hmin

end Weighted
end SN2
#print axioms SN2.cor9_original
#print axioms SN2.Weighted.cor9_of_theorem6
