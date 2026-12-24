import SN2.SharpProjector
import SN2.SharpSlots
/-! Explicit arbitrarily small physical perturbations of the maximally mixed
state on the triangular support. -/
open Matrix Finset SN2.Polar
open scoped MatrixOrder ComplexOrder Topology
noncomputable section
namespace SN2.Weighted
variable {I : Type} [Fintype I] [DecidableEq I] {m n k : ℕ}

def normalizedFace (F T : Finset I) : Mat I :=
  (((F.card:ℝ)+1)⁻¹) • faceProj F T

theorem normface_pos (F T : Finset I) : (normalizedFace F T).PosSemidef :=
  (faceProj_pos _ _).smul (by positivity)

theorem normface_trace (F T : Finset I) (h : T.Nonempty) : (normalizedFace F T).trace=1 := by
  rw [normalizedFace,trace_smul,faceProj_trace _ _ h,Complex.real_smul]
  push_cast
  field_simp

theorem normface_purity {F T : Finset I} (ht : T.Nonempty) (hd : Disjoint F T) :
    tr (normalizedFace F T*normalizedFace F T)=1/((F.card:ℝ)+1) := by
  rw [normalizedFace,Matrix.smul_mul,Matrix.mul_smul,faceProj_idempotent ht hd,trs,trs]
  have h : tr (faceProj F T)=(F.card:ℝ)+1 := by simp [tr,faceProj_trace _ _ ht]
  rw [h]
  field_simp

def mixedFace (F T D : Finset I) (t : ℝ) : Mat I :=
  (1-t) • normalizedFace F T + t • flatAtom D

theorem mix_pos (F T D : Finset I) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    (mixedFace F T D t).PosSemidef :=
  ((normface_pos F T).smul (sub_nonneg.mpr ht')).add ((flat_pos D).smul ht)

theorem mix_trace (F T D : Finset I) (ht : T.Nonempty) (hd : D.Nonempty) (t : ℝ) :
    (mixedFace F T D t).trace=1 := by
  simp [mixedFace,trace_smul,normface_trace _ _ ht,flat_trace _ hd,Complex.real_smul]

theorem small_mixture {F T D : Finset I} (ht : T.Nonempty) (hd : Disjoint F T)
    {c : ℝ} (hc : 1/((F.card:ℝ)+1)<c) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ tr (mixedFace F T D t*mixedFace F T D t)<c := by
  let f := fun t : ℝ => tr (mixedFace F T D t*mixedFace F T D t)
  have cont : Continuous f := by unfold f tr mixedFace; fun_prop
  have hf : f 0<c := by simpa [f,mixedFace,normface_purity ht hd] using hc
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), f t<c := cont.continuousAt.eventually_lt continuousAt_const hf
  obtain ⟨e,he,hen⟩ := Metric.eventually_nhds_iff.mp ev
  let t := min (e/2) 1
  have ht' : 0<t := lt_min (by linarith) zero_lt_one
  refine ⟨t,ht',min_le_right _ _,hen (y:=t) ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos ht']
  exact (min_le_left _ _).trans_lt (by linarith)

variable (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n)

theorem tailVec_face : indicatorVec (tailSlots a b)∈triangularFace a b := by
  constructor
  · intro i j hij; simp [indicatorVec,hij.ne']
  · intro i hi; simp [indicatorVec,hi]

theorem diagVec_face : indicatorVec (diagSlots a b)∈triangularFace a b := by
  constructor
  · intro i j hij; simp [indicatorVec,hij.ne']
  · intro i hi; simp [indicatorVec]

theorem flat_action_face {T : Finset (Space m n)} (hh : indicatorVec T∈triangularFace a b)
    (v : Space m n→ℂ) : flatAtom T *ᵥ v ∈ triangularFace a b := by
  rw [flatAtom,smul_mulVec,proj,vecMulVec_mulVec,op_smul_eq_smul]
  exact (triangularFace a b).smul_mem (((T.card:ℝ)⁻¹:ℝ):ℂ) ((triangularFace a b).smul_mem _ hh)

theorem mask_action (F : Finset I) (v : I→ℂ) (i : I) :
    (diagMask F *ᵥ v) i = if i∈F then v i else 0 := by
  simp [diagMask,indicatorVec,Matrix.mulVec,dotProduct,diagonal_apply,ite_mul]

theorem freeMask_face (v : Space m n→ℂ) : diagMask (freeSlots a b) *ᵥ v∈triangularFace a b := by
  constructor
  · intro i j hij; simp only [mask_action,free_mem,not_lt_of_gt hij,false_or]
    have h : ¬(i=0 ∧ j=0) := by rintro ⟨rfl,rfl⟩; exact lt_irrefl _ hij
    simp [h]
  · intro i hi
    simp [mask_action,hi]

theorem mixed_range (t : ℝ) :
    (mixedFace (freeSlots a b) (tailSlots a b) (diagSlots a b) t).mulVecLin.range≤triangularFace a b := by
  rintro z ⟨v,rfl⟩
  change mixedFace _ _ _ _ *ᵥ v∈_
  simp only [mixedFace,normalizedFace,faceProj,add_mulVec,smul_mulVec]
  let S := triangularFace a b
  exact S.add_mem (S.smul_mem ((1-t:ℝ):ℂ) (S.smul_mem _ (S.add_mem (freeMask_face a b v)
    (flat_action_face a b (tailVec_face a b) v)))) (S.smul_mem (t:ℂ) (flat_action_face a b (diagVec_face a b) v))

theorem mixed_offdiag (t : ℝ) :
    mixedFace (freeSlots a b) (tailSlots a b) (diagSlots a b) t (a 0,b 0) (a 1,b 1) =
      (t:ℂ) * (((diagSlots a b).card:ℂ)⁻¹) := by
  have hn : (a 0,b 0)≠(a 1,b 1) := by
    intro h; exact Fin.zero_ne_one (a.injective (congrArg Prod.fst h))
  simp [mixedFace,normalizedFace,faceProj,diagMask,flatAtom,proj,indicatorVec,
    Matrix.diagonal_apply,hn,vecMulVec_apply,Complex.real_smul]

/-- Optimality in Theorem 12: no higher purity threshold can guarantee even
ordinary Schmidt number at most r, hence cannot guarantee absolute Schmidt
number at most r. No Theorem 6 or Gårding assertion is assumed. -/
theorem theorem12_sharp {r : ℕ} (hr : 1≤r) (hm : r < m) (hn : r < n) {c : ℝ}
    (hc : 1/((m*n - ((r+2).choose 2-1)+1:ℕ):ℝ) < c) :
    ∃ W : Op m n, W.PosSemidef ∧ W.trace=1 ∧ tr (W*W)<c ∧ ¬ SchmidtLe r W := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  let a : Fin (k+2) ↪ Fin m := Fin.castLEEmb (by omega)
  let b : Fin (k+2) ↪ Fin n := Fin.castLEEmb (by omega)
  let F := freeSlots a b
  let T := tailSlots a b
  let D := diagSlots a b
  have hx : 1/((F.card:ℝ)+1) < c := by
    have he : (F.card:ℝ)+1= ((m*n - ((k+3).choose 2-1)+1:ℕ):ℝ) := by
      exact_mod_cast free_card a b
    rw [he];exact hc
  obtain ⟨t,ht,h1,hp⟩ := small_mixture (D:=D) (tail_nonempty a b) (free_disjoint_tail a b) hx
  refine ⟨mixedFace F T D t,mix_pos _ _ _ ht.le h1,mix_trace _ _ _ (tail_nonempty a b) (diag_nonempty a b) t,hp,?_⟩
  intro hs
  have hz := eq11 hs (mixed_range a b t)
  rw [mixed_offdiag] at hz
  have htt : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  have hdd : ((diagSlots a b).card:ℂ)≠0 := by exact_mod_cast (diag_nonempty a b).card_pos.ne'
  exact (mul_ne_zero htt (inv_ne_zero hdd)) hz

end SN2.Weighted
