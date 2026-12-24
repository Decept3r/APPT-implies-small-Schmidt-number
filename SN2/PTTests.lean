import SN2.Bridges

/-! Concrete pure partial-transpose spectral tests used in Appendix A.
The labels are actual product coordinates. The construction does not
presume an eigenbasis or spectral assignment lemma for partial transpose. -/

open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace SN2
set_option maxHeartbeats 1200000
variable {m n : ℕ}

/-- In the m by m head, interchange the two coordinate values. Outside
the head, retain the genuine orthogonal spectator. -/
def headFlip (hm : m ≤ n) (p : Space m n) : Space m n :=
  if h : p.2.val < m then
    (⟨p.2.val,h⟩,⟨p.1.val,p.1.isLt.trans_le hm⟩)
  else p

theorem headFlip_involution (hm : m ≤ n) :
    Function.Involutive (headFlip hm) := by
  intro ⟨i,j⟩
  by_cases h : j.val < m
  · simp only [headFlip, h, ↓reduceDIte, i.isLt]
  · simp [headFlip,h]

theorem headFlip_head (hm : m ≤ n) (p : Space m n) (h : p.2.val < m) :
    (headFlip hm p).1.val = p.2.val ∧ (headFlip hm p).2.val = p.1.val := by
  simp [headFlip,h]

theorem headFlip_fixed (hm : m ≤ n) (p : Space m n) :
    headFlip hm p = p ↔ ¬ p.2.val < m ∨ p.1.val = p.2.val := by
  by_cases h : p.2.val < m
  · simp only [h,not_true_eq_false,false_or]
    constructor
    · intro e
      have v := (headFlip_head hm p h).1
      rw [e] at v
      exact v
    · intro e
      apply Prod.ext <;> apply Fin.ext
      · simp [headFlip,h,e]
      · simp [headFlip,h,e]
  · simp [headFlip,h]

def headSign (p : Space m n) : ℂ := if p.1.val < p.2.val then 1 else -1

theorem headSign_cases (p : Space m n) : headSign p = 1 ∨ headSign p = -1 := by
  unfold headSign
  split <;> simp

theorem headSign_flip (hm : m ≤ n) (p : Space m n) (hp : headFlip hm p ≠ p) :
    headSign (headFlip hm p) = -headSign p := by
  have h := not_or.mp (mt (headFlip_fixed hm p).2 hp)
  have h' := headFlip_head hm p (not_not.mp h.1)
  unfold headSign
  rw [h'.1,h'.2]
  rcases lt_or_gt_of_ne h.2 with e | e
  · simp [e,not_lt_of_gt e]
  · simp [e,not_lt_of_gt e]

private def unitCoefficient : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem coefficient_square : unitCoefficient * unitCoefficient = (1:ℂ)/2 := by
  unfold unitCoefficient
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1:ℝ)/2 := by
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]
  rw [← Complex.ofReal_mul,h,Complex.ofReal_div]; norm_num

private theorem coefficient_star : star unitCoefficient = unitCoefficient := by
  simp [unitCoefficient]

/-- Orthonormal product-coordinate basis with a real symmetric and
antisymmetric vector for each distinct two-cell exchange orbit. -/
def headBasis (hm : m ≤ n) (i : Space m n) : Space m n → ℂ :=
  if headFlip hm i = i then Pi.single i 1 else
    Pi.single i unitCoefficient + Pi.single (headFlip hm i) (headSign i * unitCoefficient)

private theorem sign_star (p : Space m n) : star (headSign p) = headSign p := by
  rcases headSign_cases p with e | e <;> simp [e]

theorem headBasis_orthonormal (hm : m ≤ n) (i j : Space m n) :
    star (headBasis hm i) ⬝ᵥ headBasis hm j = if i = j then 1 else 0 := by
  have hinv := headFlip_involution hm
  have hinj := hinv.injective
  by_cases hi : headFlip hm i = i <;> by_cases hj : headFlip hm j = j
  · simp [headBasis,hi,hj,Pi.star_single,Pi.single_apply,eq_comm]
  · have hne : i ≠ j := fun e => hj (e ▸ hi)
    have hne' : i ≠ headFlip hm j := by
      intro e
      apply hne
      calc
        i = headFlip hm i := hi.symm
        _ = j := by rw [e,hinv]
    simp [headBasis,hi,hj,Pi.star_single,Pi.single_apply,dotProduct_add,hne,hne',Ne.symm hne,Ne.symm hne']
  · have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
    have hne' : headFlip hm i ≠ j := by
      intro e
      apply hne
      calc
        i = headFlip hm (headFlip hm i) := (hinv i).symm
        _ = j := by rw [e,hj]
    simp [headBasis,hi,hj,Pi.star_single,Pi.single_apply,add_dotProduct,hne,hne',Ne.symm hne,Ne.symm hne']
  · by_cases e : i = j
    · subst j
      rcases headSign_cases i with hsgn | hsgn <;>
        simp [headBasis,hi,Pi.star_single,Pi.single_apply,star_add,add_dotProduct,dotProduct_add,
          coefficient_star,hsgn,hi,Ne.symm hi,coefficient_square] <;> norm_num
    · by_cases f : headFlip hm i = j
      · have g : headFlip hm j = i := by rw [← f,hinv]
        have hsign : headSign j = -headSign i := by rw [← f]; exact headSign_flip hm i hi
        rcases headSign_cases i with hsgn | hsgn <;>
          simp [headBasis,hi,hj,Pi.star_single,Pi.single_apply,star_add,add_dotProduct,dotProduct_add,
            coefficient_star,e,Ne.symm e,f,g,hsign,hsgn] <;> ring
      · have g : headFlip hm j ≠ i := by
          intro g
          apply f
          rw [← g,hinv]
        have hff : headFlip hm i ≠ headFlip hm j := fun h => e (hinj h)
        simp [headBasis,hi,hj,Pi.star_single,Pi.single_apply,star_add,add_dotProduct,dotProduct_add,
          e,Ne.symm e,f,Ne.symm f,g,Ne.symm g,hff,Ne.symm hff]


/-- Actual Schmidt-diagonal vector, padded by existing Bob coordinates. -/
def schmidtVector (z : Fin m → ℝ) (i : Space m n) : ℂ :=
  if i.1.val = i.2.val then (z i.1 : ℂ) else 0

def headWeight (hm : m ≤ n) (z : Fin m → ℝ) (i : Space m n) : ℝ :=
  if h : i.2.val < m then z i.1 * z ⟨i.2.val,h⟩ else 0

theorem headWeight_flip (hm : m ≤ n) (z : Fin m → ℝ) (i : Space m n) :
    headWeight hm z (headFlip hm i) = headWeight hm z i := by
  rcases i with ⟨i,j⟩
  by_cases h : j.val < m
  · simp [headWeight,headFlip,h,mul_comm]
  · simp [headWeight,headFlip,h]

theorem pt_entry (hm : m ≤ n) (z : Fin m → ℝ) (i j : Space m n) :
    (partialTranspose (proj (schmidtVector z : Space m n → ℂ))) i j =
      if j = headFlip hm i then (headWeight hm z i : ℂ) else 0 := by
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  by_cases h : k.val < m
  · by_cases h1 : i.val = l.val <;> by_cases h2 : j.val = k.val
    · have e : (j,l) = headFlip hm (i,k) := by
        simp only [headFlip,h,↓reduceDIte]
        exact Prod.ext (Fin.ext h2) (Fin.ext h1.symm)
      rw [if_pos e]
      simp [partialTranspose,proj,vecMulVec_apply,schmidtVector,Pi.star_apply,headWeight,h,h1,h2,e,
        Complex.ofReal_mul, show j = ⟨k.val,h⟩ from Fin.ext h2]
    · have e : (j,l) ≠ headFlip hm (i,k) := by
        intro e
        exact h2 (by simpa [headFlip,h] using congrArg (fun p : Space m n => p.1.val) e)
      simp [partialTranspose,proj,vecMulVec_apply,schmidtVector,Pi.star_apply,headWeight,h,h1,h2,e]
    · have e : (j,l) ≠ headFlip hm (i,k) := by
        intro e
        exact h1 (by simpa [headFlip,h] using (congrArg (fun p : Space m n => p.2.val) e).symm)
      simp [partialTranspose,proj,vecMulVec_apply,schmidtVector,Pi.star_apply,headWeight,h,h1,h2,e]
    · have e : (j,l) ≠ headFlip hm (i,k) := by
        intro e
        exact h1 (by simpa [headFlip,h] using (congrArg (fun p : Space m n => p.2.val) e).symm)
      simp [partialTranspose,proj,vecMulVec_apply,schmidtVector,Pi.star_apply,headWeight,h,h1,h2,e]
  · have h2 : j.val ≠ k.val := by omega
    simp [partialTranspose,proj,vecMulVec_apply,schmidtVector,Pi.star_apply,headWeight,h,h2]

theorem pt_single (hm : m ≤ n) (z : Fin m → ℝ) (i : Space m n) (c : ℂ) :
    (partialTranspose (proj (schmidtVector z : Space m n → ℂ))) *ᵥ Pi.single i c =
      Pi.single (headFlip hm i) ((headWeight hm z i : ℂ)*c) := by
  funext j
  rw [mulVec_single]
  change (partialTranspose (proj (schmidtVector z : Space m n → ℂ))) j i * c = _
  rw [pt_entry hm]
  have h := headFlip_involution hm
  by_cases e : j = headFlip hm i
  · subst j
    rw [h,if_pos rfl,headWeight_flip,Pi.single_eq_same]
  · have e' : i ≠ headFlip hm j := by
      intro g
      exact e (by rw [g,h])
    rw [if_neg e',zero_mul,Pi.single_eq_of_ne e]

/-- Each actual head basis vector receives its signed product price;
retained spectators receive zero. -/
def ptPrice (hm : m ≤ n) (z : Fin m → ℝ) (i : Space m n) : ℝ :=
  if headFlip hm i = i then headWeight hm z i
  else if i.1.val < i.2.val then headWeight hm z i else -headWeight hm z i

theorem headBasis_eigen (hm : m ≤ n) (z : Fin m → ℝ) (i : Space m n) :
    (partialTranspose (proj (schmidtVector z : Space m n → ℂ))) *ᵥ headBasis hm i =
      (ptPrice hm z i : ℂ) • headBasis hm i := by
  have hinv := headFlip_involution hm
  by_cases h : headFlip hm i = i
  · rw [headBasis,if_pos h,pt_single hm,h,ptPrice,if_pos h]
    funext j
    by_cases e : j = i <;> simp [e,Pi.single_apply]
  · rw [headBasis,if_neg h,mulVec_add,pt_single hm,pt_single hm,hinv,headWeight_flip,ptPrice,if_neg h]
    by_cases hh : i.1.val < i.2.val
    all_goals
      funext j
      by_cases e : j = i
      · subst j
        simp [headSign,hh,Pi.single_apply,h,Ne.symm h]
        <;> ring
      · by_cases e' : j = headFlip hm i
        · subst j
          simp [headSign,hh,Pi.single_apply,h,Ne.symm h]
          <;> ring
        · simp [headSign,hh,Pi.single_apply,e,e',Ne.symm e,Ne.symm e']

theorem headBasis_price (hm : m ≤ n) (z : Fin m → ℝ) (i : Space m n) :
    quad (partialTranspose (proj (schmidtVector z : Space m n → ℂ))) (headBasis hm i) =
      ptPrice hm z i := by
  rw [quad,headBasis_eigen,dotProduct_smul,headBasis_orthonormal,if_pos rfl,smul_eq_mul]
  simp

/-- Appendix A's arbitrary assignment of genuine partial-transpose prices
to every spectral index. The same original state supplies all assignments. -/
theorem basisTests_ptPrice {a : Index (Space m n) → ℝ} (hm : m ≤ n)
    (ha : BasisTests m n a) (z : Fin m → ℝ)
    (f : Index (Space m n) ≃ Space m n) :
    0 ≤ ∑ i, a i * ptPrice hm z (f i) := by
  have h := ha (fun i => headBasis hm (f i)) (by
    intro i j
    rw [headBasis_orthonormal]
    simp [f.injective.eq_iff]) (schmidtVector z)
  simpa only [headBasis_price] using h

end SN2
