import SN2.Boards
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The arbitrary-k staircase part of the manuscript's Theorem 6. This
does not assert the as-yet-unbuilt all-orders Schur/Howe identity. -/
open Matrix Finset
namespace SN2
noncomputable section
variable {m n k : ℕ}

/-- Every finite Young diagram below the sharp triangular size threshold
is covered by at most k initial rows and columns, also in narrow rectangles. -/
theorem young_staircase_cover {s : Finset (Space m n)} (hd : Board s)
    (hs : s.card < (k+2).choose 2) :
    ∃ a b : ℕ, a ≤ m ∧ b ≤ n ∧ a+b ≤ k ∧ ∀ p ∈ s, p.1.val<a ∨ p.2.val<b := by
  by_cases hm : m ≤ k
  · exact ⟨m,0,le_rfl,Nat.zero_le _,by omega,fun p _ => Or.inl p.1.isLt⟩
  by_cases hn : n ≤ k
  · exact ⟨0,n,Nat.zero_le _,le_rfl,by omega,fun p _ => Or.inr p.2.isLt⟩
  by_contra! h
  let X := {p : Fin (k+2) × Fin (k+2) // p.1 < p.2}
  let f : X → Space m n := fun z =>
    (⟨z.val.1.val, by have e:=z.val.2.isLt; have g:=z.property; change _ < _ at g; omega⟩,
      ⟨k+1-z.val.2.val,by have g:=z.property; change _ < _ at g; omega⟩)
  have hf (z : X) : f z ∈ s := by
    have e : z.val.1.val < z.val.2.val := z.property
    have l := z.val.2.isLt
    obtain ⟨p,hp,h1,h2⟩ := h z.val.1.val (k+1-z.val.2.val) (by omega) (by omega) (by omega)
    exact hd p hp (f z) h1 h2
  have hi : Function.Injective (fun z => (⟨f z,hf z⟩ : s)) := by
    intro z w e
    have g : f z=f w := congrArg Subtype.val e
    have g1 := congrArg (fun p : Space m n => p.1.val) g
    have g2 := congrArg (fun p : Space m n => p.2.val) g
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext g1
    · apply Fin.ext
      change k+1-z.val.2.val=k+1-w.val.2.val at g2
      have l := z.val.2.isLt; have l' := w.val.2.isLt; omega
  have hc := Fintype.card_le_of_injective _ hi
  have ecard : Fintype.card X=(k+2).choose 2 := by
    change Fintype.card {p : Fin (k+2) × Fin (k+2) // p.1<p.2} = _
    rw [Fintype.card_subtype]
    simpa using (Fintype.card_product_filter_lt (α := Fin (k+2)))
  rw [ecard,Fintype.card_coe] at hc
  omega

/-- Exact matrix rank bound for support on an a-row/b-column cover. -/
theorem rank_le_rowcol {a b : ℕ} (ha : a ≤ m) (hb : b ≤ n)
    (X : Matrix (Fin m) (Fin n) ℂ) (hX : ∀ i j, a ≤ i.val → b ≤ j.val → X i j=0) :
    X.rank ≤ a+b := by
  let A : Matrix (Fin m) (Fin a ⊕ Fin b) ℂ := fun i t =>
    Sum.elim (fun u : Fin a => if i=Fin.castLE ha u then 1 else 0)
      (fun v : Fin b => if i.val<a then 0 else X i (Fin.castLE hb v)) t
  let B : Matrix (Fin a ⊕ Fin b) (Fin n) ℂ := fun t j =>
    Sum.elim (fun u : Fin a => X (Fin.castLE ha u) j)
      (fun v : Fin b => if j=Fin.castLE hb v then 1 else 0) t
  have h : A*B=X := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_sum_type]
    simp only [A,B,Sum.elim_inl,Sum.elim_inr,ite_mul,
      one_mul,zero_mul,mul_ite,mul_one,mul_zero]
    by_cases hi : i.val<a
    · let u : Fin a := ⟨i.val,hi⟩
      have e (z : Fin a) : i=Fin.castLE ha z ↔ z=u :=
        ⟨fun h => Fin.ext (congrArg Fin.val h).symm, by rintro rfl; exact Fin.ext rfl⟩
      simp [hi,e,u]
    · have e (z : Fin a) : i≠Fin.castLE ha z :=
        fun h => hi ((congrArg Fin.val h).trans_lt z.isLt)
      by_cases hj : j.val<b
      · let v : Fin b := ⟨j.val,hj⟩
        have d (z : Fin b) : j=Fin.castLE hb z ↔ z=v :=
          ⟨fun h => Fin.ext (congrArg Fin.val h).symm, by rintro rfl; exact Fin.ext rfl⟩
        simp [hi,e,d,v]
      · have d (z : Fin b) : j≠Fin.castLE hb z :=
          fun h => hj ((congrArg Fin.val h).trans_lt z.isLt)
        simp [e,d,hX i j (by omega) (by omega)]
  rw [← h]
  exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width A)

theorem young_support_rank {s : Finset (Space m n)} (hd : Board s)
    (hs : s.card < (k+2).choose 2) (X : Matrix (Fin m) (Fin n) ℂ)
    (hX : ∀ i j, (i,j) ∉ s → X i j=0) : X.rank ≤ k := by
  obtain ⟨a,b,ha,hb,hk,c⟩ := young_staircase_cover hd hs
  apply le_trans (rank_le_rowcol ha hb X _) hk
  intro i j hi hj
  apply hX
  intro h
  exact (c _ h).elim (Nat.not_lt_of_ge hi) (Nat.not_lt_of_ge hj)
def coefficient (x : Space m n → ℂ) : Matrix (Fin m) (Fin n) ℂ := fun i j => x (i,j)

open scoped Kronecker MatrixOrder ComplexOrder in
theorem coefficient_local (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (x : Space m n → ℂ) : coefficient ((A ⊗ₖ B) *ᵥ x) = A * coefficient x * Bᵀ := by
  ext i j
  simp only [coefficient,mulVec,dotProduct,kroneckerMap_apply,Fintype.sum_prod_type,mul_apply,
    transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _; ring

def RankBlockPositive (k : ℕ) (W : Op m n) : Prop :=
  ∀ x, (coefficient x).rank ≤ k → 0 ≤ quad W x

open scoped Kronecker MatrixOrder ComplexOrder in
/-- Direct arbitrary-k analogue of the sample-level nonnegative determinant
half of Theorem 6, requiring neither a unitary nor a nonsingular local map. -/
theorem young_staircase_det {s : Finset (Space m n)} (hd : Board s)
    (hs : s.card < (k+2).choose 2) (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (W : Op m n) (hw : W.IsHermitian)
    (hb : RankBlockPositive k W) :
    0 ≤ ((boardMap s A B)ᴴ * W * boardMap s A B).det.re := by
  let L := boardMap s A B
  suffices (Lᴴ*W*L).PosSemidef from (Complex.nonneg_iff.mp this.det_nonneg).1
  apply positive_functional (isHermitian_conjTranspose_mul_mul _ hw)
  intro x
  let y : Space m n → ℂ := fun p => if h : p ∈ s then x ⟨p,h⟩ else 0
  have he : L *ᵥ x=(A ⊗ₖ B) *ᵥ y := by
    funext p
    simp only [mulVec,dotProduct,L,boardMap,submatrix_apply,id_eq]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ s) (by intro i _ hi; simp [y,hi]),
      Finset.sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
    simp [y]
    all_goals infer_instance
  have hy := young_support_rank hd hs (coefficient y) (by intro i j h; simp [coefficient,y,h])
  have hL : (coefficient (L *ᵥ x)).rank ≤ k := by
    rw [he,coefficient_local]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hy)
  have hh := hb _ hL
  rw [pair_proj,quad,Matrix.mul_assoc]
  rw [quad,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc] at hh
  simpa only [mulVec_mulVec,Matrix.mul_assoc] using hh

def sharpStair (k : ℕ) : Finset (Space (k+1) (k+1)) :=
  univ.filter fun p => p.1.val+p.2.val≤k

theorem sharpStair_board (k : ℕ) : Board (sharpStair k) := by
  intro a ha b h1 h2
  simp only [sharpStair,mem_filter,mem_univ,true_and] at ha ⊢
  exact (Nat.add_le_add h1 h2).trans ha

theorem sharpStair_card (k : ℕ) : (sharpStair k).card=(k+2).choose 2 := by
  let e : (sharpStair k) ≃ {p : Fin (k+2) × Fin (k+2) // p.1 < p.2} := {
    toFun := fun z => by
      have h := (mem_filter.mp z.property).2
      exact ⟨(⟨z.val.1.val,by have l:=z.val.1.isLt; omega⟩,
        ⟨k+1-z.val.2.val,by omega⟩),by
            change z.val.1.val < k+1-z.val.2.val; omega⟩
    invFun := fun z => by
      have h : z.val.1.val<z.val.2.val := z.property
      have l:=z.val.2.isLt
      exact ⟨(⟨z.val.1.val,by omega⟩,⟨k+1-z.val.2.val,by omega⟩),
        mem_filter.mpr ⟨mem_univ _,by change z.val.1.val+(k+1-z.val.2.val)≤k; omega⟩⟩
    left_inv := by
      intro z; apply Subtype.ext; apply Prod.ext
      · rfl
      · apply Fin.ext; change k+1-(k+1-z.val.2.val)=z.val.2.val; have l:=z.val.2.isLt; omega
    right_inv := by
      intro z; apply Subtype.ext; apply Prod.ext
      · rfl
      · apply Fin.ext; change k+1-(k+1-z.val.2.val)=z.val.2.val; have l:=z.val.2.isLt; omega }
  rw [← Fintype.card_coe, Fintype.card_congr e,Fintype.card_subtype]
  simpa using (Fintype.card_product_filter_lt (α := Fin (k+2)))

/-- At the very next cardinality the rank bound can fail: the entire
anti-diagonal permutation matrix lies on the staircase. -/
theorem sharpStair_rank (k : ℕ) :
    ∃ X : Matrix (Fin (k+1)) (Fin (k+1)) ℂ, X.rank=k+1 ∧
      ∀ i j, (i,j) ∉ sharpStair k → X i j=0 := by
  let X := (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℂ).submatrix (Equiv.refl _) Fin.revPerm
  refine ⟨X,?_,?_⟩
  · simp only [X,rank_submatrix,rank_one,Fintype.card_fin]
  · intro i j h
    have hh : i≠Fin.revPerm j := by
      rintro rfl
      apply h
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change k+1-(j.val+1)+j.val ≤ k
      have g:=j.isLt; omega
    change i≠j.rev at hh
    simp [X,submatrix_apply,Matrix.one_apply,hh]
end
end SN2
