import SN2.OrderFive
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Identification of the rectangular finite sample with actual square
local transformations of a Young board, and the exact zero on a narrow
side where a single row or column has more labels than its dimension. -/
noncomputable section
namespace SN2.Wick
open Matrix Finset YoungFinite
open scoped Matrix Kronecker

variable {r m n : ℕ}
def GridProof (s : Shape r) : Prop :=
  (∀ i j, (s.row i = s.row j ∧ s.col i = s.col j) → i=j) ∧
  (∀ i (a b : Fin r), a.val≤s.row i → b.val≤s.col i →
    ∃ j, s.row j = a.val ∧ s.col j = b.val) ∧
  ((∃ i, 4 ≤ s.row i) → ∀ j, s.col j=0) ∧ ((∃ i,4 ≤ s.col i) → ∀ j, s.row j=0)
instance (s : Shape r) : Decidable (GridProof s) := by unfold GridProof; infer_instance
private theorem grid3 : ∀ j:Fin sh3.length, GridProof sh3[j] := by decide +kernel
private theorem grid4 : ∀ j:Fin sh4.length, GridProof sh4[j] := by decide +kernel
private theorem grid5 : ∀ j:Fin sh5.length, GridProof sh5[j] := by decide +kernel
theorem goodGrid (hl : 3≤r) (hu : r≤5) {s : Shape r} (hs : s ∈ shapes r) : GridProof s := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hs
  subst s
  obtain e | e | e : r=3 ∨ r=4 ∨ r=5 := by omega
  · subst r; exact grid3 ⟨i,hi⟩
  · subst r; exact grid4 ⟨i,hi⟩
  · subst r; exact grid5 ⟨i,hi⟩

def Fits (m n : ℕ) (s : Shape r) := ∀ i, s.row i<m ∧ s.col i<n
instance (s : Shape r) : Decidable (Fits m n s) := by unfold Fits; infer_instance

def cell {s : Shape r} (h : Fits m n s) (i : Fin r) : Space m n :=
  (⟨s.row i,(h i).1⟩,⟨s.col i,(h i).2⟩)
def cellBoard {s : Shape r} (h : Fits m n s) : Finset (Space m n) := univ.image (cell h)
theorem cellInj {s : Shape r} (h : Fits m n s) (g : GridProof s) : Function.Injective (cell h) :=
  fun i j e => g.1 i j ⟨congrArg (fun p : Space m n => p.1.val) e,
     congrArg (fun p : Space m n => p.2.val) e⟩

def cellEquiv {s : Shape r} (h : Fits m n s) (g : GridProof s) : Fin r ≃ cellBoard h :=
  Equiv.ofBijective (fun i => ⟨cell h i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ e => cellInj h g (congrArg Subtype.val e),fun p => by
      rcases mem_image.mp p.property with ⟨j,_,e⟩
      exact ⟨j,Subtype.ext e⟩⟩

theorem cell_good {s : Shape r} (hl : 3≤r) (hu : r≤5) (hs : s ∈ shapes r)
    (h : Fits m n s) : Board (cellBoard h) ∧ (cellBoard h).card=r := by
  have g := goodGrid hl hu hs
  refine ⟨?_,by simpa using (Fintype.card_congr (cellEquiv h g)).symm⟩
  rintro _ ha p hp hq
  rcases mem_image.mp ha with ⟨i,_,rfl⟩
  have b := (cut_and_labels hl hu s hs).2 i
  obtain ⟨k,hk,hl'⟩ := g.2.1 i ⟨p.1.val,lt_of_le_of_lt hp b.1⟩
    ⟨p.2.val,lt_of_le_of_lt hq b.2⟩ hp hq
  exact mem_image.mpr ⟨k,mem_univ _,Prod.ext (Fin.ext hk) (Fin.ext hl')⟩

def squareLocal (d : ℕ) (a : AKey d (Fin 6) → Atom) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => point (a (i,label j.val))

theorem fit_det {s : Shape r} (h : Fits m n s) (g : GridProof s) (W : Op m n)
    (a : AKey m (Fin 6) → Atom) (b : AKey n (Fin 6) → Atom) :
    ((sampled (rowLabel s) (colLabel s) a b)ᴴ*W*sampled (rowLabel s) (colLabel s) a b).det =
     ((boardMap (cellBoard h) (squareLocal m a) (squareLocal n b))ᴴ * W *
       boardMap (cellBoard h) (squareLocal m a) (squareLocal n b)).det := by
  let c := cellEquiv h g
  let T := boardMap (cellBoard h) (squareLocal m a) (squareLocal n b)
  have he : sampled (rowLabel s) (colLabel s) a b = T.submatrix id c := rfl
  rw [he, ← det_submatrix_equiv_self c (Tᴴ*W*T)]
  congr 1

theorem rank_factor_zero {d : ℕ} (T : Matrix (Space m n) (Fin d) ℂ)
    (B : Matrix (Fin d) (Fin r) ℂ) (W : Op m n) (hd : d<r) :
    ((T*B)ᴴ * W * (T*B)).det=0 := by
  by_contra h
  have e := Matrix.rank_of_det_ne_zero h
  have hle : ((T*B)ᴴ * W * (T*B)).rank ≤ d :=
    (rank_mul_le_right _ _).trans ((rank_mul_le_right _ _).trans (by simpa using B.rank_le_card_height))
  simp only [Fintype.card_fin] at e
  omega

theorem notFit_det {s : Shape r} (hm : 4≤m) (hn : m≤n) (hl : 3≤r) (hu : r≤5)
    (hs : s ∈ shapes r) (h : ¬Fits m n s) (W : Op m n)
    (a : AKey m (Fin 6) → Atom) (b : AKey n (Fin 6) → Atom) :
    ((sampled (rowLabel s) (colLabel s) a b)ᴴ*W*sampled (rowLabel s) (colLabel s) a b).det = 0 := by
  unfold Fits at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have g := goodGrid hl hu hs
  have bound := (cut_and_labels hl hu s hs).2 i
  by_cases ha : m ≤ s.row i
  · have allc := g.2.2.1 ⟨i,hm.trans ha⟩
    let T : Matrix (Space m n) (Fin m) ℂ := fun p k =>
      if k=p.1 then point (b (p.2,label 0)) else 0
    let A : Matrix (Fin m) (Fin r) ℂ := fun k j => point (a (k,rowLabel s j))
    have he : sampled (rowLabel s) (colLabel s) a b = T*A := by
      ext p j; rw [Matrix.mul_apply]; simp [T,A,sampled,colLabel,allc j,ite_mul,mul_comm]
    rw [he]; exact rank_factor_zero _ _ _ (by omega)
  · have hb : n ≤ s.col i := by omega
    have allr := g.2.2.2 ⟨i,(hm.trans hn).trans hb⟩
    let T : Matrix (Space m n) (Fin n) ℂ := fun p k =>
      if k=p.2 then point (a (p.1,label 0)) else 0
    let B : Matrix (Fin n) (Fin r) ℂ := fun k j => point (b (k,colLabel s j))
    have he : sampled (rowLabel s) (colLabel s) a b = T*B := by
      ext p j; rw [Matrix.mul_apply]; simp [T,B,sampled,rowLabel,allr j,ite_mul,mul_comm]
    rw [he]; exact rank_factor_zero _ _ _ (by omega)

end SN2.Wick
