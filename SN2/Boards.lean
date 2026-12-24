import SN2.Trace
import Mathlib.Tactic.FinCases

/-! Theorem 6, the determinant on a Young diagram. For at most five
cells a down-set is covered by two rows, two columns, or a row and a
column. Local changes of coordinates need not be unitary here. -/
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace SN2
set_option maxHeartbeats 1400000
variable {m n : ℕ}

def Board (s : Finset (Space m n)) : Prop :=
  ∀ a ∈ s, ∀ b : Space m n, b.1 ≤ a.1 → b.2 ≤ a.2 → b ∈ s

theorem cover {s : Finset (Space m n)} (hd : Board s) (hs : s.card ≤ 5) :
    (∀ a ∈ s, a.1.val < 2) ∨ (∀ a ∈ s, a.2.val < 2) ∨
      (∀ a ∈ s, a.1.val = 0 ∨ a.2.val = 0) := by
  by_contra! h
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩,c,hc,hc1,hc2⟩ := h
  have hm : 2 < m := by omega
  have hn : 2 < n := by omega
  let tri := {p : Fin 3 × Fin 3 // p.1.val+p.2.val ≤ 2}
  let f : tri → Space m n := fun p =>
    (⟨p.val.1.val, by omega⟩, ⟨p.val.2.val, by omega⟩)
  have hf (p : tri) : f p ∈ s := by
    have hp := p.property
    by_cases h1 : p.val.1.val = 0
    · apply hd b hb <;> simp only [f,Fin.le_def] <;> omega
    by_cases h2 : p.val.2.val = 0
    · apply hd a ha <;> simp only [f,Fin.le_def] <;> omega
    apply hd c hc <;> simp only [f,Fin.le_def] <;> omega
  have hi : Function.Injective (fun p => (⟨f p,hf p⟩ : s)) := by
    intro p q he
    have e : f p = f q := congrArg Subtype.val he
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg (fun x => x.1.val) e))
      (Fin.ext (congrArg (fun x => x.2.val) e)))
  have hcard := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,show Fintype.card tri = 6 by decide] at hcard
  omega

theorem board_rank (hm : 3 ≤ m) (hn : 3 ≤ n)
    {s : Finset (Space m n)} (hd : Board s) (hs : s.card ≤ 5)
    {x : Space m n → ℂ} (hx : ∀ p, p ∉ s → x p = 0) : RankLeTwo x := by
  let i₀ : Fin m := ⟨0,by omega⟩
  let i₁ : Fin m := ⟨1,by omega⟩
  let j₀ : Fin n := ⟨0,by omega⟩
  let j₁ : Fin n := ⟨1,by omega⟩
  rcases cover hd hs with h | h | h
  · refine ⟨Pi.single i₀ 1,Pi.single i₁ 1,fun j => x (i₀,j),fun j => x (i₁,j),fun i j => ?_⟩
    have hne : i₀ ≠ i₁ := by simp [i₀,i₁]
    by_cases a : i = i₀
    · simp [a,hne]
    by_cases b : i = i₁
    · simp [b,Ne.symm hne]
    have hz : (i,j) ∉ s := by
      intro he
      have hi : i.val < 2 := h _ he
      have ha : i.val ≠ 0 := fun e => a (Fin.ext e)
      have hb : i.val ≠ 1 := fun e => b (Fin.ext e)
      omega
    simp [a,b,hx _ hz]
  · refine ⟨fun i => x (i,j₀),fun i => x (i,j₁),Pi.single j₀ 1,Pi.single j₁ 1,fun i j => ?_⟩
    have hne : j₀ ≠ j₁ := by simp [j₀,j₁]
    by_cases a : j = j₀
    · simp [a,hne]
    by_cases b : j = j₁
    · simp [b,Ne.symm hne]
    have hz : (i,j) ∉ s := by
      intro he
      have hj : j.val < 2 := h _ he
      have ha : j.val ≠ 0 := fun e => a (Fin.ext e)
      have hb : j.val ≠ 1 := fun e => b (Fin.ext e)
      omega
    simp [a,b,hx _ hz]
  · refine ⟨Pi.single i₀ 1,fun i => if i = i₀ then 0 else x (i,j₀),
      fun j => x (i₀,j),Pi.single j₀ 1,fun i j => ?_⟩
    by_cases a : i = i₀
    · simp [a]
    by_cases b : j = j₀
    · simp [a,b]
    have hz : (i,j) ∉ s := by
      intro he
      exact (h _ he).elim (fun e => a (Fin.ext e)) (fun e => b (Fin.ext e))
    simp [a,b,hx _ hz]

def productVec (u : Fin m → ℂ) (v : Fin n → ℂ) (p : Space m n) := u p.1*v p.2

theorem local_rank (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    {x : Space m n → ℂ} (hx : RankLeTwo x) : RankLeTwo ((A ⊗ₖ B) *ᵥ x) := by
  have e (u : Fin m → ℂ) (v : Fin n → ℂ) :
      (A ⊗ₖ B) *ᵥ productVec u v = productVec (A *ᵥ u) (B *ᵥ v) := by
    funext p
    simp only [productVec,mulVec,dotProduct,kroneckerMap_apply,Fintype.sum_prod_type,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨a,c,b,d,h⟩ := hx
  have he : x = productVec a b + productVec c d := funext fun p => h p.1 p.2
  rw [he,mulVec_add,e,e]
  exact ⟨A *ᵥ a,A *ᵥ c,B *ᵥ b,B *ᵥ d,fun _ _ => rfl⟩

def boardMap (s : Finset (Space m n))
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Space m n) s ℂ := (A ⊗ₖ B).submatrix id Subtype.val

theorem board_det {W : Op m n} (hw : W.IsHermitian) (hb : BlockPositiveTwo W)
    (hm : 3 ≤ m) (hn : 3 ≤ n) {s : Finset (Space m n)}
    (hd : Board s) (hs : s.card ≤ 5)
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ ((boardMap s A B)ᴴ * W * boardMap s A B).det.re := by
  let L := boardMap s A B
  suffices (Lᴴ*W*L).PosSemidef from (Complex.nonneg_iff.mp this.det_nonneg).1
  apply positive_functional (isHermitian_conjTranspose_mul_mul _ hw)
  intro x
  rw [pair_proj,quad,Matrix.mul_assoc]
  let y : Space m n → ℂ := fun p => if h : p ∈ s then x ⟨p,h⟩ else 0
  have hr := board_rank hm hn hd hs (x := y) (by intro p hp; simp [y,hp])
  have he : L *ᵥ x = (A ⊗ₖ B) *ᵥ y := by
    funext p
    simp only [mulVec,dotProduct,L,boardMap,submatrix_apply,id_eq]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ s) (by intro i _ hi; simp [y,hi]),
      Finset.sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
    simp [y]
    all_goals infer_instance
  have h := hb _ (local_rank A B hr)
  rw [← he,quad,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc] at h
  simpa only [mulVec_mulVec,Matrix.mul_assoc] using h

end SN2
