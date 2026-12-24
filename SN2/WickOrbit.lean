import SN2.WickDeterminant

/-! Genuine local-orbit moment, in the symmetric-group convolution coordinates. -/
noncomputable section
namespace SN2.Wick
open Finset Matrix
open scoped Matrix
variable {m n : ℕ} {J R C : Type}
variable [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

def mixWord (e f : Equiv.Perm J) (x : J → Space m n) (i : J) : Space m n :=
  ((x (e i)).1,(x (f i)).2)
def M (W : Op m n) (e f : Equiv.Perm J) : ℂ :=
  ∑ x : J → Space m n, ∏ i, W (x i) (mixWord e f x i)
def stable (v : J → R) (e : Equiv.Perm J) : Prop := ∀ i, v (e i)=v i
def stabs (v : J → R) := Finset.univ.filter fun e : Equiv.Perm J => ∀ i, v (e i)=v i

theorem pre_as_sum (W : Op m n) (row : J → R) (col : J → C) (π : Equiv.Perm J)
    (x y : J → Space m n) :
    preMoment W row col π x y = ∑ e : Equiv.Perm J, ∑ f : Equiv.Perm J,
      if (∀ i, row (π (e i))=row i) ∧ (∀ i, col (π (f i))=col i) ∧ y=mixWord e f x
      then (∏ i, W (x i) (y i)) else 0 := by
  unfold preMoment
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro e _
  apply sum_congr rfl; intro f _
  let A : Prop := ∀ i, ((x (e i)).1,row (π (e i)))=((y i).1,row i)
  let B : Prop := ∀ i, ((x (f i)).2,col (π (f i)))=((y i).2,col i)
  have iffAB : A ∧ B ↔ (∀ i, row (π (e i))=row i) ∧
      (∀ i, col (π (f i))=col i) ∧ y=mixWord e f x := by
    constructor
    · rintro ⟨h,k⟩
      exact ⟨fun i => congrArg Prod.snd (h i),fun i => congrArg Prod.snd (k i),
        funext fun i => Prod.ext (congrArg Prod.fst (h i)).symm (congrArg Prod.fst (k i)).symm⟩
    · rintro ⟨h,k,rfl⟩
      exact ⟨fun i => Prod.ext rfl (h i),fun i => Prod.ext rfl (k i)⟩
  simp only [← iffAB]
  change _ * (if A then 1 else 0) * (if B then 1 else 0) = _
  by_cases a : A <;> by_cases b : B <;> simp [a,b]

theorem summed_pre (W : Op m n) (row : J → R) (col : J → C) (π : Equiv.Perm J) :
    (∑ x : J → Space m n, ∑ y, preMoment W row col π x y) =
      ∑ σ ∈ stabs row, ∑ τ ∈ stabs col, M W (π⁻¹*σ) (π⁻¹*τ) := by
  classical
  let pred (e f : Equiv.Perm J) := (∀ i, row (π (e i))=row i) ∧
    ∀ i, col (π (f i))=col i
  let F (x y : J → Space m n) (e f : Equiv.Perm J) : ℂ :=
    if pred e f ∧ y=mixWord e f x then ∏ i, W (x i) (y i) else 0
  have S (x y : J → Space m n) : preMoment W row col π x y = ∑ e, ∑ f, F x y e f := by
    simp only [pre_as_sum,F,pred,and_assoc]
  have single (x : J → Space m n) (e f : Equiv.Perm J) :
      (∑ y : J → Space m n, F x y e f) =
      if pred e f then ∏ i, W (x i) (mixWord e f x i) else 0 := by
    by_cases h : pred e f <;> simp [F,h]
  let H (e f : Equiv.Perm J) := if pred e f then M W e f else 0
  have collapse (e f : Equiv.Perm J) :
      (∑ x : J → Space m n, ∑ y : J → Space m n, F x y e f) = H e f := by
    simp_rw [single]
    by_cases h : pred e f <;> simp [h,H,M]
  simp_rw [S]
  calc
    _ = ∑ e, ∑ f, ∑ x, ∑ y, F x y e f := by
      rw [Finset.sum_comm (f := fun x y => ∑ e, ∑ f, F x y e f)]
      simp_rw [Finset.sum_comm (f := fun x e => ∑ f, F x _ e f)]
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro e _
      simp_rw [Finset.sum_comm (f := fun x f => F x _ e f)]
      rw [Finset.sum_comm]; apply sum_congr rfl; intro f _
      rw [Finset.sum_comm]
    _ = ∑ e, ∑ f, H e f := by simp_rw [collapse]
    _ = _ := by
      let u := Equiv.mulLeft (π⁻¹)
      have uapp (g : Equiv.Perm J) : u g = π⁻¹*g := rfl
      rw [← Equiv.sum_comp u (fun e => ∑ f, H e f)]
      simp_rw [← Equiv.sum_comp u (fun f => H _ f)]
      simp only [uapp,H,pred,← Equiv.Perm.mul_apply, mul_inv_cancel_left,
        stabs,Finset.sum_filter]
      apply sum_congr rfl; intro σ _
      by_cases h : ∀ i, row (σ i)=row i <;> simp [h]

theorem finite_board_convolution (W : Op m n) (row : J → R) (col : J → C)
    (hb : Fintype.card J ≤ 5) :
    avg (AKey m R) (fun a => avg (AKey n C) (fun b =>
      ((sampled row col a b)ᴴ * W * sampled row col a b).det)) =
      ∑ π : Equiv.Perm J, ((π.sign:ℤ):ℂ) *
       ∑ σ ∈ stabs row, ∑ τ ∈ stabs col, M W (π⁻¹*σ) (π⁻¹*τ) := by
  rw [finite_orbit_det _ _ _ hb]
  simp_rw [summed_pre]

theorem M_conj (W : Op m n) (u e f : Equiv.Perm J) :
    M W (u*e*u⁻¹) (u*f*u⁻¹) = M W e f := by
  classical
  let h : (J → Space m n) ≃ (J → Space m n) := Equiv.arrowCongr u (Equiv.refl _)
  unfold M
  rw [← Equiv.sum_comp h]
  apply sum_congr rfl; intro x _
  rw [← Equiv.prod_comp u]
  simp [h,Equiv.arrowCongr,mixWord,Equiv.Perm.mul_apply]

end SN2.Wick
