import SN2.WickQuadrature

/-! Independent finite coordinates and the complex Wick rule. Matching means
a genuine permutation of the original occurrence set, not a formal coefficient
or a count inferred from a numerical quadrature. -/
namespace SN2.Wick
open Finset
noncomputable section
variable {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J]

def fiberCount (x : J → κ) (i : κ) : ℕ := Fintype.card {j // x j=i}

def matchEquiv (x y : J → κ) :
    {e : Equiv.Perm J // ∀ j, y (e j)=x j} ≃
      (∀ k : κ, {j // x j=k} ≃ {j // y j=k}) where
  toFun e k := {
    toFun := fun j => ⟨e.1 j, (e.2 j).trans j.property⟩
    invFun := fun j => ⟨e.1.symm j, by rw [← e.2, Equiv.apply_symm_apply]; exact j.property⟩
    left_inv := fun j => Subtype.ext (e.1.symm_apply_apply _)
    right_inv := fun j => Subtype.ext (e.1.apply_symm_apply _) }
  invFun v := ⟨Equiv.ofFiberEquiv v, Equiv.ofFiberEquiv_map v⟩
  left_inv e := by apply Subtype.ext; ext j; rfl
  right_inv v := by
    funext k; ext j; rcases j with ⟨j,rfl⟩; rfl

theorem match_card (x y : J → κ) :
    Fintype.card {e : Equiv.Perm J // ∀ j, y (e j)=x j} =
    ∏ i, if fiberCount x i = fiberCount y i then (fiberCount x i).factorial else 0 := by
  rw [Fintype.card_congr (matchEquiv x y), Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs with h
  · exact Fintype.card_equiv (Fintype.equivOfCardEq h)
  · apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun e => h (Fintype.card_congr e)⟩

theorem prod_by_count (x : J → κ) (t : κ → ℂ) :
    (∏ j, t (x j)) = ∏ i, t i ^ fiberCount x i := by
  rw [← Fintype.prod_fiberwise' x t]
  simp [fiberCount]

def jointWeight (a : κ → Atom) : ℝ := ∏ i, weight (a i)

theorem jointWeight_nonneg (a : κ → Atom) : 0 ≤ jointWeight a :=
  Finset.prod_nonneg fun i _ => (weight_pos _).le

theorem coord_wick (x y : J → κ) (bound : Fintype.card J ≤ 5) :
    (∑ a : κ → Atom, (jointWeight a : ℂ) *
      (∏ j, point (a (x j))) * (∏ j, star (point (a (y j))))) =
    (Fintype.card {e : Equiv.Perm J // ∀ j, y (e j)=x j} : ℂ) := by
  classical
  have hb (v : J → κ) (i : κ) : fiberCount v i ≤ 5 :=
    (Fintype.card_subtype_le _).trans bound
  have he (a : κ → Atom) : (jointWeight a : ℂ) *
      (∏ j, point (a (x j))) * (∏ j, star (point (a (y j)))) =
      ∏ i, ((weight (a i) : ℂ) * point (a i)^(fiberCount x i) *
        (star (point (a i)))^(fiberCount y i)) := by
    rw [prod_by_count x (fun i => point (a i)),prod_by_count y (fun i => star (point (a i)))]
    simp [jointWeight,Finset.prod_mul_distrib]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun (i : κ) (z : Atom) => (weight z:ℂ)*point z^(fiberCount x i)*(star (point z))^(fiberCount y i))]
  simp_rw [moment (hb x _) (hb y _)]
  rw [match_card,Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp_all

end
end SN2.Wick
