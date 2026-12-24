import SN2.Boards
import Mathlib.Data.Fintype.Card

/-! Combinatorial highest-weight obstruction in every exterior degree.
Each occupied cell's coordinate excess counts the missing earlier cells
in its column or row. Zero total excess is exactly the genuine Young-board
condition, without an appeal to dominance of conjugate partitions. -/
noncomputable section
namespace SN2.Ferrers
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {m n : ℕ}

def earlier {d k : ℕ} (p : J → Space d k) (t : J) : Finset J :=
  univ.filter fun u => (p u).1 < (p t).1 ∧ (p u).2=(p t).2

def earlierEmb {d k : ℕ} (p : J → Space d k) (hp : Function.Injective p) (t : J) :
    ↥(earlier p t) ↪ Fin (p t).1.val where
  toFun u := ⟨(p u).1.val,(mem_filter.mp u.property).2.1⟩
  inj' := fun u v e => Subtype.ext (hp (Prod.ext (Fin.ext (congrArg (Fin.val (n:=(p t).1.val)) e))
    ((mem_filter.mp u.property).2.2.trans (mem_filter.mp v.property).2.2.symm)))

theorem earlier_le (p : J → Space m n) (hp : Function.Injective p) (t : J) :
    (earlier p t).card ≤ (p t).1.val := by
  simpa using Fintype.card_le_of_injective _ (earlierEmb p hp t).injective

theorem full_iff (p : J → Space m n) (hp : Function.Injective p) (t : J) :
    (earlier p t).card = (p t).1.val ↔ ∀ a : Fin m, a < (p t).1 → ∃ u, p u=(a,(p t).2) := by
  let e := earlierEmb p hp t
  have h : e.toFun.Surjective ↔ ∀ a : Fin m, a<(p t).1 → ∃ u, p u=(a,(p t).2) := by
    constructor
    · intro he a ha
      obtain ⟨u,h'⟩ := he ⟨a.val,ha⟩
      exact ⟨u.val,Prod.ext (Fin.ext (congrArg (Fin.val (n:=(p t).1.val)) h')) (mem_filter.mp u.property).2.2⟩
    · intro h a
      let i : Fin m := ⟨a.val,a.isLt.trans (p t).1.isLt⟩
      obtain ⟨u,hu⟩ := h i (show i<(p t).1 from a.isLt)
      refine ⟨⟨u,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,?_⟩
      · rw [hu]; exact ⟨a.isLt,rfl⟩
      · exact Fin.ext (congrArg (fun z : Space m n => z.1.val) hu)
  rw [← h]
  have hc := Fintype.bijective_iff_injective_and_card (f:=e)
  simp only [Fintype.card_coe,Fintype.card_fin] at hc
  constructor
  · intro hcard; exact (hc.mpr ⟨e.injective,hcard⟩).2
  · intro hsur; exact (hc.mp ⟨e.injective,hsur⟩).2

def defect (p : J → Space m n) : ℕ :=
  (∑ t, ((p t).1.val - (earlier p t).card)) +
  (∑ t, ((p t).2.val - (earlier (fun u => (p u).swap) t).card))

theorem defect_zero_iff (p : J → Space m n) (hp : Function.Injective p) :
    defect p=0 ↔ Board (univ.image p) := by
  let q := fun u => (p u).swap
  have hq : Function.Injective q := Prod.swap_injective.comp hp
  have eq : defect p=0 ↔
      (∀ t, (earlier p t).card=(p t).1.val) ∧ (∀ t,(earlier q t).card=(p t).2.val) := by
    simp only [defect,Nat.add_eq_zero_iff,Finset.sum_eq_zero_iff_of_nonneg (fun (_:J) _ => Nat.zero_le _),
      mem_univ,forall_const,Nat.sub_eq_zero_iff_le]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨fun t => le_antisymm (earlier_le p hp t) (h t),
        fun t => le_antisymm (earlier_le q hq t) (k t)⟩
    · rintro ⟨h,k⟩; exact ⟨fun t => (h t).ge,fun t => (k t).ge⟩
  rw [eq]
  constructor
  · rintro ⟨a,b⟩ _ hi z hz hw
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    obtain ⟨u,hu⟩ : ∃ u,p u=(z.1,(p t).2) := by
      rcases lt_or_eq_of_le hz with h|h
      · exact (full_iff p hp t).mp (a t) _ h
      · exact ⟨t,Prod.ext h.symm rfl⟩
    have hu1 : (p u).1=z.1 := by rw [hu]
    have h2 : z.2≤(p u).2 := by rw [hu]; exact hw
    rcases lt_or_eq_of_le h2 with lt|he
    · obtain ⟨v,hv⟩ := (full_iff q hq u).mp (b u) z.2 lt
      refine mem_image.mpr ⟨v,mem_univ _,Prod.ext ?_ ?_⟩
      · exact (congrArg Prod.snd hv).trans hu1
      · exact congrArg Prod.fst hv
    · exact mem_image.mpr ⟨u,mem_univ _,Prod.ext hu1 he.symm⟩
  · intro hb
    constructor
    · intro t; apply (full_iff p hp t).mpr
      intro a ha
      rcases mem_image.mp (hb _ (mem_image.mpr ⟨t,mem_univ _,rfl⟩)
        (a,(p t).2) ha.le le_rfl) with ⟨u,_,hu⟩
      exact ⟨u,hu⟩
    · intro t; apply (full_iff q hq t).mpr
      intro b hb'
      rcases mem_image.mp (hb _ (mem_image.mpr ⟨t,mem_univ _,rfl⟩)
        ((p t).1,b) le_rfl hb'.le) with ⟨u,_,hu⟩
      exact ⟨u,congrArg Prod.swap hu⟩

end SN2.Ferrers
