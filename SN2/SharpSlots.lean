import SN2.TriangularSharpness
/-! Exact count and membership of the lower, tied diagonal, and free slots
of the sharpness subspace for every local embedding. -/
open Matrix Finset
noncomputable section
namespace SN2.Weighted
variable {m n k : ℕ}

def pairEmbed (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) :
    (Fin (k+2) × Fin (k+2)) ↪ Space m n :=
  ⟨fun p => (a p.1,b p.2),fun _ _ h => Prod.ext
    (a.injective (congrArg Prod.fst h)) (b.injective (congrArg Prod.snd h))⟩
def tailEmbed (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) :
    Fin (k+1) ↪ Space m n :=
  ⟨fun i => (a i.succ,b i.succ),fun _ _ h => Fin.succ_injective _ (a.injective (congrArg Prod.fst h))⟩
def loSlots (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) :=
  (minusSlots (k+2) (k+2)).map (pairEmbed a b)
def tailSlots (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) :=
  (Finset.univ : Finset (Fin (k+1))).map (tailEmbed a b)
def freeSlots (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) :=
  (loSlots a b ∪ tailSlots a b)ᶜ
def diagSlots (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) :=
  insert (a 0,b 0) (tailSlots a b)

@[simp] theorem lo_mem (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) (i j : Fin (k+2)) :
    (a i,b j)∈loSlots a b ↔ j < i := by
  change pairEmbed a b (i,j) ∈ _ ↔ _
  simp [loSlots,minusSlots]

@[simp] theorem tail_mem (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) (i j : Fin (k+2)) :
    (a i,b j)∈tailSlots a b ↔ i=j ∧ i≠0 := by
  constructor
  · intro hp
    obtain ⟨x,_,hp⟩ := Finset.mem_map.mp hp
    change (a x.succ,b x.succ)=(a i,b j) at hp
    have hi := a.injective (congrArg Prod.fst hp)
    have hj := b.injective (congrArg Prod.snd hp)
    exact ⟨hi.symm.trans hj,hi ▸ x.succ_ne_zero⟩
  · rintro ⟨rfl,h⟩
    obtain ⟨x,rfl⟩ := Fin.exists_succ_eq.mpr h
    exact Finset.mem_map.mpr ⟨x,mem_univ _,rfl⟩

@[simp] theorem free_mem (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) (i j : Fin (k+2)) :
    (a i,b j)∈freeSlots a b ↔ i < j ∨ (i=0 ∧ j=0) := by
  simp only [freeSlots,mem_compl,mem_union,lo_mem,tail_mem]
  rcases lt_trichotomy i j with h | h | h
  · simp [h,h.ne,not_lt_of_gt h]
  · subst j; simp
  · simp only [h,true_or,not_true_eq_false,not_lt_of_gt h,false_or,false_iff,not_and]
    rintro rfl rfl
    exact lt_irrefl _ h

@[simp] theorem diag_mem (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) (i j : Fin (k+2)) :
    (a i,b j)∈diagSlots a b ↔ i=j := by
  simp only [diagSlots,mem_insert,Prod.mk.injEq,a.injective.eq_iff,b.injective.eq_iff,tail_mem]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨h,_⟩)
    · rfl
    · exact h
  · rintro rfl
    by_cases hi : i=0 <;> simp [hi]

theorem tail_nonempty (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) :
    (tailSlots a b).Nonempty := by simp [tailSlots]
theorem diag_nonempty (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) :
    (diagSlots a b).Nonempty := insert_nonempty _ _

theorem free_disjoint_tail (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) :
    Disjoint (freeSlots a b) (tailSlots a b) := by
  apply disjoint_left.mpr
  intro p hp h
  exact (mem_compl.mp hp) (mem_union_right _ h)

theorem free_card (a : Fin (k+2) ↪ Fin m) (b : Fin (k+2) ↪ Fin n) :
    (freeSlots a b).card + 1 = m*n - ((k+3).choose 2 - 1) + 1 := by
  have hd : Disjoint (loSlots a b) (tailSlots a b) := by
    apply disjoint_left.mpr
    intro p hp ht
    obtain ⟨i,_,rfl⟩ := mem_map.mp ht
    change (a i.succ,b i.succ) ∈ loSlots a b at hp
    simpa using hp
  have hlo : (loSlots a b).card=(k+2).choose 2 := by simp [loSlots,minusSlots_card le_rfl]
  have ht : (tailSlots a b).card=k+1 := by simp [tailSlots]
  rw [freeSlots,card_compl,card_union_of_disjoint hd,hlo,ht,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have e : (k+3).choose 2=(k+2).choose 2+(k+2) := by
    rw [Nat.choose_succ_succ]; simp [Nat.add_comm]
  omega

end SN2.Weighted
