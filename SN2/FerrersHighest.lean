import SN2.FerrersCasimir
import Mathlib.GroupTheory.Perm.Sign

/-! A fixed-row-weight exterior highest vector is the genuine alternating
orbit of one Young board. This is a statement about the actual word
amplitudes, rather than merely a multiplicity count. -/
noncomputable section
namespace SN2.Ferrers
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {m n : ℕ}

def rows (p : J → Space m n) (i : Fin m) : Finset J := univ.filter fun t => (p t).1=i
def colsAt (S : Finset (Space m n)) (i : Fin m) : Finset (Fin n) := univ.filter fun j => (i,j)∈S

theorem rows_eq_card (p : J → Space m n) (hp : Function.Injective p) (i:Fin m) :
    (colsAt (univ.image p) i).card=(rows p i).card := by
  have h : colsAt (univ.image p) i = (rows p i).image fun t => (p t).2 := by
    ext j
    change (j∈univ.filter fun j => (i,j)∈univ.image p) ↔ _
    rw [mem_filter]; simp only [mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t,by simp [rows,ht],by rw [ht]⟩
    · rintro ⟨t,ht,hj⟩
      exact ⟨t,Prod.ext ((mem_filter.mp ht).2) hj⟩
  rw [h]; apply card_image_of_injOn; intro t ht u hu e
  apply hp; exact Prod.ext ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm) e

theorem board_eq_of_rows {S T : Finset (Space m n)} (hS : Board S) (hT : Board T)
    (hc : ∀ i,(colsAt S i).card=(colsAt T i).card) : S=T := by
  have sub {U V : Finset (Space m n)} (hU : Board U) (hV : Board V)
      (hc' : ∀ i, (colsAt U i).card=(colsAt V i).card) : U⊆V := by
    rintro ⟨i,j⟩ hij; by_contra hn
    have subs : colsAt V i ⊆ colsAt U i := by
      intro j' hj'
      have hv : (i,j')∈V := (mem_filter.mp hj').2
      have hj : j'<j := lt_of_not_ge fun ha => hn (hV _ hv _ le_rfl ha)
      exact mem_filter.mpr ⟨mem_univ _,hU _ hij _ le_rfl hj.le⟩
    have eq := Finset.eq_of_subset_of_card_le subs ((hc' i).le)
    have hu : j∈colsAt U i := mem_filter.mpr ⟨mem_univ _,hij⟩
    rw [← eq] at hu
    exact hn (mem_filter.mp hu).2
  exact Subset.antisymm (sub hS hT hc) (sub hT hS fun i => (hc i).symm)

theorem alt_inj {f : (J → Space m n) → ℂ} (hf : Alt f) {p : J → Space m n}
    (hn : f p ≠ 0) : Function.Injective p := by
  intro x y h; by_contra hne
  have eq : p∘Equiv.swap x y=p := by
    funext i; by_cases e : i=x
    · subst i; simpa using h.symm
    by_cases e' : i=y
    · subst i; simpa using h
    simp [Equiv.swap_apply_of_ne_of_ne e e']
  have h' := hf p x y hne
  rw [eq] at h'
  exact hn (by linear_combination h'/2)

theorem alt_perm {f : (J → Space m n) → ℂ} (hf : Alt f) (p : J → Space m n)
    (σ : Equiv.Perm J) :
    f (p∘σ) = (Equiv.Perm.sign σ : ℤ) * f p := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap σ i j hij ih =>
    change f ((p∘σ)∘Equiv.swap i j) = _
    rw [hf (p∘σ) i j hij,ih,map_mul,Equiv.Perm.sign_swap hij]
    simp

/-- Two genuine nonzero coefficients of a joint raising-killed exterior
amplitude with a fixed row weight differ only by slot permutation. -/
theorem common_board {f : (J → Space m n) → ℂ} (hf : Alt f)
    (hr : ∀ a b, a<b → ∀ q, raiseRow f a b q = 0)
    (hc : ∀ a b, a<b → ∀ q, raiseRow (fun v => f (swapShore v)) a b q=0)
    {p q : J → Space m n} (hp : f p ≠ 0) (hq : f q ≠ 0)
    (hw : ∀ i,(rows p i).card=(rows q i).card) :
    univ.image p=univ.image q := by
  have hi := alt_inj hf hp; have hj := alt_inj hf hq
  apply board_eq_of_rows (highest_support _ hi f hf hr hc hp) (highest_support _ hj f hf hr hc hq)
  intro i; rw [rows_eq_card _ hi,rows_eq_card _ hj,hw]

theorem perm_of_image (p q : J → Space m n) (hp : Function.Injective p) (hq : Function.Injective q)
    (e : univ.image p=univ.image q) : ∃ σ : Equiv.Perm J, q = p∘σ := by
  classical
  have exists_t (u:J) : ∃ t,p t=q u := by
    have z : q u ∈ univ.image p := e.symm ▸ mem_image.mpr ⟨u,mem_univ _,rfl⟩
    simpa using z
  choose g hg using exists_t
  have gi : Function.Injective g := by
    intro u v huv; apply hq; rw [← hg u,← hg v,huv]
  exact ⟨Equiv.ofBijective g ((Finite.injective_iff_bijective).mp gi),funext fun i => (hg i).symm⟩

/-- The actual indexed exterior coordinate vector is supported on a single
Young-board basis element. The indexing may choose arbitrary enumerations. -/
theorem highest_single {I : Type} [DecidableEq I] (w : I → J → Space m n)
    (hw : Function.Injective fun i => univ.image (w i)) {v : I → ℂ} (hn : v≠0)
    (f : (J → Space m n) → ℂ) (hf : Alt f) (hval : ∀ i, f (w i)=v i)
    (hr : ∀ a b, a<b → ∀ q, raiseRow f a b q = 0)
    (hc : ∀ a b, a<b → ∀ q, raiseRow (fun u => f (swapShore u)) a b q=0)
    (weight : Fin m → ℕ) (hweight : ∀ p, f p≠0 → ∀ i,(rows p i).card=weight i) :
    ∃ i, v i≠0 ∧ Board (univ.image (w i)) ∧ v=Pi.single i (v i) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h; exact hn (funext h)
  have hfi : f (w i)≠0 := by rwa [hval]
  refine ⟨i,hi,highest_support _ (alt_inj hf hfi) _ hf hr hc hfi,?_⟩
  funext j; by_cases hj : j=i
  · subst j; simp
  rw [Pi.single_eq_of_ne hj]
  by_contra hj'
  have hfj : f (w j)≠0 := by rwa [hval]
  exact hj (hw (common_board hf hr hc hfj hfi (fun a => (hweight _ hfj a).trans (hweight _ hfi a).symm)))

end SN2.Ferrers
