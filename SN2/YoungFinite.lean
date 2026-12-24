import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fin.VecNotation

/-! Finite central Young-row/column calculation for the exterior board formula. -/
namespace SN2.YoungFinite
open Finset Equiv
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
abbrev G (r : ℕ) := Equiv.Perm (Fin r)
structure Shape (r : ℕ) where
  row : Fin r → ℕ
  col : Fin r → ℕ
  dim : ℕ

def perms (r : ℕ) : Finset (G r) := permsOfFinset Finset.univ

theorem perms_eq (r : ℕ) : perms r = Finset.univ := by
  ext g
  simp [perms, mem_perms_of_finset_iff]

def stab {r : ℕ} (v : Fin r → ℕ) : Finset (G r) :=
  (perms r).filter fun g => ∀ t, v (g t) = v t

@[simp] theorem mem_stab {r : ℕ} (v : Fin r → ℕ) (g : G r) :
    g ∈ stab v ↔ ∀ t, v (g t) = v t := by simp [stab,perms_eq]

def groupList (r : ℕ) : List (G r) := permsOfList (List.ofFn id)
def stabList {r : ℕ} (v : Fin r → ℕ) : List (G r) :=
  (groupList r).filter fun g => decide (∀ t, v (g t) = v t)
abbrev Key := Multiset ℕ
abbrev Entry := Key × ℤ
def terms {r : ℕ} (s : Shape r) : List Entry :=
  (stabList s.row).flatMap fun a => (stabList s.col).map fun b =>
    ((a*b⁻¹).cycleType,((s.dim:ℤ)^2)*(b.sign:ℤ))
def insertE (t : Entry) : List Entry → List Entry
  | [] => if t.2=0 then [] else [t]
  | z::zs => if t.1=z.1 then
        (if t.2+z.2=0 then zs else (t.1,t.2+z.2)::zs)
      else z::insertE t zs
def collect (e : List Entry) : List Entry := e.foldr insertE []
def sh3 : List (Shape 3) := [
  ⟨![0,0,0],![0,1,2],1⟩,⟨![0,0,1],![0,1,0],2⟩,⟨![0,1,2],![0,0,0],1⟩]
def sh4 : List (Shape 4) := [
  ⟨![0,0,0,0],![0,1,2,3],1⟩,⟨![0,0,0,1],![0,1,2,0],3⟩,
  ⟨![0,0,1,1],![0,1,0,1],2⟩,⟨![0,0,1,2],![0,1,0,0],3⟩,
  ⟨![0,1,2,3],![0,0,0,0],1⟩]
def sh5 : List (Shape 5) := [
  ⟨![0,0,0,0,0],![0,1,2,3,4],1⟩,⟨![0,0,0,0,1],![0,1,2,3,0],4⟩,
  ⟨![0,0,0,1,1],![0,1,2,0,1],5⟩,⟨![0,0,0,1,2],![0,1,2,0,0],6⟩,
  ⟨![0,0,1,1,2],![0,1,0,1,0],5⟩,⟨![0,0,1,2,3],![0,1,0,0,0],4⟩,
  ⟨![0,1,2,3,4],![0,0,0,0,0],1⟩]
theorem young_mass_three : collect (sh3.flatMap terms) = [(0,6)] := by decide +kernel
theorem young_mass_four : collect (sh4.flatMap terms) = [(0,24)] := by decide +kernel
end SN2.YoungFinite
