import SN2.YoungFive
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Abel

/-! The signed list receipts imply a genuine identity for the full symmetric
group on every conjugacy-invariant test in any additive group. -/
namespace SN2.YoungFinite
open Finset Equiv
variable {V : Type*} [AddCommGroup V]
def ev (f : Key → V) (ts : List Entry) : V := (ts.map (fun t => t.2 • f t.1)).sum

@[simp] theorem ev_nil (f : Key → V) : ev f [] = 0 := rfl
@[simp] theorem ev_cons (f : Key → V) (t : Entry) (ts : List Entry) :
    ev f (t::ts) = t.2 • f t.1 + ev f ts := rfl
theorem ev_ins (f : Key → V) (t : Entry) (ts : List Entry) :
    ev f (insertE t ts) = t.2 • f t.1 + ev f ts := by
  induction ts with
  | nil => by_cases h : t.2 = 0 <;> simp [insertE,h]
  | cons z zs ih =>
    by_cases h : t.1 = z.1
    · by_cases c : t.2 + z.2 = 0
      · simp only [insertE,h,ite_true,c,ev_cons]
        rw [← add_assoc,← add_smul,c,zero_smul,zero_add]
      · simp [insertE,h,c,add_smul,add_assoc]
    · simp only [insertE,h,ite_false,ev_cons,ih]
      abel
theorem ev_collect (f : Key → V) (ts : List Entry) : ev f (collect ts)=ev f ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => change ev f (insertE t (collect ts)) = _; rw [ev_ins,ih,ev_cons]
theorem stabList_toFinset {r} (v : Fin r → ℕ) : (stabList v).toFinset = stab v := by
  ext g
  simp [stabList,groupList,mem_permsOfList_iff, List.mem_ofFn]
theorem stabList_nodup {r} (v : Fin r → ℕ) : (stabList v).Nodup :=
  (nodup_permsOfList (List.nodup_ofFn_ofInjective Function.injective_id)).filter _
theorem map_sum_finset {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) (f : α → V) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.nodup_cons] at hl
                   simp [hl.1,ih hl.2]
theorem sum_stabList {r} (v : Fin r → ℕ) (f : G r → V) :
    ((stabList v).map f).sum=∑ g ∈ stab v, f g := by
  rw [map_sum_finset _ (stabList_nodup v),stabList_toFinset]
def response {r} (s : Shape r) (F : G r → V) : V :=
  ∑ a ∈ stab s.row, ∑ b ∈ stab s.col, (((s.dim:ℤ)^2)*(b.sign:ℤ)) • F (a*b⁻¹)
theorem flat_sum {α : Type*} (l : List α) (f : α → List V) :
    (l.flatMap f).sum=(l.map (fun a => (f a).sum)).sum := by
  induction l with | nil => simp | cons a l ih => simp [ih]
theorem ev_terms {r} (s : Shape r) (f : Key → V) :
    ev f (terms s) = response s (fun g => f g.cycleType) := by
  simp only [ev,terms,List.map_flatMap,List.map_map,Function.comp_def,flat_sum,response]
  rw [← sum_stabList]
  congr 2
theorem response_reduction {r} (ss : List (Shape r)) (N : ℤ)
    (H : collect (ss.flatMap terms)=[(0,N)]) (f : Key → V) :
    (ss.map fun s => response s (fun g => f g.cycleType)).sum = N • f 0 := by
  have a := ev_collect f (ss.flatMap terms)
  rw [H] at a
  simpa [ev,List.map_flatMap,flat_sum,← ev_terms] using a.symm
theorem class_reduction {r} (ss : List (Shape r)) (N : ℤ)
    (H : collect (ss.flatMap terms)=[(0,N)]) (F : G r → V)
    (hF : ∀ g h, F (h*g*h⁻¹) = F g) :
    (ss.map fun s => response s F).sum=N • F 1 := by
  classical
  let f : Key → V := fun k => if h : ∃ g : G r, g.cycleType=k then F h.choose else 0
  have fe (g : G r) : f g.cycleType=F g := by
    have hh : ∃ h : G r, h.cycleType=g.cycleType := ⟨g,rfl⟩
    simp only [f, dite_eq_left hh]
    obtain ⟨t,ht⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hh.choose_spec)
    exact ((hF hh.choose t).symm.trans (congrArg F ht))
  have f0 : f 0=F 1 := by simpa using fe 1
  simpa only [fe,f0] using response_reduction ss N H f
/-- Each list uses its standard row-reading labeling. Unused orders have no boards. -/
def shapes : (r : ℕ) → List (Shape r)
  | 3 => sh3
  | 4 => sh4
  | 5 => sh5
  | _ => []

/-- The signed row/column class functional is exactly the regular identity.
No representation, character table, Wick, or averaging assumptions enter. -/
theorem young_class {r : ℕ} (hr : 3 ≤ r) (hr' : r ≤ 5) (F : G r → V)
    (hF : ∀ g h, F (h*g*h⁻¹) = F g) :
    ((shapes r).map fun s => response s F).sum = (r.factorial:ℤ) • F 1 := by
  obtain h|h|h : r=3 ∨ r=4 ∨ r=5 := by omega
  · subst r; exact class_reduction sh3 6 young_mass_three F hF
  · subst r; exact class_reduction sh4 24 young_mass_four F hF
  · subst r; exact class_reduction sh5 120 young_mass_five F hF

/-- Finite conjugacy averaging makes an arbitrary operator-valued test central. -/
def orb {r} (F : G r → V) (g : G r) : V := ∑ h : G r, F (h*g*h⁻¹)

theorem orb_conj {r} (F : G r → V) (g u : G r) : orb F (u*g*u⁻¹) = orb F g := by
  unfold orb
  calc
    _ = ∑ h : G r, (fun j : G r => F (j*g*j⁻¹)) ((Equiv.mulRight u) h) := by
      apply Finset.sum_congr rfl
      intro h _
      simp [mul_assoc]
    _ = _ := Equiv.sum_comp (Equiv.mulRight u) (fun j : G r => F (j*g*j⁻¹))

theorem young_average {r : ℕ} (hr : 3 ≤ r) (hr' : r ≤ 5) (F : G r → V) :
    ((shapes r).map fun s => response s (orb F)).sum =
      (r.factorial:ℤ) • (Fintype.card (G r) • F 1) := by
  simpa [orb] using young_class hr hr' (orb F) (orb_conj F)
end SN2.YoungFinite
