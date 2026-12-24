import SN2.PrincipalMinors
import SN2.Boards
import SN2.FerrersCasimir
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Actual exterior matrices indexed by subsets. Each index has an arbitrary
fixed ordering, shared by rows and columns. Cauchy--Binet is proved directly
from the determinant and the existing ordered-word enumeration. -/
open Matrix Finset
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SN2.Exterior
set_option maxHeartbeats 2000000

variable {K L M : Type} [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
variable {r : ℕ}

abbrev Subsets (K : Type) [Fintype K] (r : ℕ) := {s : Finset K // s∈(univ : Finset K).powersetCard r}

def enumeration (s : Subsets K r) : Fin r ≃ s.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,(mem_powersetCard.mp s.property).2])
def word (s : Subsets K r) : Fin r→K := Subtype.val ∘ enumeration s

theorem word_injective (s : Subsets K r) : Function.Injective (word s) :=
  Subtype.val_injective.comp (enumeration s).injective
theorem word_image (s : Subsets K r) : univ.image (word s)=s.val := by
  ext p
  constructor
  · rintro hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ((enumeration s) i).property
  · intro hp
    obtain ⟨i,he⟩ := (enumeration s).surjective ⟨p,hp⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val he⟩

def exterior (A : Matrix K L ℂ) (r : ℕ) : Matrix (Subsets K r) (Subsets L r) ℂ :=
  fun s t => (A.submatrix (word s) (word t)).det

private theorem repeated_columns (A : Matrix K L ℂ) (x : Fin r→K) (y : Fin r→L)
    (h : ¬Function.Injective y) : (A.submatrix x y).det=0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,hij,hne⟩ := h
  exact det_zero_of_column_eq hne (fun k => by simp [submatrix_apply,hij])

/-- Direct rectangular determinant expansion before sorting the middle words. -/
theorem determinant_columns (A : Matrix K L ℂ) (B : Matrix L M ℂ)
    (x : Fin r→K) (z : Fin r→M) :
    ((A*B).submatrix x z).det =
      ∑ y : Fin r→L, (A.submatrix x y).det * ∏ i, B (y i) (z i) := by
  simp only [det_apply',submatrix_apply,mul_apply,Fintype.prod_sum,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  apply sum_congr rfl
  intro σ _
  rw [prod_mul_distrib]
  ring

theorem determinant_rows (A : Matrix K L ℂ) (B : Matrix L M ℂ)
    (x : Fin r→K) (z : Fin r→M) :
    ((A*B).submatrix x z).det =
      ∑ y : Fin r→L, (∏ i,A (x i) (y i)) * (B.submatrix y z).det := by
  have h := determinant_columns Bᵀ Aᵀ z x
  rw [←transpose_mul,← transpose_submatrix,det_transpose] at h
  simpa only [←transpose_submatrix,det_transpose,transpose_apply,mul_comm] using h

private theorem enumerate_middle (A : Matrix K L ℂ) (B : Matrix L M ℂ)
    (x : Fin r→K) (z : Fin r→M) (s : Subsets L r) :
    (∑ e : Fin r ≃ s.val, (A.submatrix x (Subtype.val ∘ e)).det *
      ∏ i,B (e i) (z i)) =
    (A.submatrix x (word s)).det * (B.submatrix (word s) z).det := by
  let E := Equiv.equivCongr (Equiv.refl (Fin r)) (enumeration s)
  rw [← E.sum_comp (fun e : Fin r≃s.val=> (A.submatrix x (Subtype.val ∘ e)).det * ∏ i,B (e i) (z i))]
  have he (π : Equiv.Perm (Fin r)) : Subtype.val ∘ E π = word s ∘ π := rfl
  simp_rw [he,show ∀ π : Equiv.Perm (Fin r), (∏ i,B (E π i) (z i))=
    ∏ i,B (word s (π i)) (z i) from fun _=>rfl]
  have hd (π : Equiv.Perm (Fin r)) : (A.submatrix x (word s ∘ π)).det =
      ((π.sign:ℤ):ℂ) * (A.submatrix x (word s)).det := by
    simpa only [submatrix_submatrix,Function.comp_id] using det_permute' π (A.submatrix x (word s))
  simp_rw [hd]
  rw [det_apply' (B.submatrix (word s) z),mul_sum]
  apply sum_congr rfl
  intro π _
  simp only [submatrix_apply]
  ring

theorem exterior_mul (A : Matrix K L ℂ) (B : Matrix L M ℂ) (r : ℕ) :
    exterior (A*B) r = exterior A r * exterior B r := by
  classical
  ext s t
  change ((A*B).submatrix (word s) (word t)).det = _
  rw [determinant_columns,Matrix.mul_apply]
  have hf : (∑ y : Fin r→L,(A.submatrix (word s) y).det * ∏ i,B (y i) (word t i)) =
      ∑ y : {y : Fin r→L // Function.Injective y},(A.submatrix (word s) y.val).det * ∏ i,B (y.val i) (word t i) := by
    calc
      _ = ∑ y ∈ univ.filter (fun y : Fin r→L=>Function.Injective y),
        (A.submatrix (word s) y).det * ∏ i,B (y i) (word t i) := by
        symm; apply sum_subset (filter_subset _ _)
        intro y _ hy
        rw [repeated_columns A _ _ (by simpa using hy),zero_mul]
      _ = _ := sum_subtype _ (by simp) _
  rw [hf,← (wordsEnumerated (K:=L) r).sum_comp
      (fun y => (A.submatrix (word s) y.val).det * ∏ i,B (y.val i) (word t i)),
    Fintype.sum_sigma]
  change (∑ p : Subsets L r,∑ e : Fin r≃p.val,
    (A.submatrix (word s) (Subtype.val ∘ e)).det * ∏ i,B (e i) (word t i))=_
  simp_rw [enumerate_middle]
  rfl

theorem exterior_one (r : ℕ) : exterior (1 : Matrix K K ℂ) r=1 := by
  classical
  ext s t
  by_cases h : s=t
  · subst t
    have e : (1 : Matrix K K ℂ).submatrix (word s) (word s)=1 := by
      ext i j
      simp [submatrix_apply,Matrix.one_apply,(word_injective s).eq_iff]
    simp [exterior,e]
  · have hm : ¬s.val⊆t.val := by
      intro hsub
      have heq : s.val=t.val := eq_of_subset_of_card_le hsub (by
        rw [(mem_powersetCard.mp s.property).2,(mem_powersetCard.mp t.property).2])
      exact h (Subtype.ext heq)
    obtain ⟨k,hk,hn⟩ := not_subset.mp hm
    have hw : k ∈ univ.image (word s) := by rw [word_image]; exact hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    have hzero : ∀ j,(1 : Matrix K K ℂ).submatrix (word s) (word t) i j=0 := by
      intro j
      apply Matrix.one_apply_ne
      intro e
      apply hn
      rw [←word_image]
      exact mem_image.mpr ⟨j,mem_univ _,e.symm⟩
    simp [exterior,det_eq_zero_of_row_eq_zero i hzero,Matrix.one_apply_ne h]

theorem exterior_adjoint (A : Matrix K L ℂ) (r : ℕ) :
    exterior Aᴴ r=(exterior A r)ᴴ := by
  ext s t
  change (Aᴴ.submatrix (word s) (word t)).det=star ((A.submatrix (word t) (word s)).det)
  rw [←det_conjTranspose]
  rfl

theorem exterior_unitary {A : Matrix K K ℂ} (h : A∈unitaryGroup K ℂ) (r : ℕ) :
    exterior A r∈unitaryGroup (Subsets K r) ℂ := by
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose,←exterior_adjoint,←exterior_mul,
    show A*Aᴴ=1 from mem_unitaryGroup_iff.mp h,exterior_one]

/-- The genuine exterior-power representation as a unitary group homomorphism. -/
def representation (r : ℕ) : unitaryGroup K ℂ →* unitaryGroup (Subsets K r) ℂ where
  toFun U := ⟨exterior U.val r,exterior_unitary U.property r⟩
  map_one' := Subtype.ext (exterior_one r)
  map_mul' U V := Subtype.ext (exterior_mul U.val V.val r)

/-- The actual alternating word coordinate of a subset-coordinate vector.
On every chosen enumeration this is exactly the original coefficient. -/
def wordLift (v : Subsets K r→ℂ) (p : Fin r→K) : ℂ :=
  ∑ s, ((1 : Matrix K K ℂ).submatrix p (word s)).det * v s

theorem wordLift_word (v : Subsets K r→ℂ) (s : Subsets K r) :
    wordLift v (word s)=v s := by
  have e := congrFun (congrFun (exterior_one (K:=K) r) s)
  change ∀ t, ((1 : Matrix K K ℂ).submatrix (word s) (word t)).det =
       (1 : Matrix (Subsets K r) (Subsets K r) ℂ) s t at e
  simp only [wordLift,e,Matrix.one_apply,ite_mul,one_mul,zero_mul]
  simp

theorem wordLift_injective : Function.Injective (wordLift (K:=K) (r:=r)) := by
  intro v z h
  funext s
  simpa only [wordLift_word] using congrFun h (word s)

theorem wordLift_perm (v : Subsets K r→ℂ) (p : Fin r→K) (π : Equiv.Perm (Fin r)) :
    wordLift v (p ∘ π) = ((π.sign:ℤ):ℂ) * wordLift v p := by
  unfold wordLift
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  have e := det_permute π ((1:Matrix K K ℂ).submatrix p (word s))
  rw [submatrix_submatrix,Function.comp_id] at e
  rw [e,mul_assoc]
 
theorem wordLift_alt {m n : ℕ} (v : Subsets (Space m n) r→ℂ) :
    Ferrers.Alt (wordLift v) := by
  intro p s t hst
  rw [wordLift_perm,Equiv.Perm.sign_swap hst]
  simp

/-- Intertwiner: the action on alternating words is the ordinary tensor word
operator, with the same original shore convention and no normalization. -/
theorem wordLift_action (A : Matrix K L ℂ) (v : Subsets L r→ℂ) (p : Fin r→K) :
    wordLift (exterior A r *ᵥ v) p =
      ∑ q : Fin r→L, (∏ i,A (p i) (q i))*wordLift v q := by
  classical
  unfold wordLift
  simp only [mulVec,dotProduct,Finset.mul_sum]
  rw [sum_comm]
  have haux (s : Subsets L r) :
      (∑ t : Subsets K r, ((1 : Matrix K K ℂ).submatrix p (word t)).det *
        (exterior A r t s*v s)) = (A.submatrix p (word s)).det*v s := by
    simp only [←mul_assoc,←sum_mul,exterior]
    congr 1
    have H := exterior_mul (1 : Matrix K K ℂ) A r
    rw [Matrix.one_mul,exterior_one] at H
    -- The middle-word Cauchy--Binet proof worked for arbitrary outer words.
    have H' : ((1 : Matrix K K ℂ)*A).submatrix p (word s)=A.submatrix p (word s) := by simp
    have E := determinant_columns (1 : Matrix K K ℂ) A p (word s)
    rw [H'] at E
    rw [E]
    have hf : (∑ y : Fin r→K, ((1 : Matrix K K ℂ).submatrix p y).det*
      ∏ i,A (y i) (word s i)) =
      ∑ y : {y : Fin r→K // Function.Injective y},
      ((1 : Matrix K K ℂ).submatrix p y.val).det*∏ i,A (y.val i) (word s i) := by
        calc
          _ = ∑ y ∈ univ.filter (fun y:Fin r→K=>Function.Injective y),
              ((1 : Matrix K K ℂ).submatrix p y).det*∏ i,A (y i) (word s i) := by
              symm; apply sum_subset (filter_subset _ _)
              intro y _ hy
              rw [repeated_columns _ _ _ (by simpa using hy),zero_mul]
          _ = _ := sum_subtype _ (by simp) _
    rw [hf,← (wordsEnumerated (K:=K) r).sum_comp
      (fun y => ((1 : Matrix K K ℂ).submatrix p y.val).det*∏ i,A (y.val i) (word s i)),
      Fintype.sum_sigma]
    change _=∑ t : Subsets K r,∑ e : Fin r≃t.val,
      ((1 : Matrix K K ℂ).submatrix p (Subtype.val ∘ e)).det*
        ∏ i,A (e i) (word s i)
    simp_rw [enumerate_middle]
  simp_rw [haux]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp_rw [←mul_assoc,←sum_mul]
  congr 1
  have H := determinant_rows A (1:Matrix L L ℂ) p (word s)
  simpa only [Matrix.mul_one] using H

/-- The all-degree exact principal-minor spectral trace receipt. -/
theorem exterior_trace {W : Matrix K K ℂ} (h : W.IsHermitian) (r : ℕ) :
    (exterior W r).trace.re=elem h.eigenvalues₀ univ r := by
  have e (s : Subsets K r) : exterior W r s s=(W.submatrix (Subtype.val : s.val→K) Subtype.val).det := by
    exact det_submatrix_equiv_self (enumeration s) (W.submatrix (Subtype.val : s.val→K) Subtype.val)
  simp only [Matrix.trace,Matrix.diag,Complex.re_sum,e]
  let f (s : Finset K) : ℝ := (W.submatrix (Subtype.val : s→K) Subtype.val).det.re
  change (∑ i : Subsets K r,f i.val)=_
  rw [←sum_subtype ((univ : Finset K).powersetCard r) (fun _=>Iff.rfl) f]
  unfold f
  by_cases hr : r≤Fintype.card K
  · exact (elem_eq_sum_minors h r hr).symm
  · have hm : (univ : Finset K).card<r := by simpa using hr
    have hn : (univ : Finset (Index K)).card<r := by simpa using hr
    simp [elem,powersetCard_eq_empty.mpr hm,powersetCard_eq_empty.mpr hn]

theorem exterior_hermitian {W : Matrix K K ℂ} (hw : W.IsHermitian) (r : ℕ) :
    (exterior W r).IsHermitian := by
  change (exterior W r)ᴴ=_
  rw [←exterior_adjoint,hw.eq]

theorem exterior_orbit_entry {m n : ℕ} (W : Op m n)
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (s : Subsets (Space m n) r) :
    ((exterior (A ⊗ₖ B) r)ᴴ * exterior W r * exterior (A ⊗ₖ B) r) s s =
       ((boardMap s.val A B)ᴴ*W*boardMap s.val A B).det := by
  rw [←exterior_adjoint,←exterior_mul,←exterior_mul]
  change ((((A ⊗ₖ B)ᴴ*W*(A ⊗ₖ B))).submatrix (word s) (word s)).det = _
  rw [show (((A ⊗ₖ B)ᴴ*W*(A ⊗ₖ B))).submatrix (word s) (word s) =
      ((boardMap s.val A B)ᴴ*W*boardMap s.val A B).submatrix (enumeration s) (enumeration s) from rfl]
  exact det_submatrix_equiv_self _ _

/-- Genuine local product action and the exterior representation on it. -/
def localProduct (m n : ℕ) : unitaryGroup (Fin m) ℂ × unitaryGroup (Fin n) ℂ →*
    unitaryGroup (Space m n) ℂ where
  toFun g := ⟨g.1.val ⊗ₖ g.2.val,by
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose,conjTranspose_kronecker,
      ←mul_kronecker_mul,
      show g.1.val*g.1.valᴴ=1 from mem_unitaryGroup_iff.mp g.1.property,
      show g.2.val*g.2.valᴴ=1 from mem_unitaryGroup_iff.mp g.2.property,
      one_kronecker_one]⟩
  map_one' := Subtype.ext (one_kronecker_one)
  map_mul' g h := Subtype.ext (mul_kronecker_mul _ _ _ _)

def localRepresentation (m n r : ℕ) :=
  (representation (K:=Space m n) r).comp (localProduct m n)

end SN2.Exterior
#print axioms SN2.Exterior.representation
#print axioms SN2.Exterior.wordLift_action
#print axioms SN2.Exterior.exterior_orbit_entry
#print axioms SN2.Exterior.exterior_trace
