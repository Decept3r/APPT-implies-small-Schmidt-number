import SN2.ExteriorMatrix
import SN2.QubitGram
import SN2.Corollaries
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Compression to the hyperplane perpendicular to the flat ray
multiplies every elementary coefficient by the known positive factor. -/
noncomputable section
namespace SN2.GammaCompression
open Matrix Finset SN2.Exterior
open scoped ComplexOrder MatrixOrder
variable {K : Type} [Fintype K] [DecidableEq K]

theorem flat_frame (n : ℕ) : ∃ B : Matrix (Fin (n+1)) (Fin n) ℂ,
    ∀ i j, (B*Bᴴ) i j=(1:Matrix (Fin (n+1)) _ ℂ) i j-((n+1:ℕ):ℂ)⁻¹ := by
  let a := (Real.sqrt ((n:ℝ)+1))⁻¹
  have ha : a*a=((n:ℝ)+1)⁻¹ := by
    rw [show a*a=(Real.sqrt ((n:ℝ)+1)*Real.sqrt ((n:ℝ)+1))⁻¹ by simp [a],
      Real.mul_self_sqrt (by positivity)]
  have ha' : (a:ℂ)*(a:ℂ)=((n+1:ℕ):ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul,ha,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Nat.cast_add,Nat.cast_one]
  let x : Unit → Fin (n+1) → ℂ := fun _ => Pi.single (Fin.last n) 1
  let y : Unit → Fin (n+1) → ℂ := fun _ _ => a
  have gram (i j : Unit) : star (x i) ⬝ᵥ x j=star (y i) ⬝ᵥ y j := by
    simp only [x,y,← Pi.single_star,star_one,single_dotProduct,Pi.single_eq_same,one_mul]
    simp [dotProduct,ha',nsmul_eq_mul]
    exact (mul_inv_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero n) : (n:ℂ)+1≠0)).symm
  obtain ⟨U,hU,hu⟩ := QA.unitary_of_column_gram (x:=x) (y:=y) gram
  have hcol (i : Fin (n+1)) : U i (Fin.last n)=(a:ℂ) := by
    have h := congrFun (hu ()) i
    simpa [x,y,mulVec_single_one] using h
  let B := U.submatrix id Fin.castSucc
  have hh : U*Uᴴ=1 := mem_unitaryGroup_iff.mp hU
  refine ⟨B,fun i j => ?_⟩
  have e := congrFun (congrFun hh i) j
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc] at e
  simp only [conjTranspose_apply,hcol,Complex.star_def,Complex.conj_ofReal,ha'] at e
  apply eq_sub_of_add_eq
  exact e

theorem ex_diag (d : K→ℂ) (r : ℕ) : exterior (diagonal d) r =
    diagonal (fun s : Subsets K r => ∏i ∈ s.val,d i) := by
  ext s t
  by_cases e:s=t
  · subst t
    rw [Matrix.diagonal_apply_eq]
    unfold exterior
    rw [submatrix_diagonal _ _ (word_injective s),det_diagonal]
    change (∏i,d ((enumeration s) i).val)=_
    rw [(enumeration s).prod_comp (fun a : s.val => d a.val),
      ← Finset.prod_subtype s.val (fun _ => Iff.rfl)]
  · rw [Matrix.diagonal_apply_ne _ e]
    have hm : ¬s.val⊆t.val := by
      intro h
      exact e (Subtype.ext (eq_of_subset_of_card_le h (by
        rw [(mem_powersetCard.mp t.property).2,(mem_powersetCard.mp s.property).2])))
    obtain ⟨k,hk,hn⟩ := not_subset.mp hm
    obtain ⟨j,hj⟩ := (enumeration s).surjective ⟨k,hk⟩
    apply det_eq_zero_of_row_eq_zero j
    intro i; change diagonal d ((enumeration s) j) ((enumeration t) i) = 0
    rw [hj]; apply diagonal_apply_ne
    intro h; apply hn
    change k = ((enumeration t) i).val at h
    rw [h]; exact ((enumeration t) i).property

theorem det_frame {n r : ℕ} {B : Matrix (Fin (n+1)) (Fin n) ℂ}
    (hB : ∀ i j, (B*Bᴴ) i j=(1:Matrix (Fin (n+1)) _ ℂ) i j-((n+1:ℕ):ℂ)⁻¹)
    (s : Subsets (Fin (n+1)) r) :
    exterior (B*Bᴴ) r s s = 1-(r:ℂ)/((n+1:ℕ):ℂ) := by
  let u : Fin r→ℂ := fun _ => -((n+1:ℕ):ℂ)⁻¹
  have h : (B*Bᴴ).submatrix (word s) (word s) =
      1+Matrix.replicateCol Unit u * Matrix.replicateRow Unit (fun _ : Fin r => (1:ℂ)) := by
    ext i j
    simp [hB,Matrix.mul_apply,Matrix.one_apply,(word_injective s).eq_iff,u,sub_eq_add_neg]
  rw [exterior,h,Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct,u,div_eq_mul_inv,sub_eq_add_neg]

def compress {n : ℕ} (B : Matrix (Fin (n+1)) (Fin n) ℂ) (x : Fin (n+1)→ℝ) :=
  Bᴴ*diagonal (fun i => (x i:ℂ))*B

theorem compress_herm {n : ℕ} (B : Matrix (Fin (n+1)) (Fin n) ℂ) (x : Fin (n+1)→ℝ) :
    (compress B x).IsHermitian := isHermitian_conjTranspose_mul_mul _
      (isHermitian_diagonal_of_self_adjoint _ (funext fun i => by simp))

theorem coeff {n : ℕ} {B : Matrix (Fin (n+1)) (Fin n) ℂ} (x : Fin (n+1)→ℝ)
    (hB : ∀ i j, (B*Bᴴ) i j=(1:Matrix (Fin (n+1)) _ ℂ) i j-((n+1:ℕ):ℂ)⁻¹) (r : ℕ) :
    elem (compress_herm B x).eigenvalues₀ univ r =
      (1-(r:ℝ)/((n+1:ℕ):ℝ))*elem x univ r := by
  rw [← exterior_trace,compress,exterior_mul,Matrix.trace_mul_comm,exterior_mul,← Matrix.mul_assoc,
    ← exterior_mul,ex_diag]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,det_frame hB,Complex.re_sum]
  rw [elem,mul_sum]
  rw [sum_subtype ((univ : Finset (Fin (n+1))).powersetCard r) (p:=fun s => s∈(univ : Finset (Fin (n+1))).powersetCard r) (fun _ => Iff.rfl)]
  apply sum_congr rfl; intro s _
  rw [←Complex.ofReal_prod]
  have ec : (1-(r:ℂ)/((n+1:ℕ):ℂ))= ((1-(r:ℝ)/((n+1:ℕ):ℝ):ℝ):ℂ) := by push_cast; rfl
  rw [ec,←Complex.ofReal_mul,Complex.ofReal_re]

end SN2.GammaCompression
