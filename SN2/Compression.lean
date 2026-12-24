import SN2.Trace
import SN2.Swap

/-! A two-row compression of an APPT state is APPT. -/
open Matrix
open scoped ComplexOrder MatrixOrder
namespace SN2
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

def inc (p : Space 2 n) : Space 3 n := (p.1.castSucc,p.2)

theorem inc_inj : Function.Injective (inc (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [inc]

def emb (n : ℕ) : Matrix (Space 3 n) (Space 2 n) ℂ :=
  Matrix.of fun p q => if p = inc q then 1 else 0

theorem emb_action (x : Space 3 n → ℂ) (i : Space 2 n) :
    ((emb n)ᴴ *ᵥ x) i = x (inc i) := by
  simp [emb,mulVec,dotProduct,ite_mul]

theorem emb_iso (n : ℕ) : (emb n)ᴴ * emb n = 1 := by
  ext i j
  change ((emb n)ᴴ *ᵥ (fun p => emb n p j)) i = _
  rw [emb_action]
  simp [emb,inc_inj.eq_iff,Matrix.one_apply]

theorem compress_eq (R : Op 3 n) :
    (emb n)ᴴ * R * emb n = R.submatrix inc inc := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [emb,of_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact emb_action (fun p => R p (inc j)) i

theorem extend_U {U : Op 2 n} (hu : U ∈ unitaryGroup (Space 2 n) ℂ) :
    ∃ V ∈ unitaryGroup (Space 3 n) ℂ, (emb n)ᴴ*V = U*(emb n)ᴴ := by
  let E := emb n
  let P := (1 : Op 3 n)-E*Eᴴ
  let V := E*U*Eᴴ+P
  have he : Eᴴ*E = 1 := emb_iso n
  have ep : Eᴴ*P = 0 := by
    unfold P
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,he,Matrix.one_mul,sub_self]
  have ph : Pᴴ = P := by simp [P]
  have pe : P*E = 0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,ph,conjTranspose_zero]
      using congrArg Matrix.conjTranspose ep
  have ve : Eᴴ*V = U*Eᴴ := by
    unfold V
    rw [Matrix.mul_add,ep,add_zero,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.one_mul]
  have vp : P*V = P := by
    unfold V
    rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,pe,Matrix.zero_mul,Matrix.zero_mul,zero_add]
    conv_lhs => rhs; unfold P
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,pe,Matrix.zero_mul,sub_zero]
  refine ⟨V,?_,ve⟩
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose]
  have u : Uᴴ*U = 1 := mem_unitaryGroup_iff'.mp hu
  change (E*U*Eᴴ+P)ᴴ*V = 1
  rw [conjTranspose_add,ph,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.add_mul,vp,Matrix.mul_assoc,Matrix.mul_assoc Uᴴ,ve,← Matrix.mul_assoc Uᴴ,u,
    Matrix.one_mul]
  exact add_sub_cancel _ _

theorem APPT.compress {ρ : Op 3 n} (h : APPT ρ) :
    APPT ((emb n)ᴴ*ρ*emb n) := by
  refine ⟨h.1.conjTranspose_mul_mul_same _,fun U hu => ?_⟩
  obtain ⟨V,hv,e⟩ := extend_U hu
  have e' : Vᴴ*emb n = emb n*Uᴴ := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose e
  have a : U*((emb n)ᴴ*ρ*emb n)*Uᴴ = (V*ρ*Vᴴ).submatrix inc inc := by
    rw [← compress_eq,← Matrix.mul_assoc (emb n)ᴴ,← Matrix.mul_assoc (emb n)ᴴ,e]
    simp only [Matrix.mul_assoc,e']
  rw [a]
  exact (h.2 _ hv).submatrix inc

end
end SN2
