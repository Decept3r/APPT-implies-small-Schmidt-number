import SN2.QubitBlockHankel

/-!
# Equal diagonal two-row blocks

A fixed first-side congruence turns equal diagonal blocks into
a Hermitian off-diagonal. The change of variables is by a scalar
multiple of a unitary; the two-row Hankel lemma and a real scaling
give separability for arbitrary finite complex second dimension.
-/

open Matrix SN2.QB
open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate
namespace SN2.QB
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096
variable {I J : Type*} [Fintype I] [Fintype J]

theorem equal_to_hankel {A B : Mat J}
    (hp : (Matrix.fromBlocks A B Bᴴ A).PosSemidef) :
    (Matrix.fromBlocks (A+A+B+Bᴴ) (Complex.I • (Bᴴ-B))
      (Complex.I • (Bᴴ-B)) (A+A-B-Bᴴ)).PosSemidef := by
  classical
  let E : Mat J := 1
  let L := Matrix.fromBlocks E (Complex.I • E) E (-Complex.I • E)
  have he : Lᴴ * Matrix.fromBlocks A B Bᴴ A * L =
      Matrix.fromBlocks (A+A+B+Bᴴ) (Complex.I • (Bᴴ-B))
        (Complex.I • (Bᴴ-B)) (A+A-B-Bᴴ) := by
    unfold L E
    simp only [Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_smul,
      Complex.star_def,map_neg,Complex.conj_I,neg_neg,Matrix.conjTranspose_one,
      Matrix.fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.one_mul]
    congr 1 <;> ext p q <;>
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;>
      ring_nf
    simp only [Complex.I_sq]
    ring
  exact he ▸ hp.conjTranspose_mul_mul_same L

omit [Fintype I] [Fintype J] in
theorem equal_embed (x y : I → ℂ) (A B : Mat J) :
    four (x+y) (Complex.I • (x-y)) (A+A+B+Bᴴ) (Complex.I • (Bᴴ-B))
      (Complex.I • (Bᴴ-B)) (A+A-B-Bᴴ)=(4:ℝ) • four x y A B Bᴴ A := by
  ext p q
  simp only [four,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Complex.real_smul,map_add,map_sub,map_mul,Complex.conj_I]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem equal_diag {A B : Mat J} (x y : I → ℂ)
    (hp : (Matrix.fromBlocks A B Bᴴ A).PosSemidef) :
    Sep (four x y A B Bᴴ A) := by
  have hb : (Complex.I • (Bᴴ-B)).IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,Complex.star_def,
      Complex.conj_I,Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose,
      neg_smul,← smul_neg,neg_sub]
  have h := hankel (x+y) (Complex.I • (x-y)) hb (equal_to_hankel hp)
  rw [equal_embed] at h
  have h' := Sep.scale (show (0:ℝ) ≤ 1/4 by norm_num) h
  rwa [smul_smul,show (1/4:ℝ)*4=1 by norm_num,one_smul] at h'

end
end SN2.QB
#print axioms SN2.QB.equal_diag
