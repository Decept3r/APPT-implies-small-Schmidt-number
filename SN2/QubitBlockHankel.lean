import SN2.QubitBlockMoments

/-!
# A PSD two-row matrix with Hermitian off-diagonal is separable

The statement allows arbitrary ambient first-side vectors; no independence
or orthogonality is needed. The invertible case uses the three moments of
RowMoments and the Schur complement. A singular first block is handled
by the closedness of the unnormalized separable cone.
-/

open Matrix SN2.QB
open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate
namespace SN2.QB
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096
variable {I J : Type*} [Fintype I] [Fintype J]

open scoped Topology
open Filter

def four (x y : I → ℂ) (A B C D : Mat J) : Mat (I × J) :=
  Matrix.of fun p q =>
    x p.1*conj (x q.1)*A p.2 q.2 + x p.1*conj (y q.1)*B p.2 q.2 +
    y p.1*conj (x q.1)*C p.2 q.2 + y p.1*conj (y q.1)*D p.2 q.2

omit [Fintype I] [Fintype J] in
theorem four_sum {L : Type*} [Fintype L]
    (x y : I → ℂ) (A B C D : L → Mat J) :
    four x y (∑ k, A k) (∑ k, B k) (∑ k, C k) (∑ k, D k)=
      ∑ k, four x y (A k) (B k) (C k) (D k) := by
  ext p q
  simp only [four,Matrix.of_apply,Matrix.sum_apply,Finset.mul_sum,Finset.sum_add_distrib]

omit [Fintype I] [Fintype J] in
theorem four_node (x y : I → ℂ) (z : J → ℂ) (d : ℝ) :
    four x y (ketBra z) ((d:ℂ) • ketBra z) ((d:ℂ) • ketBra z)
      (((d:ℂ)*(d:ℂ)) • ketBra z)=
    ketBra (x+(d:ℂ) • y) ⊗ₖ ketBra z := by
  ext p q
  simp only [four,Matrix.of_apply,ketBra,Matrix.smul_apply,smul_eq_mul,
    Matrix.kroneckerMap_apply,Pi.add_apply,Pi.smul_apply,map_add,map_mul,Complex.conj_ofReal]
  ring

omit [Fintype I] [Fintype J] in
theorem four_last (x y : I → ℂ) (A B C D E : Mat J) :
    four x y A B C D=four x y A B C E+ketBra y ⊗ₖ (D-E) := by
  ext p q
  simp only [four,Matrix.add_apply,Matrix.of_apply,ketBra,Matrix.sub_apply,
    Matrix.kroneckerMap_apply]
  ring

omit [Fintype I] [Fintype J] in
theorem four_first (x y : I → ℂ) (A B C D E : Mat J) :
    four x y (A+E) B C D=four x y A B C D+ketBra x ⊗ₖ E := by
  ext p q
  simp only [four,Matrix.add_apply,Matrix.of_apply,ketBra,Matrix.kroneckerMap_apply]
  ring

theorem hankel_pd [DecidableEq J] {A B D : Mat J}
    (x y : I → ℂ) (ha : A.PosDef) (hb : B.IsHermitian)
    (hp : (Matrix.fromBlocks A B B D).PosSemidef) :
    Sep (four x y A B B D) := by
  let _ := ha.isUnit.invertible
  have hr : (D-B*A⁻¹*B).PosSemidef := by
    have h := Matrix.PosDef.fromBlocks₁₁ B D ha
    rw [hb.eq] at h
    exact h.mp hp
  rw [four_last x y A B B D (B*A⁻¹*B)]
  apply Sep.add _ (sep_product (ket_pos y) hr)
  obtain ⟨z,d,h₀,h₁,h₂⟩ := three_moments ha hb
  rw [h₂,h₁,h₀,four_sum]
  apply sep_sum
  intro k
  rw [four_node]
  exact .product _ _

theorem add_first [DecidableEq J] {A B D : Mat J}
    (hp : (Matrix.fromBlocks A B B D).PosSemidef) {t : ℝ} (ht : 0 < t) :
    (A+t • (1 : Mat J)).PosDef ∧
    (Matrix.fromBlocks (A+t • (1 : Mat J)) B B D).PosSemidef := by
  have ha : A.PosSemidef := hp.submatrix Sum.inl
  have he : (t • (1 : Mat J)).PosDef := Matrix.PosDef.one.smul ht
  refine ⟨Matrix.PosDef.posSemidef_add ha he,?_⟩
  let _ := he.isUnit.invertible
  have hz : (Matrix.fromBlocks (t • (1 : Mat J)) (0 : Mat J) 0 0).PosSemidef := by
    have h := Matrix.PosDef.fromBlocks₁₁ (0 : Mat J) (0 : Mat J) he
    simpa using h.mpr (by simp; exact Matrix.PosSemidef.zero)
  have h := hp.add hz
  rwa [Matrix.fromBlocks_add,add_zero,add_zero] at h

theorem hankel {A B D : Mat J} (x y : I → ℂ)
    (hb : B.IsHermitian) (hp : (Matrix.fromBlocks A B B D).PosSemidef) :
    Sep (four x y A B B D) := by
  classical
  let F := fun t : ℝ => four x y (A+t • (1 : Mat J)) B B D
  have hc : Continuous F := by
    apply continuous_matrix
    intro i j
    simp only [F,four,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply]
    fun_prop
  have h₀ : F 0=four x y A B B D := by simp [F]
  rw [← h₀]
  apply sep_closed.mem_of_tendsto (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hankel_pd x y (add_first hp ht).1 hb (add_first hp ht).2

end
end SN2.QB
#print axioms SN2.QB.hankel_pd
#print axioms SN2.QB.hankel
