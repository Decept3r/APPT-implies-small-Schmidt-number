import SN2.QubitAlignment
import SN2.GeneralDuality

/-! The dual qubit conclusion, as an actual finite ensemble of unnormalized
product projectors, including singular states. -/
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SN2.QA
variable {m n : ℕ}

theorem one_product_positive {W : Op m n} (h : Weighted.BlockPos 1 W) : ProductPositive W := by
  intro a b
  let v : Space m n → ℂ := fun p => a p.1*b p.2
  have h1 : Weighted.RankLe 1 v :=
    ⟨fun _ => a,fun _ => b,by simp [v]⟩
  have he : proj a ⊗ₖ proj b = proj v := by
    ext p q
    simp [v,proj,Matrix.kroneckerMap_apply,vecMulVec_apply,Pi.star_apply]
    ring
  rw [he,pair_proj]
  exact h v h1

theorem appt_white {R : Op m n} (ha : APPT R) (t : ℝ) (ht : 0<t) :
    APPT (R+t • (1 : Op m n)) ∧ (R+t • (1 : Op m n)).PosDef := by
  have hp := Matrix.PosDef.posSemidef_add ha.1 (Matrix.PosDef.one.smul ht)
  refine ⟨⟨hp.posSemidef,fun U hu => ?_⟩,hp⟩
  have e : U*Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,e]
  have he : partialTranspose (U*R*Uᴴ+t • (1 : Op m n)) =
      partialTranspose (U*R*Uᴴ) + t • 1 := by
    ext ⟨i,j⟩ ⟨k,l⟩; simp [partialTranspose,Matrix.one_apply,eq_comm]
  rw [he]
  exact (ha.2 _ hu).add (Matrix.PosSemidef.one.smul ht.le)

theorem qubit_primal_of_faithful (h : ∀ {X Y : Op 2 n}, APPT X → X.PosDef →
      Y.IsHermitian → ProductPositive Y → 0≤pair Y X) {R : Op 2 n}
    (ha : APPT R) : Weighted.SchmidtLe 1 R := by
  apply Weighted.duality (by decide) ha.1
  intro W hw hb ht
  by_contra! hn
  let t := -(pair W R)/2
  have hpos : 0<t := by dsimp [t]; linarith
  obtain ⟨ha',hp⟩ := appt_white ha t hpos
  have he := h ha' hp hw (one_product_positive hb)
  rw [pair_add_right,pair_smul_right,show pair W 1=1 by simp [pair,ht]] at he
  dsimp [t] at he
  linarith

/-- Exact physical ensemble, not just a nonnegative-witness criterion. -/
theorem one_iff_products {R : Op m n} : Weighted.SchmidtLe 1 R ↔
    ∃ (k:ℕ) (a : Fin k → Fin m → ℂ) (b : Fin k → Fin n → ℂ),
      R=∑ i, proj (a i) ⊗ₖ proj (b i) := by
  have he (a : Fin m → ℂ) (b : Fin n → ℂ) :
      proj (fun p : Space m n => a p.1 * b p.2) = proj a ⊗ₖ proj b := by
    ext p q
    simp [proj,Matrix.kroneckerMap_apply,vecMulVec_apply,Pi.star_apply]
    ring
  constructor
  · rintro ⟨k,x,hx,rfl⟩
    choose a b hab using hx
    refine ⟨k,fun i => a i 0,fun i => b i 0,Finset.sum_congr rfl (fun i _ => ?_)⟩
    have e : x i = fun p => a i 0 p.1 * b i 0 p.2 := by
      ext ⟨p,q⟩
      simpa using hab i p q
    rw [e,he]
  · rintro ⟨k,a,b,rfl⟩
    refine ⟨k,fun i p => a i p.1*b i p.2,fun i => ⟨fun _ => a i,fun _ => b i,by simp⟩,?_⟩
    simp only [he]

/-- In arbitrary dimensions each literal product ensemble is PPT. -/
theorem products_ppt {R : Op m n} (h : Weighted.SchmidtLe 1 R) :
    R.PosSemidef ∧ (partialTranspose R).PosSemidef := by
  obtain ⟨k,a,b,rfl⟩ := one_iff_products.mp h
  have hp (x : Fin m→ℂ) (y : Fin n→ℂ) : (proj x ⊗ₖ proj y).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star x).kronecker (Matrix.posSemidef_vecMulVec_self_star y)
  have e : partialTranspose (∑ i, proj (a i) ⊗ₖ proj (b i)) =
      ∑ i, proj (a i) ⊗ₖ proj (star (b i)) := by
    ext ⟨u,v⟩ ⟨w,z⟩
    simp only [partialTranspose,Matrix.of_apply,Matrix.sum_apply,Matrix.kroneckerMap_apply,
      proj,Matrix.vecMulVec_apply,Pi.star_apply,star_star]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e]
  exact ⟨(Finset.sum_nonneg (fun i _ => (hp (a i) (b i)).nonneg)).posSemidef,
    (Finset.sum_nonneg (fun i _ => (hp (a i) (star (b i))).nonneg)).posSemidef⟩

def AbsoluteProducts (R : Op m n) : Prop :=
  ∀ U ∈ unitaryGroup (Space m n) ℂ, Weighted.SchmidtLe 1 (U*R*Uᴴ)

theorem AbsoluteProducts.appt {R : Op m n} (h : AbsoluteProducts R) : APPT R := by
  refine ⟨?_,fun U hu => (products_ppt (h U hu)).2⟩
  simpa using (products_ppt (h 1 (one_mem _))).1

end SN2.QA
#print axioms SN2.QA.qubit_primal_of_faithful
