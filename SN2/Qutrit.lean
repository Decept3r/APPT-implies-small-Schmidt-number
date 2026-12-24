import SN2.Compression
import SN2.Reduction

/-! Dimension three by lifting a two-row compression. The only input to
this route is qubit–qudit separability from absolute PPT, in dual form. -/
open Matrix SN2.Polar
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace SN2
set_option maxHeartbeats 1600000
variable {n : ℕ}

def QubitSeparation : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ {R Y : Op 2 n}, APPT R → R.PosDef →
    Y.IsHermitian → ProductPositive Y → 0 ≤ pair Y R

theorem lift_rank {v : Space 3 n → ℂ} {a : Fin 2 → ℂ} {b : Fin n → ℂ}
    (h : ∀ i j, v (inc (i,j)) = a i*b j) : RankLeTwo v := by
  let c : Fin 3 → ℂ := Fin.lastCases 0 a
  refine ⟨c,Pi.single (Fin.last 2) 1,b,fun j => v (Fin.last 2,j),fun i j => ?_⟩
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [c,Fin.lastCases_last,Pi.single_eq_same,zero_mul,zero_add,one_mul]
  · have hn : k.castSucc ≠ Fin.last 2 := Fin.castSucc_ne_last k
    simpa only [inc,c,Fin.lastCases_castSucc,Pi.single_eq_of_ne hn,zero_mul,add_zero] using h k j

theorem lift_product {W : Op 3 n} (hb : BlockPositiveTwo W)
    {L : Matrix (Space 3 n) (Space 2 n) ℂ} (hl : (emb n)ᴴ * L = 1) :
    ProductPositive (Lᴴ*W*L) := by
  intro a b
  let x : Space 2 n → ℂ := fun p => a p.1*b p.2
  have e : proj a ⊗ₖ proj b = proj x := by
    ext i j
    simp only [kroneckerMap_apply,proj,vecMulVec_apply,Pi.star_apply,star_mul',x]
    ring
  rw [e,pair_proj,quad,Matrix.mul_assoc]
  have hr : RankLeTwo (L *ᵥ x) := by
    apply lift_rank (a := a) (b := b)
    intro i j
    rw [← emb_action (L *ᵥ x) (i,j), mulVec_mulVec,hl,one_mulVec]
  have h := hb _ hr
  rw [quad,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc] at h
  exact h

theorem residual_psd {W B : Op 3 n} (hw : W.IsHermitian) (hb : BlockPositiveTwo W)
    (he : (emb n)ᴴ * B = 0) : (Bᴴ*W*B).PosSemidef := by
  apply positive_functional (isHermitian_conjTranspose_mul_mul B hw)
  intro x
  rw [pair_proj,conjugate_quad]
  apply hb
  apply lift_rank (a := 0) (b := 0)
  intro i j
  rw [← emb_action (B *ᵥ x) (i,j),mulVec_mulVec,he,zero_mulVec]
  simp

theorem lifted_pair (q : QubitSeparation) (hn : 3 ≤ n)
    {R W : Op 3 n} (ha : APPT R) (hp : R.PosDef) (hw : W.IsHermitian)
    (hb : BlockPositiveTwo W) : 0 ≤ pair W R := by
  let E := emb n
  let X := Eᴴ * R * E
  have hx : X.PosDef := by
    unfold X E
    rw [compress_eq]
    exact hp.submatrix inc_inj
  let L := R*E*X⁻¹
  have hl : Eᴴ*L = 1 := by
    unfold L
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
    exact mul_nonsing_inv X ((isUnit_iff_isUnit_det X).mp hx.isUnit)
  have hxl : L * X = R*E := by
    unfold L
    rw [Matrix.mul_assoc,nonsing_inv_mul X ((isUnit_iff_isUnit_det X).mp hx.isUnit),Matrix.mul_one]
  let B := (1 : Op 3 n)-L*Eᴴ
  have he : Eᴴ * B = 0 := by
    unfold B
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hl,Matrix.one_mul,sub_self]
  have hb0 : B * R * E = 0 := by
    unfold B
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc L,Matrix.mul_assoc L]
    exact sub_eq_zero.mpr hxl.symm
  have hde : B*R*Bᴴ = R-L*X*Lᴴ := by
    have he' : Eᴴ * R = X * Lᴴ := by
      simpa only [conjTranspose_mul,hp.isHermitian.eq,hx.isHermitian.eq]
        using (congrArg Matrix.conjTranspose hxl).symm
    have hbt : Bᴴ = 1-E*Lᴴ := by simp [B]
    rw [hbt,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hb0,Matrix.zero_mul,sub_zero]
    unfold B
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc L Eᴴ R,he',Matrix.mul_assoc L X Lᴴ]
  have h₁ := q hn ha.compress hx (isHermitian_conjTranspose_mul_mul L hw) (lift_product hb hl)
  have h₂ := trace_product (residual_psd hw hb he) ha.1
  have e (A : Matrix (Space 3 n) (Space 2 n) ℂ) :
      pair (Aᴴ*W*A) X = tr (W*(A*X*Aᴴ)) := by
    change tr (_*X) = _
    rw [Matrix.mul_assoc,Matrix.mul_assoc,trm]
    simp only [Matrix.mul_assoc]
  rw [e L] at h₁
  have hh : tr (Bᴴ*W*B*R) = tr (W*(B*R*Bᴴ)) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,trm]
    simp only [Matrix.mul_assoc]
  rw [hh,hde,Matrix.mul_sub,trd] at h₂
  change 0 ≤ tr (W*R)
  linarith only [h₁,h₂]

theorem qutrit_of_qubit (q : QubitSeparation) : QutritInput := by
  intro n hn R h
  apply duality h.1
  intro W hw hb ht
  by_contra! hneg
  let t := -(pair W R)/2
  have tpos : 0 < t := by unfold t; linarith
  have pos : (R + t • (1 : Op 3 n)).PosDef :=
    Matrix.PosDef.posSemidef_add h.1 (Matrix.PosDef.one.smul tpos)
  have ha : APPT (R + t • (1 : Op 3 n)) := by
    refine ⟨pos.posSemidef,fun U hu => ?_⟩
    have e : U*Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,e]
    have f : partialTranspose (U*R*Uᴴ + t • (1 : Op 3 n)) =
        partialTranspose (U*R*Uᴴ) + t • (1 : Op 3 n) := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp [partialTranspose,Matrix.one_apply,eq_comm]
    rw [f]
    exact (h.2 _ hu).add (Matrix.PosSemidef.one.smul tpos.le)
  have hh := lifted_pair q hn ha pos hw hb
  rw [pair_add_right,pair_smul_right,show pair W 1 = 1 by simp [pair,ht]] at hh
  unfold t at hh
  linarith

end SN2
