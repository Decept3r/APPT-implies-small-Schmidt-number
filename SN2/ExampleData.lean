import SN2.ExampleRational

namespace SN2.Ex14
open Matrix Finset SN2.Polar
noncomputable section
theorem elem_native {T : QMat} (hT : (emb T).IsHermitian) (d : K → ℚ)
    (hTd : T*Hq=Hq*diagonal d) (r : ℕ) (hr : r≤9) :
    elem hT.eigenvalues₀ univ r = (ratElem d r:ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hh,hh',_⟩ := qdata
  let D : Op 3 3 := diagonal (fun i => (d i:ℂ))
  have heD : emb (diagonal d)=D := by
    ext i j; by_cases e : i=j <;> simp [emb,RingHom.mapMatrix_apply,Matrix.map_apply,D,e]
  have f : emb T=(emb Hq*D)*emb Hinv := by
    rw [← heD,← map_mul,← hTd,map_mul,Matrix.mul_assoc,← map_mul,hh,map_one,Matrix.mul_one]
  have cp : (emb T).charpoly = D.charpoly := by
    rw [f,charpoly_mul_comm,← Matrix.mul_assoc,← map_mul,hh',map_one,Matrix.one_mul]
  have hcard : Fintype.card K=9 := by decide
  have hW := charpoly_coeff_eq_sum_minors (emb T) r (hcard ▸ hr)
  have hD := charpoly_coeff_eq_sum_minors D r (hcard ▸ hr)
  rw [cp,hD] at hW
  have e := mul_left_cancel₀ (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero)) hW
  rw [elem_eq_sum_minors hT r (hcard ▸ hr)]
  have er := congrArg Complex.re e.symm
  simp only [Complex.re_sum] at er
  rw [er]
  simp only [D,submatrix_diagonal _ _ Subtype.val_injective,det_diagonal]
  change (∑ s ∈ (univ : Finset K).powersetCard r, (∏ i : s, (d i.val:ℂ)).re) = (Rat.castHom ℝ) (ratElem d r)
  rw [ratElem,map_sum]
  apply Finset.sum_congr rfl; intro s _
  have e1 : (∏ i : s, (d i.val:ℂ)) = (Rat.castHom ℂ) (∏ i : s, d i.val) := (map_prod (Rat.castHom ℂ) (fun i : s => d i.val) Finset.univ).symm
  rw [e1,Finset.prod_subtype s (p := fun i => i∈s) (fun _ => Iff.rfl) d]
  exact Complex.ratCast_re _

theorem spectrum_test : InGamma herms.1.eigenvalues₀ univ 5 ∧
    elem herms.2.1.eigenvalues₀ univ 4=(-27/8^4:ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,_⟩ := qdata
  obtain ⟨h0,e1,e2,e3,e4,e5,f4⟩ := qelem
  constructor
  · intro r hr
    have he : elem herms.1.eigenvalues₀ univ r=(ratElem d1 r:ℝ) := elem_native (T:=W1q) herms.1 d1 h1 r (by omega)
    rw [he]
    interval_cases r <;> simp [h0,e1,e2,e3,e4,e5] <;> norm_num
  · exact (elem_native (T:=W2q) herms.2.1 d2 h2 4 (by decide)).trans (by rw [f4]; norm_num)
end
end SN2.Ex14
