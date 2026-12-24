import SN2.BoardRealization

/-! The literal finite positive board formula from the bridge API. The list
of samples is independent of the Hermitian matrix; only genuine fitting
Young shapes are retained. The others have identically zero determinants. -/
noncomputable section
namespace SN2
open Finset Matrix YoungFinite Wick
open scoped Matrix

theorem weighted_shape_minor_real {m n r : ℕ} (hl : 3≤r) (hu : r≤5) (W : Op m n)
    (hw : W.IsHermitian) (hd : r≤Fintype.card (Space m n)) :
    (∑ j : Fin (shapes r).length, (((shapes r)[j].dim:ℝ)^2) * (boardAverage W (shapes r)[j]).re) =
    (r.factorial : ℝ)^2 * elem hw.eigenvalues₀ univ r := by
  let L := shapes r
  have list_sum (f : Shape r → ℂ) :
      (L.map f).sum = ∑ j : Fin L.length, f L[j] := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  have h := young_spectral_identity hl hu W
  rw [list_sum] at h
  have e := congrArg Complex.re h
  rw [elem_eq_sum_minors hw r hd]
  have realScalar (k : ℕ) (z : ℂ) : (((k:ℂ)^2)*z).re = (k:ℝ)^2*z.re := by
    rw [show (k:ℂ)^2=(((k:ℝ)^2:ℝ):ℂ) by norm_cast,Complex.re_ofReal_mul]
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_natCast,Complex.re_sum,realScalar] at e
  simpa only [L,Complex.re_sum] using e

theorem boardFormula_verified : BoardFormula := by
  classical
  intro m n r hm hn hl hu
  let J := Fin (shapes r).length
  let s : J → Shape r := fun j => (shapes r)[j]
  have hs (j : J) : s j ∈ shapes r := List.getElem_mem _
  let Good := {j : J // Fits m n (s j)}
  let LA := AKey m (Fin 6) → Atom
  let LB := AKey n (Fin 6) → Atom
  let T := Good × LA × LB
  let ev : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let shapeset (u : T) : Finset (Space m n) := cellBoard u.1.property
  let w (u : T) : ℝ := (((s u.1.val).dim : ℝ)^2/(r.factorial:ℝ)^2) *
      jointWeight u.2.1 * jointWeight u.2.2
  refine ⟨Fintype.card T,fun j => shapeset (ev j),fun j => w (ev j),
    fun j => squareLocal m (ev j).2.1,fun j => squareLocal n (ev j).2.2,?_,?_⟩
  · intro j
    have e := cell_good hl hu (hs (ev j).1.val) (ev j).1.property
    exact ⟨e.1,e.2,mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (jointWeight_nonneg _)) (jointWeight_nonneg _)⟩
  intro W hw
  let D (u : T) := ((boardMap (shapeset u) (squareLocal m u.2.1) (squareLocal n u.2.2))ᴴ *
    W * boardMap (shapeset u) (squareLocal m u.2.1) (squareLocal n u.2.2)).det.re
  change _ = ∑ j, w (ev j)*D (ev j)
  rw [Equiv.sum_comp ev (fun u => w u*D u),Fintype.sum_prod_type]
  let h (j : J) : ℝ := (((s j).dim:ℝ)^2/(r.factorial:ℝ)^2) * (boardAverage W (s j)).re
  have hsum (j : Good) : (∑ u : LA × LB, w (j,u) * D (j,u)) = h j.val := by
    rw [Fintype.sum_prod_type]
    unfold h boardAverage
    simp only [avg,Complex.re_sum,Complex.re_ofReal_mul,Finset.mul_sum]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    have e := congrArg Complex.re (fit_det j.property (goodGrid hl hu (hs _)) W a b)
    change _ * ((boardMap _ _ _)ᴴ * W * boardMap _ _ _).det.re = _
    rw [← e]
    simp [w,mul_assoc]
  rw [show (∑ j : Good, ∑ u : LA × LB, w (j,u)*D (j,u)) = ∑ j : Good, h j.val
    from sum_congr rfl fun j _ => hsum j]
  have hz (j : J) (hbad : ¬ Fits m n (s j)) : h j=0 := by
    have e (a : LA) (b : LB) := notFit_det hm hn hl hu (hs j) hbad W a b
    simp [h,boardAverage,avg,e]
  have hall : (∑ j : Good, h j.val) = ∑ j : J, h j := by
    rw [← Finset.sum_subtype (univ.filter fun j : J => Fits m n (s j)) (p := fun j => Fits m n (s j))
      (fun j => by simp) h]
    apply sum_subset (filter_subset _ _)
    intro j _ hj
    exact hz j (by simpa using hj)
  rw [hall]
  have d : r≤Fintype.card (Space m n) := by
    simp only [Space,Fintype.card_prod,Fintype.card_fin]
    calc
      r ≤ 4*4 := by omega
      _ ≤ m*n := Nat.mul_le_mul hm (hm.trans hn)
  have hbase := weighted_shape_minor_real hl hu W hw d
  have hden : 0<(r.factorial:ℝ)^2 := sq_pos_of_pos (by exact_mod_cast Nat.factorial_pos r)
  apply (mul_left_inj' hden.ne').mp
  rw [mul_comm (elem _ _ _) ((r.factorial:ℝ)^2),← hbase,sum_mul]
  apply sum_congr rfl; intro j _
  unfold h
  dsimp [s,J]
  field_simp

end SN2
