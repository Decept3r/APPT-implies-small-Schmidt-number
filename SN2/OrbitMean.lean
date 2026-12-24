import SN2.Foundation
import SN2.Polar
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finite-dimensional unitary averaging without Haar measure.
The closest point to zero in the closed convex orbital hull is fixed
by every represented unitary, even for nonclosed groups. -/
noncomputable section
namespace SN2.OrbitMean
open Matrix Finset SN2.Polar
open scoped Matrix.Norms.Elementwise ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev HS (I : Type*) := EuclideanSpace ℂ (I×I)
def flat (A : Mat I) : HS I := WithLp.toLp 2 (fun z => A z.1 z.2)
def mat (x : HS I) : Mat I := fun i j => x (i,j)
@[simp] theorem mat_flat (A : Mat I) : mat (flat A)=A := rfl
@[simp] theorem flat_mat (x : HS I) : flat (mat x)=x := rfl
theorem flat_norm (A : Mat I) : ‖flat A‖^2=frob A := by
  rw [EuclideanSpace.norm_sq_eq,frob_eq,Fintype.sum_prod_type]
  rfl

def rot (u : unitaryGroup I ℂ) (A : Mat I) : Mat I :=
  (u:Mat I)*A*(u:Mat I)ᴴ

private theorem rot_eq (u v : unitaryGroup I ℂ) (A : Mat I) :
    rot u (rot v A)=rot (u*v) A := by
  simp only [rot,Submonoid.coe_mul,conjTranspose_mul,Matrix.mul_assoc]
theorem rot_tr (u : unitaryGroup I ℂ) (A : Mat I) : (rot u A).trace=A.trace := by
  have e : (u:Mat I)ᴴ*(u:Mat I)=1 := mem_unitaryGroup_iff'.mp u.property
  rw [rot,Matrix.trace_mul_comm,← Matrix.mul_assoc,e,Matrix.one_mul]
theorem rot_frob (u : unitaryGroup I ℂ) (A : Mat I) : frob (rot u A)=frob A := by
  have e : (u:Mat I)ᴴ*(u:Mat I)=1 := mem_unitaryGroup_iff'.mp u.property
  have ha : (rot u A)*(rot u A)ᴴ=rot u (A*Aᴴ) := by
    simp only [rot,conjTranspose_mul,conjTranspose_conjTranspose]
    calc
      _ = (u:Mat I)*A*((u:Mat I)ᴴ*(u:Mat I))*Aᴴ*(u:Mat I)ᴴ := by simp [Matrix.mul_assoc]
      _ = _ := by rw [e,Matrix.mul_one,Matrix.mul_assoc (u:Mat I) A Aᴴ]
  simp [frob,tr,ha,rot_tr]

def lift (u : unitaryGroup I ℂ) : HS I →ₗ[ℝ] HS I where
  toFun x := flat (rot u (mat x))
  map_add' x y := by change flat (rot u (mat x+mat y))=_
                     simp [rot,Matrix.mul_add,Matrix.add_mul]; rfl
  map_smul' t x := by change flat (rot u (t•mat x))=_
                      simp [rot]; rfl

theorem lift_norm (u : unitaryGroup I ℂ) (x : HS I) : ‖lift u x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖flat (rot u (mat x))‖^2=_
  rw [flat_norm,rot_frob,← flat_norm,flat_mat]

theorem unique_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} (hc : Convex ℝ s) {x y : E} (hx : x∈s) (hy : y∈s)
    (hm : ‖0-x‖=⨅ v : s, ‖0-v.val‖) (hxy : ‖y‖=‖x‖) : y=x := by
  have h := (norm_eq_iInf_iff_real_inner_le_zero hc hx).mp hm y hy
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at h
  have e := norm_sub_sq_real x y
  rw [hxy] at e
  have : ‖x-y‖=0 := by nlinarith [norm_nonneg (x-y)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm

/-- Actual matrix-valued orbital averaging; the final conjunct is the
universal defining property of membership in the closed convex hull. -/
theorem mean {G : Type*} [Group G] (ρ : G →* unitaryGroup I ℂ) (T : Mat I) :
    ∃ M : Mat I, (∀ g, rot (ρ g) M=M) ∧
      ∀ s : Set (Mat I), IsClosed s → Convex ℝ s → (∀ g,rot (ρ g) T∈s) → M∈s := by
  let o : Set (HS I) := Set.range fun g => flat (rot (ρ g) T)
  let S := closure (convexHull ℝ o)
  have hc : Convex ℝ S := (convex_convexHull ℝ o).closure
  have hc' : IsClosed S := isClosed_closure
  have hn : S.Nonempty := ⟨_,subset_closure (subset_convexHull ℝ o ⟨1,rfl⟩)⟩
  obtain ⟨x,hx,hm⟩ := exists_norm_eq_iInf_of_complete_convex hn hc'.isComplete hc (0:HS I)
  have hrot (g : G) : (lift (ρ g)) x ∈ S := by
    let L := lift (ρ g)
    have hL : Set.MapsTo L o o := by
      rintro _ ⟨v,rfl⟩
      exact ⟨g*v,by simp [L,lift,rot_eq]⟩
    apply Set.MapsTo.closure (f:=L) _ L.continuous_of_finiteDimensional hx
    rw [Set.mapsTo_iff_image_subset,L.image_convexHull]
    exact convexHull_mono hL.image_subset
  refine ⟨mat x,fun g => congrArg mat (unique_min hc hx (hrot g) hm (lift_norm (ρ g) x)),?_⟩
  intro s hs hv ho
  have cont : Continuous (mat (I:=I)) := by
    unfold mat; fun_prop
  have cv : Convex ℝ (mat ⁻¹' s) := by
    intro x hx y hy a b ha hb hab
    exact hv hx hy ha hb hab
  apply closure_minimal (convexHull_min ?_ cv) (hs.preimage cont) hx
  rintro _ ⟨g,rfl⟩
  exact ho g

/-- A genuine Hermitian commuting mean with its original trace and
every orbital test that was nonnegative. -/
theorem test_mean {G : Type*} [Group G] (ρ : G →* unitaryGroup I ℂ)
    (T : Mat I) (ht : T.IsHermitian) :
    ∃ M : Mat I, M.IsHermitian ∧ M.trace=T.trace ∧
      (∀ g, (ρ g:Mat I)*M=M*(ρ g:Mat I)) ∧
      ∀ x : I→ℂ, (∀g, 0≤quad (rot (ρ g) T) x) → 0≤quad M x := by
  obtain ⟨M,hf,hc⟩ := mean ρ T
  refine ⟨M,hc {A | A.IsHermitian} ?_ ?_ (fun g => isHermitian_mul_mul_conjTranspose _ ht),
    hc {A | A.trace=T.trace} ?_ ?_ (fun g => rot_tr _ _),?_,?_⟩
  · exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  · intro x hx y hy a b _ _ _
    change x.IsHermitian at hx
    change y.IsHermitian at hy
    exact (hx.smul (IsSelfAdjoint.all a)).add (hy.smul (IsSelfAdjoint.all b))
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro x hx y hy a b _ _ hab
    change x.trace=T.trace at hx
    change y.trace=T.trace at hy
    change (a•x+b•y).trace=T.trace
    rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,hx,hy,← add_smul,hab,one_smul]
  · intro g
    have hh : (ρ g:Mat I)ᴴ*(ρ g:Mat I)=1 := mem_unitaryGroup_iff'.mp (ρ g).property
    have e := congrArg (fun A : Mat I => A*(ρ g:Mat I)) (hf g)
    simpa only [rot,Matrix.mul_assoc,hh,Matrix.mul_one] using e
  · intro x hx
    apply hc {A | 0≤quad A x} _ _ hx
    · apply isClosed_le continuous_const
      unfold quad dotProduct Matrix.mulVec; fun_prop
    · intro M hM N hN a b ha hb _
      change 0≤quad M x at hM
      change 0≤quad N x at hN
      change 0≤quad (a•M+b•N) x
      simp only [quad,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,
        Complex.real_smul,Complex.add_re,Complex.re_ofReal_mul]
      exact add_nonneg (mul_nonneg ha hM) (mul_nonneg hb hN)

/-- Trace positivity follows if every nonzero invariant subspace contains
one actual vector at which *all* orbital quadratic tests are nonnegative.
This is the exact interface for the exterior highest-weight construction. -/
theorem trace_of_invariant_tests {G : Type*} [Group G] (ρ : G →* unitaryGroup I ℂ)
    (T : Mat I) (ht : T.IsHermitian)
    (hb : ∀ V : Submodule ℂ (I→ℂ), V ≠ ⊥ →
      (∀g, ∀x∈V, (ρ g : Mat I) *ᵥ x ∈ V) →
      ∃ y∈V, y≠0 ∧ ∀ g, 0≤quad (rot (ρ g) T) y) : 0 ≤ T.trace.re := by
  obtain ⟨M,hm,he,hc,hp⟩ := test_mean ρ T ht
  rw [← he,hm.trace_eq_sum_eigenvalues,Complex.re_sum]
  try simp only [Complex.ofReal_re]
  apply sum_nonneg; intro i _
  by_contra! hneg
  let t := hm.eigenvalues i
  let V := Module.End.eigenspace M.mulVecLin (t:ℂ)
  let z : I→ℂ := (hm.eigenvectorBasis i).ofLp
  have hz : z≠0 := (WithLp.ofLp_eq_zero 2).ne.2 (hm.eigenvectorBasis.orthonormal.ne_zero i)
  have ez : M *ᵥ z=(t:ℂ) • z := by
    have eq := hm.mulVec_eigenvectorBasis i
    change M *ᵥ z=t • z at eq
    rw [eq]; ext j; simp [Complex.real_smul]
  have hV : V≠⊥ := fun h => hz (by
    have h' : z∈V := Module.End.mem_eigenspace_iff.mpr ez
    simpa [h] using h')
  obtain ⟨y,hy,hyn,hh⟩ := hb V hV (by
    intro g x hx
    have eq : M *ᵥ x=(t:ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
    apply Module.End.mem_eigenspace_iff.mpr
    change M *ᵥ ((ρ g:Mat I)*ᵥ x)=(t:ℂ) • ((ρ g:Mat I)*ᵥ x)
    rw [mulVec_mulVec,← hc,← mulVec_mulVec,eq,Matrix.mulVec_smul])
  have eq : M *ᵥ y=(t:ℂ) • y := Module.End.mem_eigenspace_iff.mp hy
  have hn := hp y hh
  rw [quad,eq,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul] at hn
  have hpos : 0<(star y ⬝ᵥ y).re := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hyn)).1
  exact (not_lt_of_ge hn) (mul_neg_of_neg_of_pos hneg hpos)

end SN2.OrbitMean
