import SN2.QubitControlled
import SN2.QubitBlockCriterion

/-! A genuine, continuous one-parameter family of local qubit frames.
The second endpoint exchanges the diagonal blocks and negates/adjoints the
cross block. All blocks below are entries of the same rotated operator. -/
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace SN2.QF

variable {J : Type*} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1000000

def rot (t : ℝ) : QC.Mat (Fin 2) :=
  !![(Real.cos (t*(Real.pi/2)):ℂ), (Real.sin (t*(Real.pi/2)):ℂ);
     -(Real.sin (t*(Real.pi/2)):ℂ), (Real.cos (t*(Real.pi/2)):ℂ)]

theorem rot_unitary (t : ℝ) : rot t ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
  have e : (Real.sin (t*(Real.pi/2)):ℂ)^2 + (Real.cos (t*(Real.pi/2)):ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (t*(Real.pi/2))
  unfold rot
  generalize Real.sin (t*(Real.pi/2)) = s at *
  generalize Real.cos (t*(Real.pi/2)) = c at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]
    <;> first | linear_combination e | ring

def localU (t : ℝ) : QC.Mat (Fin 2 × J) := rot t ⊗ₖ (1 : QC.Mat J)

theorem localU_unitary (t : ℝ) : localU (J:=J) t ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
  have e : rot t * (rot t)ᴴ=1 := mem_unitaryGroup_iff.mp (rot_unitary t)
  simp [localU,conjTranspose_kronecker,← mul_kronecker_mul,e]

def state (R : QC.Mat (Fin 2 × J)) (t : ℝ) := localU t * R * (localU t)ᴴ
def block (R : QC.Mat (Fin 2 × J)) (t : ℝ) (i j : Fin 2) : QC.Mat J :=
  (state R t).submatrix (Prod.mk i) (Prod.mk j)
abbrev A (R : QC.Mat (Fin 2 × J)) (t : ℝ) := block R t 0 0
abbrev B (R : QC.Mat (Fin 2 × J)) (t : ℝ) := block R t 0 1
abbrev C (R : QC.Mat (Fin 2 × J)) (t : ℝ) := block R t 1 1
def basisRow (t : ℝ) (i : Fin 2) (j : Fin 2) : ℂ := conj ((rot t) i j)

theorem state_pd {R : QC.Mat (Fin 2 × J)} (hp : R.PosDef) (t : ℝ) : (state R t).PosDef := by
  apply hp.mul_mul_conjTranspose_same
  intro x y h
  have h' := congrArg (fun w => w ᵥ* (localU t)ᴴ) h
  have e : (localU (J:=J) t) * (localU t)ᴴ=1 := mem_unitaryGroup_iff.mp (localU_unitary t)
  simpa only [Matrix.vecMul_vecMul,e,Matrix.vecMul_one] using h'

theorem A_pd {R : QC.Mat (Fin 2 × J)} (hp : R.PosDef) (t : ℝ) : (A R t).PosDef :=
  (state_pd hp t).submatrix (fun _ _ h => congrArg Prod.snd h)
theorem C_pd {R : QC.Mat (Fin 2 × J)} (hp : R.PosDef) (t : ℝ) : (C R t).PosDef :=
  (state_pd hp t).submatrix (fun _ _ h => congrArg Prod.snd h)

theorem lower_block {R : QC.Mat (Fin 2 × J)} (h : R.IsHermitian) (t : ℝ) :
    block R t 1 0 = (B R t)ᴴ := by
  have hh := isHermitian_mul_mul_conjTranspose (localU t) h
  ext i j
  exact (hh.apply (1,i) (0,j)).symm

theorem rows_state {R : QC.Mat (Fin 2 × J)} (h : R.IsHermitian) (t : ℝ) :
    QC.rows (state R t) = fromBlocks (A R t) (B R t) (B R t)ᴴ (C R t) := by
  rw [←lower_block h]
  ext i j
  cases i <;> cases j <;> rfl

private theorem two_congruence (L : QC.Mat (Fin 2)) (Z : QC.Mat (Fin 2 × J))
    (i j : Fin 2) (p q : J) :
    ((L ⊗ₖ (1 : QC.Mat J)) * Z * (L ⊗ₖ (1 : QC.Mat J))ᴴ) (i,p) (j,q) =
      ∑ k : Fin 2, ∑ l : Fin 2, L i k * conj (L j l) * Z (k,p) (l,q) := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type,Matrix.one_apply,Fin.sum_univ_two,
    Finset.sum_ite_eq,mul_ite,ite_mul,apply_ite (starRingEnd ℂ)]
  ring

theorem original {R : QC.Mat (Fin 2 × J)} (hh : R.IsHermitian) (t : ℝ) :
    R=QB.four (basisRow t 0) (basisRow t 1) (A R t) (B R t) (B R t)ᴴ (C R t) := by
  have hu : (localU (J:=J) t)ᴴ * localU t = 1 := mem_unitaryGroup_iff'.mp (localU_unitary t)
  have hback : (localU (J:=J) t)ᴴ * state R t * localU t = R := by
    simp only [state,←Matrix.mul_assoc,hu,one_mul]
    rw [Matrix.mul_assoc,hu,mul_one]
  rw [←lower_block hh]
  ext ⟨i,p⟩ ⟨j,q⟩
  conv_lhs => rw [←hback]
  have he := two_congruence (rot t)ᴴ (state R t) i j p q
  have adj : (rot t)ᴴ ⊗ₖ (1 : QC.Mat J)=(localU t)ᴴ := by simp [localU,conjTranspose_kronecker]
  rw [adj,conjTranspose_conjTranspose] at he
  simpa only [localU,Fin.sum_univ_two,Matrix.conjTranspose_apply,Complex.star_def,basisRow,
    QB.four,Matrix.of_apply,block,submatrix_apply,add_assoc] using he

theorem block_zero (R : QC.Mat (Fin 2 × J)) (i j : Fin 2) (p q : J) :
    block R 0 i j p q = R (i,p) (j,q) := by
  have er : rot 0=1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rot]
  simp [block,state,localU,er,submatrix_apply]

theorem A_one (R : QC.Mat (Fin 2 × J)) : A R 1=C R 0 := by
  ext p q
  rw [C,block_zero]
  exact (two_congruence (rot 1) R 0 0 p q).trans (by simp [rot,Fin.sum_univ_two])
theorem C_one (R : QC.Mat (Fin 2 × J)) : C R 1=A R 0 := by
  ext p q
  rw [A,block_zero]
  exact (two_congruence (rot 1) R 1 1 p q).trans (by simp [rot,Fin.sum_univ_two])
theorem B_one {R : QC.Mat (Fin 2 × J)} (hh : R.IsHermitian) : B R 1= -(B R 0)ᴴ := by
  rw [←lower_block hh]
  ext p q
  simp only [Matrix.neg_apply,block_zero]
  exact (two_congruence (rot 1) R 0 1 p q).trans (by simp [rot,Fin.sum_univ_two])

theorem continuous_block_entry (R : QC.Mat (Fin 2 × J)) (i j : Fin 2) (p q : J) :
    Continuous (fun t => block R t i j p q) := by
  have hr (a b : Fin 2) : Continuous (fun t => rot t a b) := by
    fin_cases a <;> fin_cases b <;> simp [rot] <;> fun_prop
  simp_rw [show ∀ t, block R t i j p q =
      ∑ k : Fin 2, ∑ l : Fin 2, rot t i k * conj (rot t j l) * R (k,p) (l,q) from
    fun t => two_congruence _ _ _ _ _ _]
  fun_prop

theorem continuous_block (R : QC.Mat (Fin 2 × J)) (i j : Fin 2) :
    Continuous (fun t => block R t i j) :=
  continuous_pi (fun p => continuous_pi (fun q => continuous_block_entry R i j p q))

end SN2.QF
#print axioms SN2.QF.original
#print axioms SN2.QF.continuous_block
