import SN2.QubitGram
open Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder MatrixOrder
noncomputable section
namespace SN2.QA
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem phase_of_norm_eq {b d : ℂ} (h : ‖b‖=‖d‖) :
    ∃ z : ℂ, ‖z‖=1 ∧ z*d=b := by
  by_cases hd : d=0
  · have hb : b=0 := norm_eq_zero.mp (by simpa [hd] using h)
    exact ⟨1,by simp,by simp [hb,hd]⟩
  · exact ⟨b/d,by rw [norm_div,h,div_self (norm_ne_zero_iff.mpr hd)],
      div_mul_cancel₀ _ hd⟩

/-- A single physical unitary sends the two rays to the required targets.
The second phase is free, while the first vector goes to its target exactly. -/
theorem control_two_rays {a c r l : J → ℂ}
    (ha : a ∈ unitVec J) (hc : c ∈ unitVec J)
    (hr : r ∈ unitVec J) (hl : l ∈ unitVec J)
    (he : ‖star a ⬝ᵥ l‖ = ‖star r ⬝ᵥ c‖) :
    ∃ (U : QC.Mat J) (z : ℂ), U ∈ unitaryGroup J ℂ ∧ ‖z‖=1 ∧
      U *ᵥ a = r ∧ U *ᵥ l = z • c := by
  obtain ⟨z,hz,ze⟩ := phase_of_norm_eq he
  have zc : star z * z = 1 := by
    change conj z * z = 1
    simp [Complex.conj_mul',hz]
  have hp : star a ⬝ᵥ l = star r ⬝ᵥ (z • c) := by
    simpa only [dotProduct_smul,smul_eq_mul] using ze.symm
  have hq : star l ⬝ᵥ a = star (z • c) ⬝ᵥ r :=
    (star_dotProduct _ _).trans ((congrArg star hp).trans (star_dotProduct _ _).symm)
  have hg (i j : Fin 2) :
      star (![a,l] i) ⬝ᵥ (![a,l] j) = star (![r,z • c] i) ⬝ᵥ (![r,z • c] j) := by
    fin_cases i <;> fin_cases j
    · exact ha.trans hr.symm
    · exact hp
    · exact hq
    · change star l ⬝ᵥ l = star (z • c) ⬝ᵥ (z • c)
      rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,zc,one_mul]
      exact hl.trans hc.symm
  obtain ⟨U,hU,h⟩ := unitary_of_column_gram hg
  exact ⟨U,z,hU,hz,h 0,h 1⟩

/-- The overlap of *linked* native right/left singular vectors, not two
independently chosen vectors in tied singular subspaces, delivers the required
operator-valued lower certificate on the crossed scalar. -/
theorem crossed_norming_certificate {a c r l : J → ℂ} {B : QC.Mat J} {s : ℝ}
    (ha : a ∈ unitVec J) (hc : c ∈ unitVec J)
    (hr : r ∈ unitVec J) (hl : l ∈ unitVec J)
    (he : ‖star a ⬝ᵥ l‖ = ‖star r ⬝ᵥ c‖)
    (hlink : B *ᵥ r = (s : ℂ) • l)
    (hcap : (s^2 • (1 : QC.Mat J) - Bᴴ*B).PosSemidef) :
    ∃ U ∈ unitaryGroup J ℂ,
      (Complex.normSq (star c ⬝ᵥ (U*B*U) *ᵥ a) • (1 : QC.Mat J) - Bᴴ*B).PosSemidef := by
  obtain ⟨U,z,hU,hz,hUa,hUl⟩ := control_two_rays ha hc hr hl he
  refine ⟨U,hU,?_⟩
  have hv : (U*B*U) *ᵥ a = ((s : ℂ)*z) • c := by
    rw [← mulVec_mulVec,← mulVec_mulVec,hUa,hlink,mulVec_smul,hUl,smul_smul]
  have hc' : star c ⬝ᵥ c = 1 := hc
  rw [hv,dotProduct_smul,hc',smul_eq_mul,mul_one,Complex.normSq_mul,
    Complex.normSq_eq_norm_sq z,hz]
  simpa [Complex.normSq_ofReal,pow_two] using hcap

end SN2.QA
#print axioms SN2.QA.crossed_norming_certificate
