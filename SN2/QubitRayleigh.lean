import SN2.QubitFiberIVT
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Genuine variational fibres for a possibly degenerate continuous
two-row Hermitian path. We use the entire maximizing unit eigensphere. -/
open Set Metric
open scoped InnerProductSpace
noncomputable section
namespace SN2.QubitFiber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def maxRay (A : E →L[ℂ] E) : Set E :=
  {x | ‖x‖=1 ∧ IsMaxOn A.reApplyInnerSelf (sphere 0 1) x}

theorem connected_maxRay [Nontrivial E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) :
    IsConnected (maxRay A) := by
  let := FiniteDimensional.proper_rclike ℂ E
  let valTop : ℝ := ⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y
  let S := Module.End.eigenspace (A : E →ₗ[ℂ] E) (valTop : ℂ)
  have hs : (sphere (0:E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr (by norm_num)
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn hs
    A.reApplyInnerSelf_continuous.continuousOn
  have hxn : ‖x‖=1 := by simpa using hx
  have memS {y : E} (h : y ∈ maxRay A) : y ∈ S := by
    have hn := h.1
    have hne : y ≠ 0 := fun he => by simp [he] at hn
    exact (hA.hasEigenvector_of_isMaxOn hne (by simpa only [hn] using h.2)).1
  have hxs := memS (y:=x) ⟨hxn,hm⟩
  have hne : ∃ y : S, y ≠ 0 := ⟨⟨x,hxs⟩, fun h => by
    have hxz : x=0 := congrArg Subtype.val h
    simp [hxz] at hxn⟩
  have eval {y : E} (hy : y∈S) (hn : ‖y‖=1) : A.reApplyInnerSelf y=valTop := by
    have he : A y=(valTop:ℂ) • y := Module.End.mem_eigenspace_iff.mp hy
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, he, inner_smul_left, inner_self_eq_norm_sq_to_K, hn]
    simp
  have he : maxRay A = {y:E | y∈S ∧ ‖y‖=1} := by
    ext y
    constructor
    · intro hy
      exact ⟨memS hy,hy.1⟩
    · rintro ⟨hy,hn⟩
      refine ⟨hn, ?_⟩
      intro z hz
      exact (hm hz).trans_eq ((eval hxs hxn).trans (eval hy hn).symm)
  rw [he]
  exact connected_unit_vectors S hne

/-- The maximizing vector is an eigenvector at its actual score. -/
theorem maxRay_eigen_eq {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {x : E}
    (hx : x ∈ maxRay A) : A x = (A.reApplyInnerSelf x : ℂ) • x := by
  let := FiniteDimensional.proper_rclike ℂ E
  have hn := hx.1
  have hne : x ≠ 0 := fun he => by simp [he] at hn
  have hm : IsMaxOn A.reApplyInnerSelf (sphere 0 ‖x‖) x := by simpa only [hn] using hx.2
  have he := hA.hasEigenvector_of_isLocalExtrOn hne (Or.inr hm.isLocalMaxOn)
  simpa [ContinuousLinearMap.rayleighQuotient,hn] using Module.End.mem_eigenspace_iff.mp he.1

omit [FiniteDimensional ℂ E] in
/-- The maximizing score bounds the quadratic form on the ambient space,
not just on unit vectors and not just on the chosen eigenspace. -/
theorem maxRay_cap {A : E →L[ℂ] E} {x : E} (hx : x ∈ maxRay A) (y : E) :
    A.reApplyInnerSelf y ≤ A.reApplyInnerSelf x * ‖y‖ ^ 2 := by
  by_cases hy : y=0
  · simp [hy, ContinuousLinearMap.reApplyInnerSelf_apply]
  let c : ℂ := (‖y‖:ℂ)⁻¹
  have hcn : ‖c‖ = ‖y‖⁻¹ := by simp [c]
  have hnc : c • y ∈ sphere (0:E) 1 := by simp [norm_smul,hcn,hy]
  have h : A.reApplyInnerSelf (c • y) ≤ A.reApplyInnerSelf x := hx.2 hnc
  rw [A.reApplyInnerSelf_smul,hcn,inv_pow,← div_eq_inv_mul] at h
  exact (div_le_iff₀ (by positivity)).mp h

variable {P : Type*} [TopologicalSpace P]

omit [FiniteDimensional ℂ E] in
theorem closed_maxRay_graph (T : P → E →L[ℂ] E)
    (hc : Continuous (fun z : P × E => (T z.1).reApplyInnerSelf z.2)) :
    IsClosed {z : P × E | z.2 ∈ maxRay (T z.1)} := by
  let F := fun z : P × E => (T z.1).reApplyInnerSelf z.2
  have he : {z : P × E | z.2 ∈ maxRay (T z.1)} =
      {z : P × E | ‖z.2‖ = 1} ∩
      ⋂ y ∈ sphere (0:E) 1, {z : P × E | F (z.1,y) ≤ F z} := by
    ext z
    simp only [maxRay, mem_ofPred_eq, mem_inter_iff, mem_iInter, isMaxOn_iff, F]
  rw [he]
  apply (isClosed_eq (continuous_snd.norm) continuous_const).inter
  exact isClosed_biInter fun y _ => isClosed_le
    (hc.comp (continuous_fst.prodMk (continuous_const (y:=y)))) hc

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]

/-- Simultaneous maximization of three actual Hermitian Rayleigh quotients.
For minima use negatives; the third operator may be the Hermitian dilation.
A sign-reversing endpoint correspondence suffices; it need not be continuous. -/
theorem triple_rayleigh_zero [CompactSpace P] [ConnectedSpace P] [T2Space P]
    [Nontrivial E] [Nontrivial D]
    (A C : P → E →L[ℂ] E) (H : P → D →L[ℂ] D)
    (hA : ∀ p, IsSelfAdjoint (A p)) (hC : ∀ p, IsSelfAdjoint (C p))
    (hH : ∀ p, IsSelfAdjoint (H p))
    (cA : Continuous (fun z:P×E => (A z.1).reApplyInnerSelf z.2))
    (cC : Continuous (fun z:P×E => (C z.1).reApplyInnerSelf z.2))
    (cH : Continuous (fun z:P×D => (H z.1).reApplyInnerSelf z.2))
    (g : P × E × E × D → ℝ) (cg : Continuous g) (p₀ p₁ : P)
    (flip : ∀ u ∈ maxRay (A p₀), ∀ v ∈ maxRay (C p₀), ∀ w ∈ maxRay (H p₀),
      ∃ u' ∈ maxRay (A p₁), ∃ v' ∈ maxRay (C p₁), ∃ w' ∈ maxRay (H p₁),
        g (p₁,u',v',w') = -g (p₀,u,v,w)) :
    ∃ p, ∃ u ∈ maxRay (A p), ∃ v ∈ maxRay (C p), ∃ w ∈ maxRay (H p), g (p,u,v,w)=0 := by
  let := FiniteDimensional.proper_rclike ℂ E
  let := FiniteDimensional.proper_rclike ℂ D
  let G : Set (P × E × E × D) := {z | z.2.1 ∈ maxRay (A z.1) ∧
    z.2.2.1 ∈ maxRay (C z.1) ∧ z.2.2.2 ∈ maxRay (H z.1)}
  have hgc : IsClosed G := ((closed_maxRay_graph A cA).preimage
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
    (((closed_maxRay_graph C cC).preimage
      (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd)))).inter
    ((closed_maxRay_graph H cH).preimage
      (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  have hgcpt : IsCompact G := (isCompact_univ.prod ((isCompact_sphere (0:E) 1).prod
    ((isCompact_sphere (0:E) 1).prod (isCompact_sphere (0:D) 1)))).of_isClosed_subset hgc (by
    intro z hz
    exact ⟨mem_univ _,by simpa using hz.1.1,by simpa using hz.2.1.1,by simpa using hz.2.2.1⟩)
  have hf (p:P) : IsConnected {v | (p,v) ∈ G} :=
    (connected_maxRay (hA p)).prod ((connected_maxRay (hC p)).prod (connected_maxRay (hH p)))
  obtain ⟨⟨u,v,w⟩,hu,hv,hw⟩ := (hf p₀).nonempty
  obtain ⟨u',hu',v',hv',w',hw',hflip⟩ := flip u hu v hv w hw
  let a := (p₀,u,v,w)
  let b := (p₁,u',v',w')
  have ha : a ∈ G := ⟨hu,hv,hw⟩
  have hb : b ∈ G := ⟨hu',hv',hw'⟩
  have aux : ∃ z∈G, g z=0 := by
    rcases le_total (g (p₀,u,v,w)) 0 with hi|hi
    · exact compact_graph_zero hgcpt hf _ cg ha hb hi (by dsimp [b]; linarith)
    · exact compact_graph_zero hgcpt hf _ cg hb ha (by dsimp [b]; linarith) hi
  obtain ⟨⟨p,u,v,w⟩,hz,hg⟩ := aux
  exact ⟨p,u,hz.1,v,hz.2.1,w,hz.2.2,hg⟩

end SN2.QubitFiber
#print axioms SN2.QubitFiber.triple_rayleigh_zero
