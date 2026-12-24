import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic

/-! The set-valued intermediate-value step in the two-row alignment.
A compact graph over a connected Hausdorff parameter, with connected
nonempty fibres, suffices. No continuously chosen eigenvectors are needed. -/
open Set Topology
namespace SN2.QubitFiber

theorem compact_fibre_connected {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] [ConnectedSpace Y]
    (p : X → Y) (hp : Continuous p)
    (hf : ∀ y, IsConnected (p ⁻¹' {y})) : IsConnected (univ : Set X) := by
  have hsurj : Function.Surjective p := by
    intro y
    obtain ⟨x,hx⟩ := (hf y).nonempty
    exact ⟨x,hx⟩
  have hQ := hp.isClosedMap.isQuotientMap hp hsurj
  simpa using hQ.isCoinducing.isConnected_preimage_of_isClosed hf
    (t := (univ : Set Y)) isClosed_univ isConnected_univ

theorem zero_of_compact_fibres {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] [ConnectedSpace Y]
    (p : X → Y) (hp : Continuous p)
    (hf : ∀ y, IsConnected (p ⁻¹' {y})) (g : X → ℝ) (hg : Continuous g)
    {a b : X} (ha : g a ≤ 0) (hb : 0 ≤ g b) : ∃ x, g x = 0 := by
  obtain ⟨x,_,hx⟩ := (compact_fibre_connected p hp hf).isPreconnected.intermediate_value
    (mem_univ a) (mem_univ b) hg.continuousOn (show 0∈Icc (g a) (g b) from ⟨ha,hb⟩)
  exact ⟨x,hx⟩

/-- Apply to the closed set of all compatible minimizing vectors and
singular pairs. Points at the two ends may be chosen independently. -/
theorem compact_graph_zero {P V : Type*} [TopologicalSpace P] [TopologicalSpace V]
    [T2Space P] [ConnectedSpace P]
    {G : Set (P × V)} (hG : IsCompact G)
    (hf : ∀ p, IsConnected {v | (p,v) ∈ G}) (g : P × V → ℝ) (hg : Continuous g)
    {a b : P × V} (ha : a ∈ G) (hb : b ∈ G) (ha' : g a ≤ 0) (hb' : 0 ≤ g b) :
    ∃ z ∈ G, g z=0 := by
  let : CompactSpace G := isCompact_iff_compactSpace.mp hG
  let π : G → P := fun x => x.1.1
  have hπ : Continuous π := continuous_fst.comp continuous_subtype_val
  have hf' (p : P) : IsConnected (π ⁻¹' {p}) := by
    let F := {v : V | (p,v) ∈ G}
    let : ConnectedSpace F := (isConnected_iff_connectedSpace.mp (hf p))
    let f : F → G := fun v => ⟨(p,v.1),v.2⟩
    have h : Continuous f := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    have he : range f = π ⁻¹' {p} := by
      ext z
      constructor
      · rintro ⟨v,rfl⟩; rfl
      · intro hz
        have hp : z.val.1=p := hz
        have hv : (p,z.val.2) ∈ G := by rw [← hp]; exact z.property
        exact ⟨⟨z.val.2,hv⟩,Subtype.ext (Prod.ext hp.symm rfl)⟩
    rw [←he]
    exact isConnected_range h
  obtain ⟨x,hx⟩ := zero_of_compact_fibres π hπ hf' (fun x : G => g x.1)
    (hg.comp continuous_subtype_val) (a:=⟨a,ha⟩) (b:=⟨b,hb⟩) ha' hb'
  exact ⟨x.val,x.property,hx⟩

theorem closed_graph_zero {P V : Type*} [TopologicalSpace P] [TopologicalSpace V]
    [CompactSpace P] [CompactSpace V] [T2Space P] [ConnectedSpace P]
    {G : Set (P × V)} (hG : IsClosed G)
    (hf : ∀ p, IsConnected {v | (p,v) ∈ G}) (g : P × V → ℝ) (hg : Continuous g)
    {a b : P × V} (ha : a ∈ G) (hb : b ∈ G) (ha' : g a ≤ 0) (hb' : 0 ≤ g b) :
    ∃ z ∈ G, g z=0 :=
  compact_graph_zero hG.isCompact hf g hg ha hb ha' hb'

/-- Degenerate eigenspaces are allowed: the entire unit sphere in each
nonzero complex eigenspace is connected, including complex dimension one. -/
theorem connected_unit_vectors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (S : Submodule ℂ E) (hne : ∃ x : S, x ≠ 0) :
    IsConnected {x : E | x ∈ S ∧ ‖x‖ = 1} := by
  let : Nontrivial S := nontrivial_iff_exists_ne (0:S) |>.mpr hne
  have hd : 1 < Module.rank ℝ S := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [finrank_real_of_complex]
    have hp : 0 < Module.finrank ℂ S := Module.finrank_pos
    omega
  have h := (isConnected_sphere hd (0:S) (by norm_num : (0:ℝ) ≤ 1)).image
    Subtype.val (by fun_prop)
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    exact ⟨⟨x,hx⟩,by simpa using hn,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.property,by simpa using hz⟩

end SN2.QubitFiber
