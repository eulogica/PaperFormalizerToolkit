module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootLengthTopology
public import Mathlib.Order.Filter.Bases.Finite

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Filter Set Topology TopologicalSpace
open scoped ENNReal

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] {α : CountableOrdinal} {σ : Ordinal.{0}}

/-- Extract a finite set of genuine node tests with a common positive
radius from an arbitrary identity neighborhood of the intrinsic stage. -/
theorem exists_finite_stageNodeTests_subset_nhds_one (L : GroupNorm G)
    (hL : ∀ a b : G, dist a b = L (a⁻¹ * b))
    (U : Set {x : s.Ambient α G // x ∈ s.stageCarrier σ})
    (hU : U ∈ @nhds _ (s.stageTopology σ)
      ⟨1, (s.mem_stageSubgroup (1 : s.Ambient α G) σ).mp (s.stageSubgroup σ).one_mem⟩) :
    ∃ (F : Finset (s.Node α)) (ε : ℝ≥0∞), 0 < ε ∧
      ∀ x : {x : s.Ambient α G // x ∈ s.stageCarrier σ},
        (∀ u ∈ F, s.nodePseudolength L x.val u < ε) → x ∈ U := by
  classical
  let X := {x : s.Ambient α G // x ∈ s.stageCarrier σ}
  let e : X := ⟨1, (s.mem_stageSubgroup (1 : s.Ambient α G) σ).mp (s.stageSubgroup σ).one_mem⟩
  let I := (s.Leaf α ⊕ s.ActiveNode α σ) × {ε : ℝ≥0∞ // 0 < ε}
  let node (i : I) : s.Node α := i.1.elim Subtype.val Subtype.val
  let tests (i : I) : Set X := {x | s.nodePseudolength L x.val (node i) < i.2.val}
  have hFilter : @nhds X (s.stageTopology σ) e = ⨅ i, 𝓟 (tests i) := by
    rw [s.stage_nhds_one_eq_pseudolengths L hL, iInf_prod, iInf_sum]
    simp only [iInf_subtype', tests, node, Sum.elim_inl, Sum.elim_inr]
    rfl
  change U ∈ @nhds X (s.stageTopology σ) e at hU
  rw [hFilter] at hU
  obtain ⟨D, hD, hDU⟩ := (hasBasis_iInf_principal_finite tests).mem_iff.mp hU
  let ε := hD.toFinset.inf fun i ↦ i.2.val
  have hε : 0 < ε :=
    (Finset.lt_inf_iff (by simp : (0 : ℝ≥0∞) < ⊤)).mpr (fun i _ ↦ i.2.property)
  refine ⟨hD.toFinset.image node, ε, hε, ?_⟩
  intro x hx
  apply hDU
  refine mem_iInter₂.mpr fun i hi ↦ ?_
  have hiD : i ∈ hD.toFinset := hD.mem_toFinset.mpr hi
  exact (hx (node i) (Finset.mem_image_of_mem node hiD)).trans_le (Finset.inf_le hiD)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
