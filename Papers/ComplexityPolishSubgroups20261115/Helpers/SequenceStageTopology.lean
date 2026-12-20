module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRowModel

/-!
# Uniform child-row topology versus the compact convergent-row model

Restriction of a continuous row on OnePoint Nat to its finite coordinates is a
uniform embedding. The infinity coordinate adds no larger distance: its distance
is the limit of the finite-coordinate distances. This is the topology bridge needed
to identify the closed-model transport with the paper's uniform-row/q_u topology.
No equality of stage topologies is assumed or yet asserted by this first layer.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology Metric
open scoped OnePoint Uniformity

section ConvergentRows

variable {G : Type*} [MetricSpace G]

/-- Uniform/sup distance is already controlled on the finite row coordinates. -/
theorem convergentRow_dist_le_iff (f g : C(OnePoint ℕ, G)) (r : ℝ) :
    dist f g ≤ r ↔ ∀ n : ℕ, dist (f n) (g n) ≤ r := by
  constructor
  · intro h n
    exact (ContinuousMap.dist_apply_le_dist (n : OnePoint ℕ)).trans h
  · intro h
    apply ContinuousMap.dist_le_iff_of_nonempty.2
    intro a
    refine OnePoint.rec ?_ (fun n ↦ h n) a
    exact le_of_tendsto
      (((OnePoint.continuous_iff_from_nat f).1 f.continuous).dist
        ((OnePoint.continuous_iff_from_nat g).1 g.continuous))
      (Filter.Eventually.of_forall h)

/-- The exact row map used by the manuscript's uniform child-row topology. -/
def rowRestriction (f : C(OnePoint ℕ, G)) : UniformFun ℕ G :=
  UniformFun.ofFun (fun n : ℕ ↦ f n)

theorem rowRestriction_isUniformInducing :
    IsUniformInducing (rowRestriction (G := G)) := by
  rw [(uniformity_basis_dist_le (α := C(OnePoint ℕ, G))).isUniformInducing_iff
    (UniformFun.hasBasis_uniformity_of_basis ℕ G uniformity_basis_dist_le)]
  constructor
  · intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro f g hfg
    change ∀ n : ℕ, dist (f n) (g n) ≤ ε
    exact fun n ↦ (ContinuousMap.dist_apply_le_dist (n : OnePoint ℕ)).trans hfg
  · intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro f g hfg
    change dist f g ≤ ε
    exact (convergentRow_dist_le_iff f g ε).2 hfg

theorem rowRestriction_injective : Function.Injective (rowRestriction (G := G)) := by
  intro f g h
  apply dist_eq_zero.1
  apply le_antisymm ?_ dist_nonneg
  apply (convergentRow_dist_le_iff f g 0).2
  intro n
  have hn := congrArg (fun u : UniformFun ℕ G ↦ UniformFun.toFun u n) h
  change f (n : OnePoint ℕ) = g n at hn
  simpa only [hn, dist_self] using (le_rfl : (0 : ℝ) ≤ 0)

theorem rowRestriction_isUniformEmbedding :
    IsUniformEmbedding (rowRestriction (G := G)) :=
  { rowRestriction_isUniformInducing with injective := rowRestriction_injective }

theorem continuous_iff_rowRestriction {X : Type*} [TopologicalSpace X]
    (f : X → C(OnePoint ℕ, G)) :
    Continuous f ↔ Continuous (rowRestriction ∘ f) :=
  rowRestriction_isUniformInducing.isInducing.continuous_iff

end ConvergentRows

section StageComparison

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] {α : CountableOrdinal} {γ : Ordinal}

theorem continuous_stageLeaf (z : s.Leaf α) :
    @Continuous (s.stageSubgroup (G := G) (α := α) γ) G (s.stageTopology γ)
      inferInstance (fun x ↦ x.val z) :=
  continuous_iff_le_induced.2 (inf_le_left.trans (iInf_le _ z))

theorem continuous_stageRow (u : s.ActiveNode α γ) :
    @Continuous (s.stageSubgroup (G := G) (α := α) γ) (UniformFun ℕ G)
      (s.stageTopology γ) inferInstance
      (fun x ↦ UniformFun.ofFun (s.row x.val u.val u.property.1)) :=
  continuous_iff_le_induced.2 (inf_le_right.trans (iInf_le _ u))

theorem continuous_stageToCompatible :
    @Continuous (s.stageSubgroup (G := G) (α := α) γ)
      (s.compatibleSubgroup (G := G) (α := α) (γ := γ))
      (s.stageTopology γ) inferInstance s.stageToCompatible := by
  let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) γ) := s.stageTopology γ
  change Continuous (s.stageToCompatible (G := G) (α := α) (γ := γ))
  apply continuous_induced_rng.2
  change Continuous (fun x : s.stageSubgroup (G := G) (α := α) γ ↦
    (x.val, fun u : s.ActiveNode α γ ↦ OnePoint.continuousMapMkNat
      (s.row x.val u.val u.property.1) (s.nodeValue x.val u.val)
      (s.row_tendsto_nodeValue x.val u.val u.property.1
        (x.property u.val u.property.1 u.property.2))))
  apply Continuous.prodMk
  · exact continuous_pi fun z ↦ s.continuous_stageLeaf z
  · apply continuous_pi
    intro u
    apply (continuous_iff_rowRestriction _).2
    exact s.continuous_stageRow u

/-- The actual leaf projection regarded as a map into the original stage subgroup. -/
noncomputable def compatibleToStage (z : s.compatibleSubgroup (G := G) (α := α) (γ := γ)) :
    s.stageSubgroup (G := G) (α := α) γ :=
  ⟨s.leafProjection z, s.leafProjection_mem_stage z⟩

theorem continuous_compatibleToStage :
    @Continuous (s.compatibleSubgroup (G := G) (α := α) (γ := γ))
      (s.stageSubgroup (G := G) (α := α) γ) inferInstance (s.stageTopology γ)
      s.compatibleToStage := by
  change Continuous[inferInstance, s.stageTopology γ] s.compatibleToStage
  unfold stageTopology
  apply continuous_iff_coinduced_le.2
  apply le_inf
  · apply le_iInf
    intro z
    apply continuous_iff_coinduced_le.1
    apply continuous_induced_rng.2
    exact (continuous_apply z).comp s.continuous_leafProjection
  · apply le_iInf
    intro u
    apply continuous_iff_coinduced_le.1
    apply continuous_induced_rng.2
    change Continuous (fun z : s.compatibleSubgroup (G := G) (α := α) (γ := γ) ↦
      UniformFun.ofFun (s.row z.val.1 u.val u.property.1))
    have hc : Continuous (fun z : s.compatibleSubgroup (G := G) (α := α) (γ := γ) ↦
        rowRestriction (z.val.2 u)) :=
      rowRestriction_isUniformInducing.uniformContinuous.continuous.comp
        ((continuous_apply u).comp (continuous_snd.comp continuous_subtype_val))
    convert hc using 1
    funext z
    exact congrArg UniformFun.ofFun (s.row_eq_modelRow z.val z.property u)

/-- The genuine initial uniform-row topology is exactly the closed graph's topology. -/
noncomputable def stageRowHomeomorph :
    @Homeomorph (s.stageSubgroup (G := G) (α := α) γ)
      (s.compatibleSubgroup (G := G) (α := α) (γ := γ))
      (s.stageTopology γ) inferInstance := by
  let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) γ) := s.stageTopology γ
  exact
    { toEquiv :=
        { toFun := s.stageToCompatible
          invFun := s.compatibleToStage
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun z ↦ s.leafProjection_injective (by rfl) }
      continuous_toFun := s.continuous_stageToCompatible
      continuous_invFun := s.continuous_compatibleToStage }

theorem stageTopology_polish [CompleteSpace G] [SecondCountableTopology G] :
    @PolishSpace (s.stageSubgroup (G := G) (α := α) γ) (s.stageTopology γ) := by
  let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) γ) := s.stageTopology γ
  exact s.stageRowHomeomorph.isClosedEmbedding.polishSpace

end StageComparison
end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
