module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeAllStages

/-!
# Actual weighted tree spaces for the fixed simultaneous cofinal system

This is the downstream aggregate API: concrete leaf-space types, their actual
normed structures and projective Frechet structures. Every exported fact is
instantiated at the proved chosenCofinalSystem; no cofinal witness or desired
Banach/Frechet property is supplied by the caller. Source proof-credit and the
pipeline's runtime architecture flag remain separate from this local API.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open TopologicalSpace
open SequenceGroups

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual X_gamma family for a simultaneously fixed, proved cofinal system. -/
abbrev weightedTreeSpace (α : CountableOrdinal) (γ : Ordinal) :=
  treeSpace chosenCofinalSystem (Z := Z) (α := α) γ

/-- The actual literal X_<gamma intersection for the same fixed tree. -/
abbrev weightedBeforeSpace (α : CountableOrdinal) (γ : Ordinal) :=
  beforeSpace chosenCofinalSystem (Z := Z) (α := α) γ

/-- The actual zero/positive stage normed group, with the prescribed norm. -/
@[instance_reducible]
noncomputable def weightedTreeNormedAddCommGroup (α : CountableOrdinal) (γ : Ordinal) :
    NormedAddCommGroup (weightedTreeSpace (Z := Z) α γ) :=
  allStageNormedAddCommGroup chosenCofinalSystem γ

/-- The real scalar structure is selected together with that same normed group. -/
@[instance_reducible]
noncomputable def weightedTreeNormedSpace (α : CountableOrdinal) (γ : Ordinal) :
    let := weightedTreeNormedAddCommGroup (Z := Z) α γ
    NormedSpace ℝ (weightedTreeSpace (Z := Z) α γ) :=
  allStageNormedSpace chosenCofinalSystem γ

/-- Exact norm correspondence for every stage, including zero. -/
theorem weightedTree_norm (α : CountableOrdinal) (γ : Ordinal)
    (x : weightedTreeSpace (Z := Z) α γ) :
    let := weightedTreeNormedAddCommGroup (Z := Z) α γ
    ‖x‖ = prescribedNorm chosenCofinalSystem x :=
  allStage_norm chosenCofinalSystem γ x

/-- Exact topology correspondence for precisely the selected norm metric. -/
theorem weightedTree_topology (α : CountableOrdinal) (γ : Ordinal) :
    let m := (weightedTreeNormedAddCommGroup (Z := Z) α γ).toMetricSpace
    m.toUniformSpace.toTopologicalSpace = treeTopology chosenCofinalSystem γ :=
  allStage_topology chosenCofinalSystem γ

/-- Actual complete norm uniformities, not ambient subtype completeness. -/
theorem weightedTree_complete [CompleteSpace Z] (α : CountableOrdinal) (γ : Ordinal) :
    @CompleteSpace (weightedTreeSpace (Z := Z) α γ)
      (weightedTreeNormedAddCommGroup (Z := Z) α γ).toMetricSpace.toUniformSpace :=
  allStage_complete chosenCofinalSystem γ

/-- Actual separable norm topologies for the same concrete stage types. -/
theorem weightedTree_separable [SeparableSpace Z] (α : CountableOrdinal) (γ : Ordinal) :
    let m := (weightedTreeNormedAddCommGroup (Z := Z) α γ).toMetricSpace
    @SeparableSpace (weightedTreeSpace (Z := Z) α γ) m.toUniformSpace.toTopologicalSpace :=
  allStage_separable chosenCofinalSystem γ

/-- Literal lower-stage inclusions obey the exact prescribed norm bound. -/
theorem weightedTree_inclusion_norm_le (α : CountableOrdinal) {ξ γ : Ordinal}
    (hξγ : ξ < γ) (x : weightedTreeSpace (Z := Z) α γ) :
    prescribedNorm chosenCofinalSystem (treeInclusion chosenCofinalSystem hξγ.le x) ≤
      prescribedNorm chosenCofinalSystem x :=
  prescribedNorm_inclusion_le chosenCofinalSystem hξγ x

/-- Actual node evaluation is continuous for the exact source topology. -/
theorem weightedTree_nodeContinuous (α : CountableOrdinal) (γ : Ordinal)
    (u : chosenCofinalSystem.Node α) (hu : (chosenCofinalSystem.level u).val ≤ γ) :
    @Continuous (weightedTreeSpace (Z := Z) α γ) Z
      (treeTopology chosenCofinalSystem γ) inferInstance
      (fun x ↦ nodeValue chosenCofinalSystem x.val u) :=
  continuous_nodeValue chosenCofinalSystem u hu

/-- The actual positive-level projective intersection is a real Frechet space. -/
theorem weightedBefore_frechet [CompleteSpace Z] (α γ : CountableOrdinal)
    (hγ : γ.val ≠ 0) :
    let := beforeAddCommGroup chosenCofinalSystem (Z := Z) (α := α) hγ
    let := beforeModule chosenCofinalSystem (Z := Z) (α := α) hγ
    let := beforeProjectiveUniformity chosenCofinalSystem (Z := Z) (α := α) hγ
    FrechetSpace (weightedBeforeSpace (Z := Z) α γ.val) :=
  beforeFrechetSpace chosenCofinalSystem hγ

/-- Its complete group uniformity induces exactly all earlier source norm topologies. -/
theorem weightedBefore_topology (α γ : CountableOrdinal) (hγ : γ.val ≠ 0) :
    (beforeProjectiveUniformity chosenCofinalSystem (Z := Z) (α := α) hγ).toTopologicalSpace =
      beforeTopology chosenCofinalSystem γ.val :=
  beforeProjectiveUniformity_topology chosenCofinalSystem hγ

/-- Source projective separability for the concrete fixed-cofinal intersection. -/
theorem weightedBefore_separable [SeparableSpace Z] (α γ : CountableOrdinal)
    (hγ : γ.val ≠ 0) :
    @SeparableSpace (weightedBeforeSpace (Z := Z) α γ.val)
      (beforeTopology chosenCofinalSystem γ.val) :=
  beforeTopology_separable chosenCofinalSystem hγ

end Papers.ComplexityPolishSubgroups20261115.BanachTree
