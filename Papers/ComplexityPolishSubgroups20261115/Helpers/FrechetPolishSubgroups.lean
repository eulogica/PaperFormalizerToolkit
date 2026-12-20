module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeBeforeFrechet
public import Papers.ComplexityPolishSubgroups20261115.Helpers.PolishUniformGroupCompleteness
public import Papers.ComplexityPolishSubgroups20261115.Foundations.AutomaticContinuity
public import Mathlib.Analysis.LocallyConvex.AbsConvex

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace
open scoped Uniformity

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Closure of the literal additive carrier under the original real scalar action. -/
def RealScalarStable (S : Subgroup (Multiplicative X)) : Prop :=
  ∀ (a : ℝ) (x : X), Multiplicative.ofAdd x ∈ S → Multiplicative.ofAdd (a • x) ∈ S

/-- The real submodule has precisely the given subgroup's additive carrier and operations. -/
def realSubmoduleOfStable (S : Subgroup (Multiplicative X)) (h : RealScalarStable S) : Submodule ℝ X where
  carrier := {x | Multiplicative.ofAdd x ∈ S}
  zero_mem' := S.one_mem
  add_mem' := S.mul_mem
  smul_mem' := h

@[simp] theorem mem_realSubmoduleOfStable (S : Subgroup (Multiplicative X))
    (h : RealScalarStable S) (x : X) :
    x ∈ realSubmoduleOfStable S h ↔ Multiplicative.ofAdd x ∈ S := Iff.rfl

namespace PolishSubgroup

variable [TopologicalSpace X] [IsTopologicalGroup (Multiplicative X)]
  [PolishSpace (Multiplicative X)] (H : PolishSubgroup (Multiplicative X))
  (h : RealScalarStable H.subgroup)

/-- The submodule's topology is the original intrinsic Polish-group topology. -/
@[instance_reducible]
def intrinsicRealTopology : TopologicalSpace (realSubmoduleOfStable H.subgroup h) := H.topology

theorem intrinsicRealTopology_polish :
    @PolishSpace (realSubmoduleOfStable H.subgroup h) (H.intrinsicRealTopology h) := H.polish

theorem intrinsicRealTopology_addGroup :
    @IsTopologicalAddGroup (realSubmoduleOfStable H.subgroup h) (H.intrinsicRealTopology h) inferInstance := by
  let : TopologicalSpace H.subgroup := H.topology
  let : IsTopologicalGroup H.subgroup := H.topologicalGroup
  exact inferInstanceAs (IsTopologicalAddGroup (Additive H.subgroup))

/-- The additive uniformity attached to the original intrinsic topology. -/
@[instance_reducible]
noncomputable def intrinsicRealUniformity : UniformSpace (realSubmoduleOfStable H.subgroup h) :=
  let : TopologicalSpace (realSubmoduleOfStable H.subgroup h) := H.intrinsicRealTopology h
  let : IsTopologicalAddGroup (realSubmoduleOfStable H.subgroup h) := H.intrinsicRealTopology_addGroup h
  IsTopologicalAddGroup.rightUniformSpace _

theorem intrinsicRealUniformity_topology :
    (H.intrinsicRealUniformity h).toTopologicalSpace = H.intrinsicRealTopology h := rfl

theorem intrinsicRealUniformity_group :
    @IsUniformAddGroup (realSubmoduleOfStable H.subgroup h) (H.intrinsicRealUniformity h) inferInstance := by
  let : TopologicalSpace (realSubmoduleOfStable H.subgroup h) := H.intrinsicRealTopology h
  let : IsTopologicalAddGroup (realSubmoduleOfStable H.subgroup h) := H.intrinsicRealTopology_addGroup h
  let : UniformSpace (realSubmoduleOfStable H.subgroup h) := H.intrinsicRealUniformity h
  exact isUniformAddGroup_of_addCommGroup

theorem intrinsicRealUniformity_complete :
    @CompleteSpace (realSubmoduleOfStable H.subgroup h) (H.intrinsicRealUniformity h) := by
  let : TopologicalSpace (realSubmoduleOfStable H.subgroup h) := H.intrinsicRealTopology h
  let : UniformSpace (realSubmoduleOfStable H.subgroup h) := H.intrinsicRealUniformity h
  let : IsUniformAddGroup (realSubmoduleOfStable H.subgroup h) := H.intrinsicRealUniformity_group h
  let : PolishSpace (realSubmoduleOfStable H.subgroup h) := H.intrinsicRealTopology_polish h
  exact completeSpace_of_completelyMetrizable_addUniformGroup

/-- Fréchet structure on the actual real submodule, with its original intrinsic topology. -/
def IsIntrinsicFrechet : Prop :=
  ∃ stable : RealScalarStable H.subgroup,
    @BanachTree.FrechetSpace (realSubmoduleOfStable H.subgroup stable) inferInstance inferInstance
      (H.intrinsicRealUniformity stable)

/-- Any compatible Fréchet uniformity on the same intrinsic real submodule
gives the canonical Fréchet presentation by uniqueness of the group uniformity. -/
theorem isIntrinsicFrechet_of_compatibleUniformity
    (u : UniformSpace (realSubmoduleOfStable H.subgroup h))
    (hu : u.toTopologicalSpace = H.intrinsicRealTopology h)
    (hF : @BanachTree.FrechetSpace _ inferInstance inferInstance u) :
    H.IsIntrinsicFrechet := by
  refine ⟨h, ?_⟩
  have he : u = H.intrinsicRealUniformity h :=
    IsUniformAddGroup.ext hF.toIsUniformAddGroup (H.intrinsicRealUniformity_group h)
      (congrArg (fun t ↦ @nhds (realSubmoduleOfStable H.subgroup h) t 0)
        (hu.trans (H.intrinsicRealUniformity_topology h).symm))
  exact he ▸ hF

/-- Intrinsic open sets of the literal submodule have Borel images in X. -/
theorem intrinsicRealTopology_open_image_measurable :
    let M := realSubmoduleOfStable H.subgroup h
    let : TopologicalSpace M := H.intrinsicRealTopology h
    ∀ U : Set M, IsOpen U → @MeasurableSet X (borel X) ((fun x : M ↦ (x : X)) '' U) := by
  dsimp only
  let M := realSubmoduleOfStable H.subgroup h
  let : TopologicalSpace M := H.intrinsicRealTopology h
  let : PolishSpace M := H.intrinsicRealTopology_polish h
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : T2Space X := inferInstanceAs (T2Space (Multiplicative X))
  intro U hU
  have hIncl : Continuous (fun x : M ↦ (x : X)) := H.continuous_inclusion
  exact (hIncl.measurableEmbedding Subtype.val_injective).measurableSet_image.mpr hU.measurableSet

end PolishSubgroup

end Papers.ComplexityPolishSubgroups20261115
