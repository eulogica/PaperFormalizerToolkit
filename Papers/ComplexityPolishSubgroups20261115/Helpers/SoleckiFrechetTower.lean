module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetSubgroupModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LocallyConvexCompletion

/-!
# The Solecki tower as Saint-Raymond's canonical family

For a continuous linear bijection from a separable Fréchet space onto a metrizable locally
convex space, the Solecki stages of the image in the completion form Saint-Raymond's
canonical family (1976, Theorem 31). The images of its members in the completion are least
among the subspaces of the corresponding multiplicative Borel classes (Corollary 53). Both
statements are proved here from the characterization of the Solecki stages.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy CanonicalModels
open scoped Ordinal Uniformity

universe u

attribute [local instance]
  SeparableFrechetSpace.instAddCommGroup SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace SeparableFrechetSpace.instSeparableSpace

namespace SoleckiTower

variable {E F : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [BanachTree.FrechetSpace E] [SeparableSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]
  [SeparableSpace F]

local instance polishMultiplicative : PolishSpace (Multiplicative F) :=
  polishSpace_of_separableFrechet F

variable (A : E →L[ℝ] F) (hA : Function.Injective A)

/-- The Solecki stage of the operator range at the given index. -/
noncomputable def stage (a : CountableOrdinal) : PolishSubgroup (Multiplicative F) :=
  soleckiStage (PolishSubgroup.operatorRange A hA) a

theorem stage_isIntrinsicFrechet (a : CountableOrdinal) :
    (stage A hA a).IsIntrinsicFrechet :=
  isIntrinsicFrechet_soleckiStage _ (PolishSubgroup.operatorRange_isIntrinsicFrechet A hA) a

/-- The Solecki stage, as a separable Fréchet space. -/
noncomputable def model (a : CountableOrdinal) : SeparableFrechetSpace.{u} :=
  (stage A hA a).frechetModel (stage_isIntrinsicFrechet A hA a)

/-- The operator, with values in a stage. -/
noncomputable def toModel (a : CountableOrdinal) : E →L[ℝ] (model A hA a).Carrier :=
  PolishSubgroup.operatorToModel A hA (stage_isIntrinsicFrechet A hA a)
    (soleckiStage_contains _ a)

/-- The inclusion of a later stage in an earlier one. -/
noncomputable def transition (a b : CountableOrdinal) (hab : a ≤ b) :
    ModelCLM (model A hA b) (model A hA a) :=
  PolishSubgroup.frechetModelMap (stage_isIntrinsicFrechet A hA b)
    (stage_isIntrinsicFrechet A hA a) (soleckiStage_antitone _ a b hab)

/-- The inclusion of a stage in the target of the operator. -/
noncomputable def incl (a : CountableOrdinal) : ModelToAmbientCLM (model A hA a) F :=
  (stage A hA a).frechetModelIncl (stage_isIntrinsicFrechet A hA a)

theorem incl_injective (a : CountableOrdinal) : Function.Injective (incl A hA a) :=
  Subtype.val_injective

theorem incl_toModel (a : CountableOrdinal) (x : E) : incl A hA a (toModel A hA a x) = A x :=
  rfl

theorem incl_transition (a b : CountableOrdinal) (hab : a ≤ b) (x : (model A hA b).Carrier) :
    incl A hA a (transition A hA a b hab x) = incl A hA b x := rfl

theorem range_incl (a : CountableOrdinal) (x : F) :
    x ∈ Set.range (incl A hA a) ↔ Multiplicative.ofAdd x ∈ (stage A hA a).subgroup :=
  PolishSubgroup.range_frechetModelIncl _ _ x

theorem transition_injective (a b : CountableOrdinal) (hab : a ≤ b) :
    Function.Injective (transition A hA a b hab) :=
  fun _ _ h ↦ incl_injective A hA b (congrArg (incl A hA a) h)

theorem toModel_injective (a : CountableOrdinal) : Function.Injective (toModel A hA a) :=
  fun _ _ h ↦ hA (congrArg (incl A hA a) h)

theorem toModel_denseRange (a : CountableOrdinal) :
    ModelDenseRange (model A hA a) (toModel A hA a) := by
  let H := PolishSubgroup.operatorRange A hA
  have h := soleckiStage_sourceDense H a
  have hmap (y : H.subgroup) : ((soleckiCarrierStage H a).sourceMap y).1 = y.1 :=
    congrArg (fun g : H.subgroup →* Multiplicative F ↦ g y)
      (soleckiCarrierStage H a).sourceMap_to_ambient
  have hset : (Set.range (toModel A hA a) : Set (stage A hA a).subgroup) =
      Set.range (soleckiCarrierStage H a).sourceMap := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨⟨Multiplicative.ofAdd (A x), x, rfl⟩, Subtype.ext (hmap _)⟩
    · rintro _ ⟨⟨_, x, rfl⟩, rfl⟩
      exact ⟨x, Subtype.ext (hmap ⟨_, x, rfl⟩).symm⟩
  exact (congrArg (@Dense (stage A hA a).subgroup (stage A hA a).topology) hset).mpr h

/-- When the range of the operator is dense, the zeroth stage is the whole target. -/
noncomputable def zeroEquiv (hdense : DenseRange A) :
    ModelLinearEquiv (model A hA CountableOrdinal.zero) (Y := F) := by
  have hall (x : F) : Multiplicative.ofAdd x ∈ (stage A hA CountableOrdinal.zero).subgroup := by
    have h0 : stage A hA CountableOrdinal.zero =
      soleckiStageZero (PolishSubgroup.operatorRange A hA) := soleckiStage_zero _
    rw [h0, soleckiStageZero_subgroup]
    exact hdense x
  exact
    { toFun := incl A hA CountableOrdinal.zero
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := PolishSubgroup.operatorToModel (ContinuousLinearMap.id ℝ F) Function.injective_id
        (stage_isIntrinsicFrechet A hA CountableOrdinal.zero) fun x _ ↦ hall x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (incl A hA CountableOrdinal.zero).continuous
      continuous_invFun := (PolishSubgroup.operatorToModel (ContinuousLinearMap.id ℝ F)
        Function.injective_id (stage_isIntrinsicFrechet A hA CountableOrdinal.zero)
          fun x _ ↦ hall x).continuous }

theorem zeroEquiv_apply (hdense : DenseRange A)
    (x : (model A hA CountableOrdinal.zero).Carrier) :
    zeroEquiv A hA hdense x = incl A hA CountableOrdinal.zero x := rfl

/-- The image of a stage in the zeroth stage is least among the subspaces of the
corresponding multiplicative class that contain the image of the operator. -/
theorem isLeast_range_transition (hdense : DenseRange A) (a : CountableOrdinal) :
    IsLeast
      {Z : Submodule ℝ (model A hA CountableOrdinal.zero).Carrier |
        LinearMap.range (toModel A hA CountableOrdinal.zero).toLinearMap ≤ Z ∧
          IsPi (model A hA CountableOrdinal.zero).Carrier (1 + a.val + 1)
            (Z : Set (model A hA CountableOrdinal.zero).Carrier)}
      (LinearMap.range
        (transition A hA CountableOrdinal.zero a (canonicalZero_le a)).toLinearMap) := by
  have hchar := (theorem_characterize_solecki (PolishSubgroup.operatorRange A hA) a).2
  let e := zeroEquiv A hA hdense
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨toModel A hA a x, rfl⟩
  · have hpre := (show IsPi F (1 + a.val + 1) _ from hchar.1.2).preimage e.continuous
    convert hpre using 1
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
  · intro Z hZ
    have hsub : (stage A hA a).subgroup ≤
        (Z.map (incl A hA CountableOrdinal.zero).toLinearMap).toAddSubgroup.toSubgroup := by
      apply hchar.2
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨toModel A hA CountableOrdinal.zero x, hZ.1 ⟨x, rfl⟩, rfl⟩
      · have hpre := hZ.2.preimage e.symm.continuous
        have hset : (e.symm ⁻¹' (Z : Set _) : Set F) =
            Z.map (incl A hA CountableOrdinal.zero).toLinearMap := by
          ext x
          constructor
          · intro hx
            exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
          · rintro ⟨y, hy, rfl⟩
            change e.symm (e y) ∈ Z
            rwa [e.symm_apply_apply]
        exact hset ▸ hpre
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hsub y.2
    have : z = transition A hA CountableOrdinal.zero a (canonicalZero_le a) y :=
      Subtype.ext hzy
    exact this ▸ hz

end SoleckiTower

/-- **Saint-Raymond's canonical family with least images.** -/
theorem saintRaymondFrechetLeastFamily_proof :
    saintRaymondFrechetLeastFamilyStatement.{u} := by
  intro E V _ _ _ _ _ _ _ _ _ _ _ _ f hf
  let : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  have : IsUniformAddGroup V := isUniformAddGroup_of_addCommGroup
  have : UniformContinuousConstSMul ℝ V := uniformContinuousConstSMul_of_continuousConstSMul ℝ V
  have : (𝓤 V).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : SeparableSpace V := hf.2.denseRange.separableSpace f.continuous
  have : BanachTree.FrechetSpace (UniformSpace.Completion V) := completion_frechetSpace V
  let j : V →L[ℝ] UniformSpace.Completion V :=
    { toFun := (↑)
      map_add' := UniformSpace.Completion.coe_add
      map_smul' := UniformSpace.Completion.coe_smul
      cont := UniformSpace.Completion.continuous_coe V }
  let A : E →L[ℝ] UniformSpace.Completion V := j.comp f
  have hj : Function.Injective j := UniformSpace.Completion.coe_injective V
  have hA : Function.Injective A := hj.comp hf.1
  have hdense : DenseRange A :=
    UniformSpace.Completion.denseRange_coe.comp hf.2.denseRange
      (UniformSpace.Completion.continuous_coe V)
  exact ⟨{ N := SoleckiTower.model A hA
           r := SoleckiTower.toModel A hA
           r_injective := SoleckiTower.toModel_injective A hA
           r_dense := SoleckiTower.toModel_denseRange A hA
           v := SoleckiTower.transition A hA
           v_injective := SoleckiTower.transition_injective A hA
           v_comp := fun _ _ _ _ _ _ _ ↦ rfl
           v_r := fun _ _ _ _ ↦ rfl
           n0_equiv := SoleckiTower.zeroEquiv A hA hdense
           n0_r := fun _ ↦ rfl }, SoleckiTower.isLeast_range_transition A hA hdense⟩

end Papers.ComplexityPolishSubgroups20261115

#print axioms Papers.ComplexityPolishSubgroups20261115.saintRaymondFrechetLeastFamily_proof
