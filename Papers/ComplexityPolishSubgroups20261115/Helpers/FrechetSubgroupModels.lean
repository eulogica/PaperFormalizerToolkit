module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetCanonicalSoleckiImage

/-!
# Fréchet models of the Solecki stages of an operator range

An injective continuous linear operator between separable Fréchet spaces has a Polishable
range. Each Solecki stage of the range is a real subspace of the target, and its own Polish
topology is a separable Fréchet topology. The stages, with the operator and the literal
inclusions, therefore form a coherent family of Fréchet models. Their images in the target
are least among the subspaces of the corresponding multiplicative Borel class.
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

namespace PolishSubgroup

variable {F : Type u} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [BanachTree.FrechetSpace F] [SeparableSpace F]

local instance polishMultiplicative : PolishSpace (Multiplicative F) :=
  polishSpace_of_separableFrechet F

/-- A Polish subgroup that is a Fréchet subspace, as a separable Fréchet space with its own
topology. -/
noncomputable def frechetModel (K : PolishSubgroup (Multiplicative F))
    (hK : K.IsIntrinsicFrechet) : SeparableFrechetSpace.{u} where
  Carrier := realSubmoduleOfStable K.subgroup hK.choose
  instUniformSpace := K.intrinsicRealUniformity hK.choose
  instTopologicalSpace := K.intrinsicRealTopology hK.choose
  instFrechetSpace := hK.choose_spec
  instSeparableSpace := by
    let := K.intrinsicRealTopology hK.choose
    have := K.intrinsicRealTopology_polish hK.choose
    infer_instance
  topology_eq_uniform := rfl

/-- The literal inclusion of the model in the ambient space. -/
noncomputable def frechetModelIncl (K : PolishSubgroup (Multiplicative F))
    (hK : K.IsIntrinsicFrechet) : ModelToAmbientCLM (K.frechetModel hK) F where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := K.continuous_inclusion

theorem frechetModelIncl_injective (K : PolishSubgroup (Multiplicative F))
    (hK : K.IsIntrinsicFrechet) : Function.Injective (K.frechetModelIncl hK) :=
  Subtype.val_injective

theorem range_frechetModelIncl (K : PolishSubgroup (Multiplicative F))
    (hK : K.IsIntrinsicFrechet) (x : F) :
    x ∈ Set.range (K.frechetModelIncl hK) ↔ Multiplicative.ofAdd x ∈ K.subgroup :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- The literal inclusion between two such models is continuous. -/
noncomputable def frechetModelMap {H K : PolishSubgroup (Multiplicative F)}
    (hH : H.IsIntrinsicFrechet) (hK : K.IsIntrinsicFrechet) (h : H.subgroup ≤ K.subgroup) :
    ModelCLM (H.frechetModel hH) (K.frechetModel hK) where
  toFun x := ⟨x.1, h x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_subgroup_inclusion h

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [BanachTree.FrechetSpace E] [SeparableSpace E]

/-- The range of an injective operator, with the topology of the domain. -/
noncomputable def operatorRange (A : E →L[ℝ] F) (hA : Function.Injective A) :
    PolishSubgroup (Multiplicative F) :=
  haveI : PolishSpace E := polishSpace_of_separableFrechet E
  ofContinuousInjectiveLinearMap A.toLinearMap A.continuous hA

theorem mem_operatorRange (A : E →L[ℝ] F) (hA : Function.Injective A) (x : F) :
    Multiplicative.ofAdd x ∈ (operatorRange A hA).subgroup ↔ x ∈ Set.range A := Iff.rfl

theorem operatorRange_isIntrinsicFrechet (A : E →L[ℝ] F) (hA : Function.Injective A) :
    (operatorRange A hA).IsIntrinsicFrechet :=
  haveI : PolishSpace E := polishSpace_of_separableFrechet E
  ofContinuousInjectiveLinearMap_isIntrinsicFrechet A.toLinearMap A.continuous hA

/-- The operator, with values in the model of a Fréchet subspace that contains its range. -/
noncomputable def operatorToModel (A : E →L[ℝ] F) (hA : Function.Injective A)
    {K : PolishSubgroup (Multiplicative F)} (hK : K.IsIntrinsicFrechet)
    (h : (operatorRange A hA).subgroup ≤ K.subgroup) :
    E →L[ℝ] (K.frechetModel hK).Carrier where
  toFun x := ⟨A x, h ⟨x, rfl⟩⟩
  map_add' x y := Subtype.ext (map_add A x y)
  map_smul' c x := Subtype.ext (map_smul A c x)
  cont := by
    have : PolishSpace E := polishSpace_of_separableFrechet E
    have : PolishSpace (Multiplicative E) := inferInstanceAs (PolishSpace E)
    let e := rangeHomeomorph A.toLinearMap.toAddMonoidHom.toMultiplicative A.continuous hA
    exact @Continuous.comp E (operatorRange A hA).subgroup K.subgroup _
      (operatorRange A hA).topology K.topology _ _ (continuous_subgroup_inclusion h)
      (@Homeomorph.continuous E (operatorRange A hA).subgroup _ (operatorRange A hA).topology e)

end PolishSubgroup

end Papers.ComplexityPolishSubgroups20261115
