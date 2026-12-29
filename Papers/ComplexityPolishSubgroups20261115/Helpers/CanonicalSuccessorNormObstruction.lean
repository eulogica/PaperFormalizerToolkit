module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CanonicalModelFamily
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NormClosedFirstWeakStarDerivative
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorExtensionCanonicalInputs

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace CanonicalModels BidualImages
open scoped Uniformity

universe u

attribute [local instance] SeparableFrechetSpace.instAddCommGroup SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace SeparableFrechetSpace.instSeparableSpace
attribute [local instance] boundedImages_model_isTopologicalAddGroup boundedImages_model_continuousSMul
  boundedImages_model_polishSpace

/-- At a successor below the relative inverse rank, the actual adjoint-derived
subspace cannot be norm closed. The predecessor is the transpose range of the
canonical model and is total by injectivity of the canonical map. -/
theorem canonical_successor_adjointDerived_not_normClosed {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F] [SeparableSpace F]
    (A : E →L[ℝ] F) (hA : Function.Injective A) (η : CountableOrdinal)
    (hInv : ¬ InverseBorelClassLE (modelRangeInverse (A : E → F)) η.succ) :
    let _ : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
    ¬ IsClosed (StrongDual.toWeakDual ⁻¹'
      WeakStarDerivative.transfinite (WeakStarDerivative.adjointImage A) η.succ) := by
  let _ : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
  let _ : BanachTree.FrechetSpace E := realBanachFrechet E
  let _ : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let _ : (𝓤 F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let _ : PolishSpace E := inferInstance
  let _ : PolishSpace F := inferInstance
  let _ : MetrizableSpace (LinearMap.range A.toLinearMap) :=
    boundedImages_operator_range_metrizable A
  let M := canonicalModel A hA
  let X := M.model31.N η
  let r := M.model31.r η
  let _ : SeparatingDual ℝ X.Carrier := by
    rw [X.topology_eq_uniform]
    let _ : TopologicalSpace X.Carrier := X.instUniformSpace.toTopologicalSpace
    infer_instance
  let L := strongTransposeRange r
  have hTotal : MTotal L := (MTotal_strongTransposeRange_iff r).mpr (M.model31.r_injective η)
  have hStage : WeakStarDerivative.first (pMWeakSubspace L) =
      WeakStarDerivative.transfinite (WeakStarDerivative.adjointImage A) η.succ := by
    rw [show L = strongTransposeRange r from rfl, weakSubspace_strongTransposeRange_eq_modelTransposeRange]
    change WeakStarDerivative.first (ModelTransposeRange (M.model31.N η) (M.model31.r η)) = _
    rw [operatorModelTransposeRange_eq_adjointDerived A hA M η,
      WeakStarDerivative.transfinite_succ_eq_first]
  dsimp only
  intro hClosed
  have hFull := firstWeakStarDerivative_eq_univ_of_normClosed L hTotal (by rwa [hStage])
  rw [hStage] at hFull
  exact hInv ((range_adjoint_derived_set_criterion A hA η.succ).mpr hFull)

end Papers.ComplexityPolishSubgroups20261115
