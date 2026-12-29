module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CanonicalModelFamily
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CanonicalModels

universe u

/-- A presentation of a subset as the range of a continuous linear injection from a separable
Banach space. This gives the image formulation of the manuscript's Banach subspace property. -/
structure BanachRangePresentation (F : Type u) [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (S : Set F) where
  Carrier : Type u
  [instNormedAddCommGroup : NormedAddCommGroup Carrier]
  [instNormedSpace : NormedSpace ℝ Carrier]
  [instCompleteSpace : CompleteSpace Carrier]
  [instSeparableSpace : TopologicalSpace.SeparableSpace Carrier]
  embed : Carrier →L[ℝ] F
  injective : Function.Injective embed
  range_eq : Set.range embed = S

/-- Quotienting the Banach domain by the closed kernel gives an injective presentation of the
same subset of the ambient space. -/
theorem banachRangePresentation_of_map {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [T1Space F]
    (A : E →L[ℝ] F) : Nonempty (BanachRangePresentation F (Set.range A)) := by
  let K := A.ker
  letI : IsClosed (K : Set E) := A.isClosed_ker
  letI : TopologicalSpace.SeparableSpace (E ⧸ K) := K.isQuotientMap_mkQL.separableSpace
  let J : E ⧸ K →L[ℝ] F := K.liftQL A le_rfl
  refine ⟨⟨E ⧸ K, J, ?_, ?_⟩⟩
  · exact (LinearMap.ker_eq_bot (f := J.toLinearMap)).mp
      (K.ker_liftQ_eq_bot A.toLinearMap le_rfl le_rfl)
  · exact congrArg (fun S : Submodule ℝ F => (S : Set F))
      (K.range_liftQ A.toLinearMap le_rfl)

/-- The successor canonical model gives a Banach presentation with exactly the ambient range
of its map into `F`. A separate theorem identifies that range with the corresponding Solecki
stage. -/
theorem canonicalSuccessorBanachRange {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [BanachTree.FrechetSpace F] [TopologicalSpace.SeparableSpace F]
    (A : E →L[ℝ] F) (hA : Function.Injective A) (ξ : CountableOrdinal) :
    letI : BanachTree.FrechetSpace E := realBanachFrechet E
    letI : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
    Nonempty (BanachRangePresentation F
      (Set.range (operatorModelToAmbient A hA (canonicalModel A hA) (CountableOrdinal.succ ξ)))) := by
  letI : BanachTree.FrechetSpace E := realBanachFrechet E
  letI : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
  letI : TopologicalSpace.MetrizableSpace (LinearMap.range A.toLinearMap) :=
    TopologicalSpace.MetrizableSpace.subtype (LinearMap.range A.toLinearMap : Set F)
  let M := canonicalModel A hA
  let X := M.model31.N (CountableOrdinal.succ ξ)
  letI : AddCommGroup X.Carrier := X.instAddCommGroup
  letI : Module ℝ X.Carrier := X.instModule
  letI : UniformSpace X.Carrier := X.instUniformSpace
  letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
  letI : BanachTree.FrechetSpace X.Carrier := X.instFrechetSpace
  letI : TopologicalSpace.SeparableSpace X.Carrier := X.instSeparableSpace
  obtain ⟨B⟩ := operatorModel_successor_banach A hA M ξ
  letI : NormedAddCommGroup B.Carrier := B.instNormedAddCommGroup
  letI : NormedSpace ℝ B.Carrier := B.instNormedSpace
  letI : CompleteSpace B.Carrier := B.instCompleteSpace
  letI : TopologicalSpace.SeparableSpace B.Carrier :=
    B.linearEquiv.toHomeomorph.isDenseEmbedding.separableSpace
  let v : X.Carrier →L[ℝ] F := operatorModelToAmbient A hA M (CountableOrdinal.succ ξ)
  let e : X.Carrier ≃L[ℝ] B.Carrier := B.linearEquiv
  refine ⟨⟨B.Carrier, v.comp e.symm.toContinuousLinearMap, ?_, ?_⟩⟩
  · exact (operatorModelToAmbient_injective A hA M (CountableOrdinal.succ ξ)).comp e.symm.injective
  · change Set.range (v.comp e.symm.toContinuousLinearMap) = Set.range v
    ext y
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨e.symm b, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, by simp⟩

#print axioms banachRangePresentation_of_map
#print axioms canonicalSuccessorBanachRange

end Papers.ComplexityPolishSubgroups20261115.CanonicalModels

end
