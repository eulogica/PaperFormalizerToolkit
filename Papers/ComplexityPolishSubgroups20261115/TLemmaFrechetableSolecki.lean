module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetFirstStageCarrier
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetIntrinsicConvexity
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiStageOneIdentification

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open TopologicalSpace
open scoped Uniformity

section FirstConstruction

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
  [IsTopologicalGroup (Multiplicative X)] [PolishSpace (Multiplicative X)]

/-- The explicit first construction is Fréchet with its existing Polish
topology, including the ordinary real scalar operations. -/
theorem isIntrinsicFrechet_soleckiFirst (H : PolishSubgroup (Multiplicative X))
    (hH : H.IsIntrinsicFrechet) : (soleckiFirstPolishSubgroup H).IsIntrinsicFrechet := by
  obtain ⟨stable, hF⟩ := hH
  have stableK := realScalarStable_soleckiFirst H stable hF.toContinuousSMul
  exact ⟨stableK, (soleckiFirstPolishSubgroup H).intrinsicReal_frechet_of_absConvexBasis stableK
    (soleckiFirst_absConvexBasis H stable hF.toContinuousSMul hF.toLocallyConvexSpace stableK)⟩

end FirstConstruction

section SeparableFrechetAmbient

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X]
  [BanachTree.FrechetSpace X] [SeparableSpace X]

local instance : PolishSpace (Multiplicative X) := by
  let : (𝓤 X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact inferInstanceAs (PolishSpace X)

/-- Lemma 10.2 for an arbitrary real Fréchet subspace. The first ordinal
stage carries the compatible Fréchet structure on its original intrinsic topology. -/
-- @node: lem:lemma-frechetable-solecki
lemma frechetable_solecki (Y : PolishSubgroup (Multiplicative X))
    (hY : Y.IsIntrinsicFrechet) : (soleckiStage Y CountableOrdinal.one).IsIntrinsicFrechet := by
  rw [soleckiStage_one_eq_first Y]
  exact isIntrinsicFrechet_soleckiFirst Y hY

end SeparableFrechetAmbient

end Papers.ComplexityPolishSubgroups20261115
