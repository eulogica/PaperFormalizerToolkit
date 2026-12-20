module

public import Papers.LiminaryCharacterization20261113.T8
public import Papers.LiminaryCharacterization20261113.Helpers.FellOneRealization
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Separation.Lemmas
public import Toolkit.Foundations.Topology.LocallyCompact

/-! # Topological and separability tools for independent Pedersen ranks -/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

variable {X : Type} [TopologicalSpace X]

/-- [Every countable locally compact Hausdorff space has a basis of sets that are
both open and closed](goal). -/
-- @node: countable_fellOneZeroDimensional
lemma countable_fellOneZeroDimensional [Countable X] [LocallyCompactSpace X]
    [T2Space X] : FellOneZeroDimensional X := by
  exact loc_compact_Haus_tot_disc_of_zero_dim

/-- [The one-point compactification of a locally compact, second-countable Hausdorff
space is second countable](goal). -/
-- @node: onePoint_secondCountable
lemma onePoint_secondCountable [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space X] : SecondCountableTopology (OnePoint X) := by
  exact Toolkit.Foundations.Topology.OnePoint.secondCountableTopology (X := X)

/-- [The space of continuous complex-valued functions vanishing at infinity on a
locally compact, second-countable Hausdorff space is separable in the uniform norm](goal). -/
-- @node: scalarFields_separability
lemma scalarFields_separability [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space X] : SeparableSpace C₀(X, ℂ) := by
  have : SecondCountableTopology (OnePoint X) := onePoint_secondCountable
  let E : C₀(X, ℂ) → C(OnePoint X, ℂ) := fun f ↦
    OnePoint.continuousMapMk f.toContinuousMap 0
      (by simpa only [Filter.coclosedCompact_eq_cocompact,
        ZeroAtInftyContinuousMap.coe_toContinuousMap] using zero_at_infty f)
  have hE : Isometry E := by
    apply Isometry.of_dist_eq
    intro f g
    simp only [dist_eq_norm]
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro x
      induction x using OnePoint.rec with
      | infty => simpa [E, OnePoint.continuousMapMk] using norm_nonneg (f - g)
      | coe x => exact (f - g).toBCF.norm_coe_le_norm x
    · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
      intro x
      exact (E f - E g).norm_coe_le_norm (x : OnePoint X)
  exact hE.isEmbedding.separableSpace

/-- On a locally compact, second-countable Hausdorff space, if [a compact-operator
field is diagonal with the prescribed rank function](hyp:ha) and [is positive](hyp:hpos),
then [the hereditary C*-algebra it generates is separable in norm](goal). -/
-- @node: diagonalHereditary_separability
lemma diagonalHereditary_separability [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X] (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : IsDiagonalField X w a) (hpos : Positive a) :
    Separability (hereditaryAlgebra a) := by
  classical
  have : SeparableSpace C₀(X, ℂ) := scalarFields_separability
  let F (N : ℕ) (g : Fin N → Fin N → C₀(X, ℂ)) : CompactOperatorFields X :=
    ∑ i, ∑ j, matrixEntryField (g i j) i j
  have hcont (i j : ℕ) : Continuous (fun g : C₀(X, ℂ) ↦ matrixEntryField g i j) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro g h
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      matrixEntryField_norm_sub_le g h i j
  have hF (N : ℕ) : Continuous (F N) := by
    apply continuous_finsetSum
    intro i hi
    apply continuous_finsetSum
    intro j hj
    exact (hcont i j).comp ((continuous_apply j).comp (continuous_apply i))
  let S : Set (CompactOperatorFields X) := ⋃ N, Set.range (F N)
  have hS : IsSeparable S := IsSeparable.iUnion (fun N ↦ isSeparable_range (hF N))
  have hself : IsSelfAdjoint a := by
    let := CStarAlgebra.spectralOrder (CompactOperatorFields X)
    let := CStarAlgebra.spectralOrderedRing (CompactOperatorFields X)
    exact (show 0 ≤ a from hpos).isSelfAdjoint
  have hsub : (hereditaryAlgebra a : Set (CompactOperatorFields X)) ⊆ closure S := by
    rw [hereditaryAlgebra_coe_eq_closure_sandwiches hself]
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨c, rfl⟩
    apply isClosed_closure.mem_of_tendsto (diagonalTruncation_sandwich_tendsto w ha c)
    apply Filter.Eventually.of_forall
    intro N
    apply subset_closure
    apply Set.mem_iUnion.mpr
    refine ⟨N, ?_⟩
    refine ⟨fun i j ↦ sandwichMatrixCoefficient (Classical.choose ha) c i j, ?_⟩
    simp only [F, ← Fin.sum_univ_eq_sum_range]
  exact (hS.closure.mono hsub).separableSpace

end Papers.LiminaryCharacterization20261113
