module

public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicAntiliminarity
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicNonNuclearityPublishedExpectation
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicPublishedExactness

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace Toolkit.Foundations.Operator.Nuclearity Toolkit.Tricks.Analysis.Normed
open scoped CStarAlgebra

local notation "Γ" => SL3Integer
local notation "K" => SL3DyadicCompletion

noncomputable local instance dyadicStructureAction : MulAction Γ K :=
  compactDenseTranslationAction sl3DyadicCompletionMap

local instance dyadicStructureContinuousAction : ContinuousConstSMul Γ K where
  continuous_const_smul g := by
    change Continuous (fun x : K => sl3DyadicCompletionMap g * x)
    exact continuous_const.mul continuous_id

local notation "B" => ReducedPointCrossedProduct Γ K

/-- The structural proposition in §6.2. The crossed product carries its
unital C*-algebra structure, and antiliminarity is stated in terms of
compact operators in irreducible representations. -/
theorem sl3Dyadic_structural_properties :
    IsTopologicallySimpleCStarAlgebra B ∧ SeparableSpace B ∧
      CStarExact.{0,0} B ∧ ¬ HasUniqueCStarTensorNorm.{0,0} B ∧
      (∀ (π : IrreducibleRepresentation B) (a : B),
        IsCompactOperator (π.val.hom a) → a = 0) := by
  refine ⟨sl3Dyadic_crossedProduct_simple, sl3Dyadic_crossedProduct_separableSpace,
    sl3DyadicCrossedProduct_exact_of_published_preservation,
    sl3DyadicCrossedProduct_not_nuclear_of_published_expectation, ?_⟩
  intro π a h
  exact sl3DyadicCrossedProduct_antiliminary π h

#print axioms sl3Dyadic_structural_properties

end Papers.DixmierSpectra260926319v2.Certificate
