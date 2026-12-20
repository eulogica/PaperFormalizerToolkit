module

public import Papers.DixmierSpectra260926319v2.Certificate.PublishedDiscreteAmenability
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedNonTypeI
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicStrictSpectrumComparison

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

local notation "Γ" => SL3Integer
local notation "K" => SL3DyadicCompletion

noncomputable local instance dyadicAntiliminarityAction : MulAction Γ K :=
  compactDenseTranslationAction sl3DyadicCompletionMap
local instance dyadicAntiliminarityContinuousAction : ContinuousConstSMul Γ K where
  continuous_const_smul g := by
    change Continuous (fun x : K => sl3DyadicCompletionMap g * x)
    exact continuous_const.mul continuous_id

local notation "B" => ReducedPointCrossedProduct Γ K

/-- The concrete crossed product is infinite dimensional. -/
theorem sl3DyadicCrossedProduct_not_finiteDimensional : ¬ FiniteDimensional ℂ B := by
  letI : Infinite Γ := sl3Integer_infinite
  exact reducedPointCrossedProduct_not_finiteDimensional (1 : K)

/-- In every irreducible representation, the image contains no nonzero
compact operator. -/
theorem sl3DyadicCrossedProduct_antiliminary (π : IrreducibleRepresentation B)
    {a : B} (ha : IsCompactOperator (π.val.hom a)) : a = 0 :=
  eq_zero_of_irreducibleRepresentation_compact_of_simple sl3Dyadic_crossedProduct_simple
    sl3DyadicCrossedProduct_not_finiteDimensional π ha

/-- The same algebra fails the Type I compact-containment condition. -/
theorem sl3DyadicCrossedProduct_not_isTypeI : ¬ IsTypeI B := by
  classical
  letI : Infinite Γ := sl3Integer_infinite
  exact reducedPointCrossedProduct_not_isTypeI sl3Dyadic_crossedProduct_simple
    (1 : K) (fun g => sl3DyadicCompactAction.1 g (1 : K))

#print axioms sl3DyadicCrossedProduct_antiliminary
#print axioms sl3DyadicCrossedProduct_not_isTypeI

end Papers.DixmierSpectra260926319v2.Certificate
