module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointHaarRetractionCP
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The invariant-state expectation

The coefficientwise extension of an equivariant completely positive map
to reduced crossed products is stated by Kirchberg and Wassermann,
Documenta Mathematica 4 (1999), p. 516, and in Brown and Ozawa,
Exercise 4.1.4. We use only the instance of averaging from the
commutative coefficient algebra to the trivial scalar action. It is proved
here: the expectation is the average of the point representations.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory
open scoped CStarAlgebra

variable (Γ X : Type*) [Group Γ] [MulAction Γ X]
  [TopologicalSpace X] [CompactSpace X] [ContinuousConstSMul Γ X]
  [MeasurableSpace X] [BorelSpace X]

local notation "B" => ReducedPointCrossedProduct Γ X
local notation "G" => ReducedRegularGroupAlgebra Γ

set_option maxHeartbeats 2200000 in
/-- The invariant-probability case of the published coefficientwise
extension on reduced crossed products. Unitality of the probability
integral gives the identity on the canonical group-algebra copy. -/
theorem brownOzawa2008_exercise_4_1_4_invariantProbabilityExpectation
    [PartialOrder B] [StarOrderedRing B] [PartialOrder G] [StarOrderedRing G]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hInv : ∀ t : Γ, MeasurePreserving (fun x : X => t • x) μ μ) :
    ∃ r : B →CP G,
      (∀ b, ‖r b‖ ≤ ‖b‖) ∧
      (∀ a, r (reducedRegularGroupInclusion Γ X a) = a) ∧
      ∀ (f : C(X, ℂ)) (g : Γ),
        (r (reducedPointCrossedCoefficient Γ X f * reducedPointCrossedGenerator Γ X g)).val =
          (∫ x, f x ∂μ) • reducedRegularGroupOperator Γ g :=
  ⟨reducedPointHaarRetractionCP Γ X μ hInv, norm_reducedPointHaarRetraction_le Γ X μ hInv,
    reducedPointHaarRetraction_inclusion Γ X μ hInv, reducedPointHaarAverage_monomial Γ X μ hInv⟩

end Papers.DixmierSpectra260926319v2.Certificate
