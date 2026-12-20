module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSQuotient
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCodeStandardBorel
public import Papers.DixmierSpectra260926319v2.PaperCantorBernsteinLifts

/-!
# Classwise Borel GNS comparison

The pure-state and fixed-model code presentations have Borel relations.
The quotient equivalence is equipped with the actual Borel lifts in
both directions, as required for a classwise Borel isomorphism.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

section PureStates

variable (A : Type u) [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
variable [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}

/-- The weak-star pure-state space with its Borel GNS relation. -/
def pureStateGNSBorelPresentation :
    letI : PolishSpace Pure := polishSpace_pureStateWeakStar A
    BorelQuotientPresentation Pure := by
  letI : PolishSpace Pure := polishSpace_pureStateWeakStar A
  exact ⟨pureStateGNSSetoid A, measurableSet_pureStateGNSEquivalent A⟩

end PureStates

section Unital

variable {A : Type u} [CStarAlgebra A] [TopologicalSpace.SeparableSpace A]
variable [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}
local notation "Code" => GNSIrreducibleCodeSum A

/-- The countable sum of fixed-model representation codes with its
unitary equivalence relation. -/
def gnsCodeUnitaryBorelPresentation (a : ℕ → A) (ha : DenseRange a) (hUnit : a 0 = 1) :
    BorelQuotientPresentation Code :=
  ⟨gnsCodeUnitarySetoid A, measurableSet_gnsCodeUnitaryEquivalent a ha hUnit⟩

/-- The classwise Borel GNS isomorphism, with the forward GNS code
and the inverse first-vector pure state as measurable lifts. -/
noncomputable def pureStateGNSClasswiseBorelEquivalence (a : ℕ → A)
    (ha : DenseRange a) (hUnit : a 0 = 1) :
    letI : PolishSpace Pure := polishSpace_pureStateWeakStar A
    MeasurableCantorBernstein.ClasswiseBorelEquivalence (pureStateGNSBorelPresentation A)
      (gnsCodeUnitaryBorelPresentation a ha hUnit) := by
  letI : PolishSpace Pure := polishSpace_pureStateWeakStar A
  exact
    { quotientEquiv := pureStateGNSQuotientMeasurableEquiv a ha hUnit
      forwardLift := pureStateGNSCodeMap a ha
      measurable_forwardLift := measurable_pureStateGNSCodeMap a ha
      forward_commutes := fun _ => rfl
      inverseLift := gnsCodeFirstVectorPureState
      measurable_inverseLift := measurable_gnsCodeFirstVectorPureState
      inverse_commutes := fun _ => rfl }

end Unital

end Papers.DixmierSpectra260926319v2.Certificate
