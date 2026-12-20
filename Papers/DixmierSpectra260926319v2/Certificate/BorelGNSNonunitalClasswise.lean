module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSNonunitalLifts

/-!
# Classwise Borel GNS comparison for a nonunital algebra

The representation side is the invariant Borel restriction of the
unitization code space to representations acting nontrivially on the
original ideal. The classwise isomorphism uses extension and restriction
of the actual pure states.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A]

local notation "U" => Unitization ℂ A
local notation "PureA" => {f : WeakDual ℂ A // IsPureState f}
local notation "Codes" => unitizationNonzeroRestrictionCodes A

variable [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]
variable [MeasurableSpace (WeakDual ℂ (Unitization ℂ A))]
  [BorelSpace (WeakDual ℂ (Unitization ℂ A))]

/-- The nonzero-restriction code carrier is a standard Borel subspace of
the unitization's code space. -/
theorem standardBorelSpace_nonunitalGNSCodes : StandardBorelSpace Codes := by
  letI : PolishSpace U := polishSpace_complexUnitization
  exact (measurableSet_unitizationNonzeroRestrictionCodes (A := A)).standardBorel

/-- The presenting relation on these codes is the Borel restriction of
unitary equivalence on the ambient sum. -/
noncomputable def nonunitalGNSCodeBorelPresentation (a : ℕ → U) (ha : DenseRange a)
    (hUnit : a 0 = 1) :
    letI : StandardBorelSpace Codes := standardBorelSpace_nonunitalGNSCodes (A := A)
    BorelQuotientPresentation Codes := by
  letI : StandardBorelSpace Codes := standardBorelSpace_nonunitalGNSCodes (A := A)
  refine ⟨nonunitalGNSCodeSetoid A, ?_⟩
  let v : Codes → GNSIrreducibleCodeSum U := Subtype.val
  have hPair : Measurable (fun p : Codes × Codes => (v p.1, v p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd)
  exact hPair (measurableSet_gnsCodeUnitaryEquivalent a ha hUnit)

/-- Both GNS lifts descend to inverse measurable maps on the two quotient
sigma-algebras. -/
noncomputable def nonunitalGNSQuotientMeasurableEquiv (a : ℕ → U) (ha : DenseRange a)
    (hUnit : a 0 = 1) :
    Quotient (pureStateGNSSetoid A) ≃ᵐ Quotient (nonunitalGNSCodeSetoid A) where
  toFun := Quotient.map (nonunitalPureStateGNSCode a ha hUnit) fun f g h =>
    (pureStateGNSEquivalent_iff_nonunitalCode a ha hUnit f g).mp h
  invFun := Quotient.map nonunitalCodeFirstVectorPureState fun π ρ h =>
    (nonunitalCodeEquivalent_iff_firstVector a ha hUnit π ρ).mp h
  left_inv := by
    intro q
    refine Quotient.inductionOn q (fun f => ?_)
    change Quotient.mk (pureStateGNSSetoid A)
      (nonunitalCodeFirstVectorPureState (nonunitalPureStateGNSCode a ha hUnit f)) =
        Quotient.mk (pureStateGNSSetoid A) f
    exact congrArg (Quotient.mk (pureStateGNSSetoid A))
      (nonunitalGNS_firstVector_leftInverse a ha hUnit f)
  right_inv := by
    intro q
    refine Quotient.inductionOn q (fun π => ?_)
    change Quotient.mk (nonunitalGNSCodeSetoid A)
      (nonunitalPureStateGNSCode a ha hUnit (nonunitalCodeFirstVectorPureState π)) =
        Quotient.mk (nonunitalGNSCodeSetoid A) π
    exact Quotient.sound (nonunitalGNS_firstVector_rightInverse_mod_unitary a ha hUnit π)
  measurable_toFun := by
    apply measurable_from_quotient.mpr
    exact measurable_quotient_mk''.comp (measurable_nonunitalPureStateGNSCode a ha hUnit)
  measurable_invFun := by
    apply measurable_from_quotient.mpr
    exact measurable_quotient_mk''.comp measurable_nonunitalCodeFirstVectorPureState

/-- The nonunital classwise Borel GNS comparison, with both actual Borel lifts. -/
noncomputable def nonunitalGNSClasswiseBorelEquivalence (a : ℕ → U) (ha : DenseRange a)
    (hUnit : a 0 = 1) :
    letI : PolishSpace PureA := polishSpace_pureStateWeakStar A
    letI : StandardBorelSpace Codes := standardBorelSpace_nonunitalGNSCodes (A := A)
    MeasurableCantorBernstein.ClasswiseBorelEquivalence (pureStateGNSBorelPresentation A)
      (nonunitalGNSCodeBorelPresentation a ha hUnit) := by
  letI : PolishSpace PureA := polishSpace_pureStateWeakStar A
  letI : StandardBorelSpace Codes := standardBorelSpace_nonunitalGNSCodes (A := A)
  exact
    { quotientEquiv := nonunitalGNSQuotientMeasurableEquiv a ha hUnit
      forwardLift := nonunitalPureStateGNSCode a ha hUnit
      measurable_forwardLift := measurable_nonunitalPureStateGNSCode a ha hUnit
      forward_commutes := fun _ => rfl
      inverseLift := nonunitalCodeFirstVectorPureState
      measurable_inverseLift := measurable_nonunitalCodeFirstVectorPureState
      inverse_commutes := fun _ => rfl }

end Papers.DixmierSpectra260926319v2.Certificate
