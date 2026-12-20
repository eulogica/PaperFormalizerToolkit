module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSNonzeroRestriction

/-!
# The nonunital GNS lifts

Extend a pure state to the unitization and take its fixed-space code.
For the inverse, take the first-vector state and restrict it along the
nonaugmentation homeomorphism. Both lifts preserve the presenting
relations, and their compositions induce identity maps on classes.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]

local notation "U" => Unitization ℂ A
local notation "PureA" => {f : WeakDual ℂ A // IsPureState f}
local notation "PureU" => {f : WeakDual ℂ U // IsPureState f}
local notation "NonAug" => unitizationNonAugmentationSubMulAction (A := A)
local notation "Codes" => unitizationNonzeroRestrictionCodes A

/-- The unitary equivalence setoid on codes whose restriction is nonzero. -/
noncomputable def nonunitalGNSCodeSetoid (A : Type u) [NonUnitalCStarAlgebra A] :
    Setoid (unitizationNonzeroRestrictionCodes A) :=
  Setoid.comap Subtype.val (gnsCodeUnitarySetoid (Unitization ℂ A))

/-- The GNS code of the canonical extension of a pure state to the unitization. -/
noncomputable def nonunitalPureStateGNSCode (a : ℕ → U) (ha : DenseRange a)
    (hUnit : a 0 = 1) (f : PureA) : Codes := by
  refine ⟨pureStateGNSCodeMap a ha (unitizationPureStateLift f).val, ?_⟩
  apply (mem_unitizationNonzeroRestrictionCodes_iff _).mpr
  rw [gnsCodeFirstVectorPureState_leftInverse a ha hUnit]
  exact (unitizationPureStateLift f).property

/-- The first-vector state of a nonzero-restriction code lies in the
nonaugmentation part of the weak-star carrier. -/
noncomputable def nonunitalCodeFirstVectorLift (π : Codes) : NonAug :=
  ⟨gnsCodeFirstVectorPureState π.val, (mem_unitizationNonzeroRestrictionCodes_iff π.val).mp π.property⟩

/-- Restrict the first-vector state to the original algebra. -/
noncomputable def nonunitalCodeFirstVectorPureState (π : Codes) : PureA :=
  unitizationNonAugmentationPureStateHomeomorph (nonunitalCodeFirstVectorLift π)

@[simp]
theorem unitizationPureStateLift_nonunitalCodeFirstVectorPureState (π : Codes) :
    unitizationPureStateLift (nonunitalCodeFirstVectorPureState π) =
      nonunitalCodeFirstVectorLift π :=
  unitizationNonAugmentationPureStateHomeomorph.symm_apply_apply _

/-- The forward lift preserves and reflects the original pure-state relation. -/
theorem pureStateGNSEquivalent_iff_nonunitalCode (a : ℕ → U) (ha : DenseRange a)
    (hUnit : a 0 = 1) (f g : PureA) :
    pureStateGNSEquivalent f g ↔
      (nonunitalGNSCodeSetoid A).r
        (nonunitalPureStateGNSCode a ha hUnit f) (nonunitalPureStateGNSCode a ha hUnit g) :=
  (pureStateGNSEquivalent_unitization_iff f g).symm.trans
    (pureStateGNSEquivalent_iff_codeUnitaryEquivalent a ha
      (unitizationPureStateLift f).val (unitizationPureStateLift g).val)

/-- The reverse lift preserves and reflects unitary equivalence on the restricted codes. -/
theorem nonunitalCodeEquivalent_iff_firstVector (a : ℕ → U) (ha : DenseRange a)
    (hUnit : a 0 = 1) (π ρ : Codes) :
    (nonunitalGNSCodeSetoid A).r π ρ ↔
      pureStateGNSEquivalent (nonunitalCodeFirstVectorPureState π)
        (nonunitalCodeFirstVectorPureState ρ) := by
  rw [← pureStateGNSEquivalent_unitization_iff,
    unitizationPureStateLift_nonunitalCodeFirstVectorPureState,
    unitizationPureStateLift_nonunitalCodeFirstVectorPureState]
  exact gnsCodeUnitaryEquivalent_iff_firstVector a ha hUnit π.val ρ.val

/-- Restriction of the first-vector state recovers the original state. -/
theorem nonunitalGNS_firstVector_leftInverse (a : ℕ → U) (ha : DenseRange a)
    (hUnit : a 0 = 1) :
    Function.LeftInverse nonunitalCodeFirstVectorPureState (nonunitalPureStateGNSCode a ha hUnit) := by
  intro f
  have h : nonunitalCodeFirstVectorLift (nonunitalPureStateGNSCode a ha hUnit f) =
      unitizationPureStateLift f :=
    Subtype.ext (gnsCodeFirstVectorPureState_leftInverse a ha hUnit (unitizationPureStateLift f).val)
  change unitizationNonAugmentationPureStateHomeomorph
    (nonunitalCodeFirstVectorLift (nonunitalPureStateGNSCode a ha hUnit f)) = f
  rw [h]
  exact unitizationNonAugmentationPureStateHomeomorph.apply_symm_apply f

/-- Coding the restricted first-vector state returns a unitarily equivalent code. -/
theorem nonunitalGNS_firstVector_rightInverse_mod_unitary (a : ℕ → U) (ha : DenseRange a)
    (hUnit : a 0 = 1) (π : Codes) :
    (nonunitalGNSCodeSetoid A).r
      (nonunitalPureStateGNSCode a ha hUnit (nonunitalCodeFirstVectorPureState π)) π := by
  change GNSCodeUnitaryEquivalent (pureStateGNSCodeMap a ha
    (unitizationPureStateLift (nonunitalCodeFirstVectorPureState π)).val) π.val
  rw [unitizationPureStateLift_nonunitalCodeFirstVectorPureState]
  exact pureStateGNSCodeMap_rightInverse_mod_unitary a ha hUnit π.val

section Measurability

variable [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]
variable [MeasurableSpace (WeakDual ℂ (Unitization ℂ A))]
variable [BorelSpace (WeakDual ℂ (Unitization ℂ A))]

/-- The extended GNS coding is Borel into the actual restricted code subtype. -/
theorem measurable_nonunitalPureStateGNSCode (a : ℕ → U) (ha : DenseRange a)
    (hUnit : a 0 = 1) : Measurable (nonunitalPureStateGNSCode a ha hUnit) :=
  ((measurable_pureStateGNSCodeMap a ha).comp
    (measurable_subtype_coe.comp continuous_unitizationPureStateLift.measurable)).subtype_mk
      (h := fun f => (nonunitalPureStateGNSCode a ha hUnit f).property)

/-- The first-vector map followed by restriction is Borel. -/
theorem measurable_nonunitalCodeFirstVectorPureState :
    Measurable (nonunitalCodeFirstVectorPureState (A := A)) :=
  unitizationNonAugmentationPureStateHomeomorph.continuous.measurable.comp
    ((measurable_gnsCodeFirstVectorPureState.comp measurable_subtype_coe).subtype_mk
      (h := fun π => (nonunitalCodeFirstVectorLift π).property))

end Measurability

end Papers.DixmierSpectra260926319v2.Certificate
