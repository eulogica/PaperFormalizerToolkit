module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSNonunitalClasswise

/-!
# Real codes for the GNS representative maps and relations

The graphs of both representative lifts and both presenting relations
have well-founded real codes with respect to fixed numbered generators
on the relevant products. These are external Lean existence statements.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed
open MeasurableSpace

namespace BorelRealCode

/-- Existence of a real code relative to the fixed generating sequence
of a countably generated space. -/
def HasRealCode {X : Type*} [MeasurableSpace X] [CountablyGenerated X] (S : Set X) : Prop :=
  ∃ r : ℕ → ℕ, Represents (natGeneratingSequence X) r S

/-- Relative to this sequence, a set has a real code exactly when measurable. -/
theorem hasRealCode_iff_measurableSet {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {S : Set X} : HasRealCode S ↔ MeasurableSet S := by
  constructor
  · rintro ⟨_, h⟩
    exact h.measurableSet measurableSet_natGeneratingSequence
  · intro h
    exact exists_realCode_of_measurableSet _ (generateFrom_natGeneratingSequence X) h

/-- The graph of a measurable map of standard Borel spaces has a real code. -/
theorem hasRealCode_graph {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] {f : X → Y} (hf : Measurable f) :
    HasRealCode {p : X × Y | p.2 = f p.1} :=
  hasRealCode_iff_measurableSet.mpr (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))

end BorelRealCode

universe u

section Unital

variable {A : Type u} [CStarAlgebra A] [TopologicalSpace.SeparableSpace A]
variable [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}
local notation "Code" => GNSIrreducibleCodeSum A

/-- Both lifts and presenting relations in the unital GNS comparison
have real Borel codes. -/
theorem hasRealCodes_unitalGNS (a : ℕ → A) (ha : DenseRange a) (hUnit : a 0 = 1) :
    letI : PolishSpace Pure := polishSpace_pureStateWeakStar A
    BorelRealCode.HasRealCode {p : Pure × Code | p.2 = pureStateGNSCodeMap a ha p.1} ∧
    BorelRealCode.HasRealCode {p : Code × Pure | p.2 = gnsCodeFirstVectorPureState p.1} ∧
    BorelRealCode.HasRealCode {p : Pure × Pure | pureStateGNSEquivalent p.1 p.2} ∧
    BorelRealCode.HasRealCode {p : Code × Code | GNSCodeUnitaryEquivalent p.1 p.2} := by
  letI : PolishSpace Pure := polishSpace_pureStateWeakStar A
  exact ⟨BorelRealCode.hasRealCode_graph (measurable_pureStateGNSCodeMap a ha),
    BorelRealCode.hasRealCode_graph measurable_gnsCodeFirstVectorPureState,
    BorelRealCode.hasRealCode_iff_measurableSet.mpr (measurableSet_pureStateGNSEquivalent A),
    BorelRealCode.hasRealCode_iff_measurableSet.mpr (measurableSet_gnsCodeUnitaryEquivalent a ha hUnit)⟩

end Unital

section Nonunital

variable {A : Type u} [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A]

local notation "U" => Unitization ℂ A
local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}
local notation "Codes" => unitizationNonzeroRestrictionCodes A

variable [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]
variable [MeasurableSpace (WeakDual ℂ (Unitization ℂ A))]
  [BorelSpace (WeakDual ℂ (Unitization ℂ A))]

/-- Both lifts and presenting relations in the nonunital GNS comparison
have real Borel codes on the original pure states and restricted codes. -/
theorem hasRealCodes_nonunitalGNS (a : ℕ → U) (ha : DenseRange a) (hUnit : a 0 = 1) :
    letI : PolishSpace Pure := polishSpace_pureStateWeakStar A
    letI : StandardBorelSpace Codes := standardBorelSpace_nonunitalGNSCodes (A := A)
    BorelRealCode.HasRealCode {p : Pure × Codes | p.2 = nonunitalPureStateGNSCode a ha hUnit p.1} ∧
    BorelRealCode.HasRealCode {p : Codes × Pure | p.2 = nonunitalCodeFirstVectorPureState p.1} ∧
    BorelRealCode.HasRealCode {p : Pure × Pure | pureStateGNSEquivalent p.1 p.2} ∧
    BorelRealCode.HasRealCode {p : Codes × Codes | (nonunitalGNSCodeSetoid A).r p.1 p.2} := by
  letI : PolishSpace Pure := polishSpace_pureStateWeakStar A
  letI : StandardBorelSpace Codes := standardBorelSpace_nonunitalGNSCodes (A := A)
  exact ⟨BorelRealCode.hasRealCode_graph (measurable_nonunitalPureStateGNSCode a ha hUnit),
    BorelRealCode.hasRealCode_graph measurable_nonunitalCodeFirstVectorPureState,
    BorelRealCode.hasRealCode_iff_measurableSet.mpr (measurableSet_pureStateGNSEquivalent A),
    BorelRealCode.hasRealCode_iff_measurableSet.mpr
      (nonunitalGNSCodeBorelPresentation a ha hUnit).relation_measurable⟩

end Nonunital

end Papers.DixmierSpectra260926319v2.Certificate
