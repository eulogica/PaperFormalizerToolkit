module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCodeEquivalence
public import Papers.DixmierSpectra260926319v2.Certificate.PureStateOrbitPublishedResults
public import Papers.DixmierSpectra260926319v2.Certificate.PureStateWeakStarPolish
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# GNS comparison on the quotient measurable spaces

Both maps descend to the quotient sigma-algebras and are inverse there.
Farah's closed cover makes the pure-state relation Borel. Pulling this
relation back along the first-vector map gives the Borel relation on
the fixed-model representation codes.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

section PureStates

variable (A : Type u) [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
variable [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}

/-- Farah's closed cover of GNS equivalence is Borel in the weak-star product. -/
theorem measurableSet_pureStateGNSEquivalent :
    MeasurableSet {p : Pure × Pure | pureStateGNSEquivalent p.1 p.2} := by
  letI : PolishSpace Pure := polishSpace_pureStateWeakStar A
  obtain ⟨C, hClosed, hCover⟩ :=
    farah_proposition_7_pure_state_equivalence_closed_cover (B := A)
  rw [hCover]
  exact MeasurableSet.iUnion fun n => (hClosed n).measurableSet

end PureStates

section Unital

variable {A : Type u} [CStarAlgebra A]
variable [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}
local notation "Code" => GNSIrreducibleCodeSum A

/-- The unitary equivalence graph is Borel for the disjoint-sum code space. -/
theorem measurableSet_gnsCodeUnitaryEquivalent
    (a : ℕ → A) (ha : DenseRange a) (hUnit : a 0 = 1) :
    MeasurableSet {p : Code × Code | GNSCodeUnitaryEquivalent p.1 p.2} := by
  letI : TopologicalSpace.SeparableSpace A :=
    TopologicalSpace.SeparableSpace.of_denseRange a ha
  let v : Code → Pure := gnsCodeFirstVectorPureState
  have hv : Measurable v := measurable_gnsCodeFirstVectorPureState
  have hMeas : Measurable (fun p : Code × Code => (v p.1, v p.2)) :=
    (hv.comp measurable_fst).prodMk (hv.comp measurable_snd)
  have hPreimage : {p : Code × Code | GNSCodeUnitaryEquivalent p.1 p.2} =
      (fun p : Code × Code => (v p.1, v p.2)) ⁻¹'
        {q : Pure × Pure | pureStateGNSEquivalent q.1 q.2} := by
    ext p
    exact gnsCodeUnitaryEquivalent_iff_firstVector a ha hUnit p.1 p.2
  rw [hPreimage]
  exact hMeas (measurableSet_pureStateGNSEquivalent A)

/-- The quotient map induced by the forward GNS code map. -/
noncomputable def pureStateGNSQuotientToCodes (a : ℕ → A) (ha : DenseRange a) :
    Quotient (pureStateGNSSetoid A) → Quotient (gnsCodeUnitarySetoid A) :=
  Quotient.map (pureStateGNSCodeMap a ha) fun f g h =>
    (pureStateGNSEquivalent_iff_codeUnitaryEquivalent a ha f g).mp h

/-- The quotient map induced by the first-vector pure state. -/
noncomputable def gnsCodeQuotientToPureStates (a : ℕ → A) (ha : DenseRange a)
    (hUnit : a 0 = 1) :
    Quotient (gnsCodeUnitarySetoid A) → Quotient (pureStateGNSSetoid A) :=
  Quotient.map gnsCodeFirstVectorPureState fun π ρ h =>
    (gnsCodeUnitaryEquivalent_iff_firstVector a ha hUnit π ρ).mp h

/-- The quotient weak-star sigma-algebra agrees with the quotient code
sigma-algebra under the canonical GNS correspondence. -/
noncomputable def pureStateGNSQuotientMeasurableEquiv (a : ℕ → A) (ha : DenseRange a)
    (hUnit : a 0 = 1) : Quotient (pureStateGNSSetoid A) ≃ᵐ Quotient (gnsCodeUnitarySetoid A) where
  toFun := pureStateGNSQuotientToCodes a ha
  invFun := gnsCodeQuotientToPureStates a ha hUnit
  left_inv := by
    intro q
    refine Quotient.inductionOn q (fun f => ?_)
    change Quotient.mk (pureStateGNSSetoid A)
      (gnsCodeFirstVectorPureState (pureStateGNSCodeMap a ha f)) =
        Quotient.mk (pureStateGNSSetoid A) f
    exact congrArg (Quotient.mk (pureStateGNSSetoid A))
      (gnsCodeFirstVectorPureState_leftInverse a ha hUnit f)
  right_inv := by
    intro q
    refine Quotient.inductionOn q (fun π => ?_)
    change Quotient.mk (gnsCodeUnitarySetoid A)
      (pureStateGNSCodeMap a ha (gnsCodeFirstVectorPureState π)) =
        Quotient.mk (gnsCodeUnitarySetoid A) π
    exact Quotient.sound (pureStateGNSCodeMap_rightInverse_mod_unitary a ha hUnit π)
  measurable_toFun := by
    apply measurable_from_quotient.mpr
    exact measurable_quotient_mk''.comp (measurable_pureStateGNSCodeMap a ha)
  measurable_invFun := by
    apply measurable_from_quotient.mpr
    exact measurable_quotient_mk''.comp measurable_gnsCodeFirstVectorPureState

end Unital

end Papers.DixmierSpectra260926319v2.Certificate
