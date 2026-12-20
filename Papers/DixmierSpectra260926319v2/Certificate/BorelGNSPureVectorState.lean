module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSDominatedFunctional

/-!
# Pure vector states of irreducible fixed-space representations

An interior convex decomposition of a unit-vector state gives a dominated
normalized quasi-state. The domination theorem makes that endpoint equal
to the vector state. The strong density used here is the existing named
Murphy result.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed
open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2IrreducibleRepresentationGDelta
open CollapseS2IrredCountableDensityBridge

universe u v

variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The state of a unit vector in an irreducible representation is pure. -/
theorem repOnVectorState_isPure_of_irreducible [Nontrivial H]
    (π : RepOn A H) (hIrreducible : IsIrreducibleRep π) (w : H) (hw : ‖w‖ = 1) :
    IsPureState (repOnVectorState π w hw).val := by
  have hdense := (murphy_4_1_12_irreducible_iff_strongOperatorDense π).mp hIrreducible
  apply (isPureState_iff_mem_extremePoints_normalizedQuasiStateSpace).mpr
  apply mem_extremePoints_iff_left.mpr
  refine ⟨(repOnVectorState π w hw).property, ?_⟩
  intro g hg h hh hSegment
  rw [openSegment_eq_image ℝ] at hSegment
  obtain ⟨t, ht, hEq⟩ := hSegment
  apply normalizedQuasiState_eq_repOnVectorState_of_domination π hdense w hw g hg
    (1 - t) (sub_pos.mpr ht.2)
  intro a
  have hEval := congrArg (fun f : WeakDual ℂ A => (f (star a * a)).re) hEq
  change ((1 - t) • g (star a * a) + t • h (star a * a)).re =
    ((repOnVectorState π w hw).val (star a * a)).re at hEval
  have hLinear : (1 - t) * (g (star a * a)).re + t * (h (star a * a)).re =
      ((repOnVectorState π w hw).val (star a * a)).re := by
    simpa only [Complex.add_re, Complex.smul_re, smul_eq_mul] using hEval
  rw [← hLinear]
  exact le_add_of_nonneg_right (mul_nonneg ht.1.le (hh.1.1 a).1)

/-- The first-vector map from irreducible codes takes values in the actual pure-state subtype. -/
noncomputable def gnsCodeFirstVectorPureState (π : GNSIrreducibleCodeSum A) :
    {f : WeakDual ℂ A // IsPureState f} :=
  ⟨(gnsCodeFirstVectorState π).val,
    repOnVectorState_isPure_of_irreducible π.2.val π.2.property
      (gnsPositiveDimensionFirstVector π.1) (norm_gnsPositiveDimensionFirstVector π.1)⟩

/-- The first-vector map is Borel for the induced weak-star structure on pure states. -/
theorem measurable_gnsCodeFirstVectorPureState [MeasurableSpace (WeakDual ℂ A)]
    [BorelSpace (WeakDual ℂ A)] :
    Measurable (gnsCodeFirstVectorPureState (A := A)) :=
  (measurable_subtype_coe.comp measurable_gnsCodeFirstVectorState).subtype_mk
    (h := fun π => (gnsCodeFirstVectorPureState π).property)

/-- The reverse pure-state map is a left inverse to forward GNS coding. -/
theorem gnsCodeFirstVectorPureState_leftInverse (a : ℕ → A) (ha : DenseRange a)
    (hUnit : a 0 = 1) :
    Function.LeftInverse gnsCodeFirstVectorPureState (pureStateGNSCodeMap a ha) := by
  intro f
  exact Subtype.ext (gnsCodeFirstVectorState_pureStateGNSCodeMap a ha hUnit f)

end Papers.DixmierSpectra260926319v2.Certificate
