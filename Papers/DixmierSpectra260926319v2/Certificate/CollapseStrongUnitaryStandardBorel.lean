module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Toolkit.Foundations.Operator.IsometryGroupPolish

/-!
# The standard Borel structure of the strong unitary group

Lemma 2.6 uses Polishness of the strong unitary group on each dimension
stratum. The finite and infinite dimensional cases are Examples 4 and 6
of Kechris §9.B. The toolkit proves the result for the isometry group of
every separable Banach space.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace
open CollapseS2StrongTopology

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

noncomputable local instance strongUnitaryTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance

/-- The strong topology used by the paper's evaluations is Polish on
each possible carrier. -/
theorem strongUnitary_polishSpace : PolishSpace (H ≃ₗᵢ[ℂ] H) := by
  refine Toolkit.Foundations.Operator.polishSpace_linearIsometryEquiv _ (le_antisymm ?_ ?_)
  · exact (continuous_pi strongUnitary_eval_continuous).le_induced
  · let _ : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
      TopologicalSpace.induced (fun (U : H ≃ₗᵢ[ℂ] H) (x : H) ↦ U x) inferInstance
    exact Continuous.le_induced (f := fun U : H ≃ₗᵢ[ℂ] H ↦ strongUnitaryToPointwise U)
      (PointwiseConvergenceCLM.continuous_of_continuous_eval fun x ↦
        (continuous_apply x).comp continuous_induced_dom)

/-- Kechris, *Classical Descriptive Set Theory* (1995), §9.B, Example 4,
p. 59. The finite-dimensional unitary group is Polish, written on a
finite-dimensional Hilbert space in its strong topology. -/
theorem kechris1995_example_9B_4_strongUnitaryPolish
    [FiniteDimensional ℂ H] : PolishSpace (H ≃ₗᵢ[ℂ] H) :=
  strongUnitary_polishSpace

/-- Kechris, *Classical Descriptive Set Theory* (1995), §9.B, Example 6,
p. 59. The strong unitary group of a separable infinite-dimensional
complex Hilbert space is Polish. -/
theorem kechris1995_example_9B_6_strongUnitaryPolish
    (_hInfinite : ¬ FiniteDimensional ℂ H) : PolishSpace (H ≃ₗᵢ[ℂ] H) :=
  strongUnitary_polishSpace

/-- The ambient unitary space for the normalized intertwiner graph. -/
theorem strongUnitary_standardBorelSpace :
    @StandardBorelSpace (H ≃ₗᵢ[ℂ] H) (borel (H ≃ₗᵢ[ℂ] H)) := by
  letI : MeasurableSpace (H ≃ₗᵢ[ℂ] H) := borel _
  letI : BorelSpace (H ≃ₗᵢ[ℂ] H) := ⟨rfl⟩
  letI : PolishSpace (H ≃ₗᵢ[ℂ] H) := strongUnitary_polishSpace
  infer_instance

end Papers.DixmierSpectra260926319v2.Certificate
