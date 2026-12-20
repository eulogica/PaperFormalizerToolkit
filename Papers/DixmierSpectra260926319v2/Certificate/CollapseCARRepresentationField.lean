module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseCARCompletion
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseVariableDimension

/-!
# Essential equivalence for CAR representation fields

The concrete CAR matrix system supplies the measurable trace-class
averages in the variable-dimension collapse theorem. Its stages are
nested and their unitaries form a norm-dense union.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace
open Toolkit.Foundations.Operator.Schatten
open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2IrreducibleRepresentationGDelta

universe v w t

private theorem fixedCarrier_irreducible_of_unital
    {D H : Type} [CStarAlgebra D] [SeparableSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] [Nontrivial H]
    (π : RepOn D H) (hπ : IsIrreducibleRep π) :
    (fixedCollapseRepresentation π.toNonUnitalStarAlgHom).IsIrreducible := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · change π 1 ≠ 0
    exact (map_one π).trans_ne one_ne_zero
  · intro K hK
    have hInvariant (a : D) (x : H) (hx : x ∈ K.toSubmodule) : π a x ∈ K.toSubmodule :=
      hK a x hx
    have hClosed : IsClosed (K.toSubmodule : Set H) := K.isClosed
    rcases hπ K.toSubmodule hClosed hInvariant with hBot | hTop
    · left
      exact ClosedSubmodule.toSubmodule_injective (by simpa only [ClosedSubmodule.toSubmodule_bot] using hBot)
    · right
      exact ClosedSubmodule.toSubmodule_injective (by simpa only [ClosedSubmodule.toSubmodule_top] using hTop)

variable {Γ : Type v} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [StandardBorelSpace Γ]
variable {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul Γ X μ]
variable {ι : Type t} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Encodable ι] [Nonempty ι]
variable {H : ι → Type} [∀ d, NormedAddCommGroup (H d)]
  [∀ d, InnerProductSpace ℂ (H d)] [∀ d, CompleteSpace (H d)]
  [∀ d, SecondCountableTopology (H d)] [∀ d, Nontrivial (H d)]

/-- A Borel orbit homomorphism to irreducible representations of CAR has a
conull equivalence class under an ergodic, measure-preserving property-(T) action. -/
theorem ae_equivalent_of_car_representation_field
    (dimension : X → ι) (hDimension : Measurable dimension)
    (hInvariant : ∀ (g : Γ) (x : X), dimension (g • x) = dimension x)
    (π : ∀ d, collapseDimensionSubMulAction dimension hInvariant d → RepOn CARAlgebra (H d))
    (hIrred : ∀ d x, IsIrreducibleRep (π d x))
    (hBorel : ∀ d a v, @Measurable (collapseDimensionSubMulAction dimension hInvariant d) (H d)
      inferInstance (borel (H d)) (fun x => π d x a v))
    (hT : DiscretePropertyT.{v, w} Γ)
    (hAction : Measurable (fun z : Γ × X => z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ)
    (hOrbit : ∀ d (g : Γ) (x : collapseDimensionSubMulAction dimension hInvariant d),
      ∃ U : H d ≃ₗᵢ[ℂ] H d, ∀ a v, U (π d x a v) = π d (g • x) a (U v))
    (e : ∀ d, H d) (he : ∀ d, ‖e d‖ = 1) :
    ∃ d, ∃ x₀ : collapseDimensionSubMulAction dimension hInvariant d,
      ∀ᵐ x ∂μ, ∃ hx : dimension x = d, ∃ W : H d ≃ₗᵢ[ℂ] H d,
        ∀ (a : CARAlgebra) (v : H d), W (π d ⟨x, hx⟩ a v) = π d x₀ a (W v) := by
  let avg (d : ι) (n : ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) :=
    representedMatrixAverage ((π d x).comp (carInclusion n))
  have hSize (n : ℕ) : 2 ^ n ≠ (0 : ℕ) := pow_ne_zero n (by decide)
  refine ae_equivalent_of_natural_averaging (H := H) dimension hDimension hInvariant
    (fun d x => (π d x).toNonUnitalStarAlgHom)
    (fun d x => fixedCarrier_irreducible_of_unital (π d x) (hIrred d x))
    hBorel hT hAction hPreserving hOrbit e he avg ?_ ?_ ?_ ?_ ?_
  · intro d n
    exact measurable_traceFiniteMatrixAverage_rankOne (2 ^ n)
      (fun x => representedMatrixUnit ((π d x).comp (carInclusion n))) (he d)
      (fun p => hBorel d (carInclusion n (Matrix.single p.1 p.2 1)) (e d))
  · intro d n x
    exact traceFiniteMatrixAverage_rankOne_nonneg (2 ^ n)
      (representedMatrixUnit ((π d x).comp (carInclusion n))) (he d)
  · intro d n x
    exact representedMatrixAverage_rankOne_trace (hSize n) ((π d x).comp (carInclusion n)) (he d)
  · intro d g n x U hU
    exact representedMatrixAverage_natural ((π d x).comp (carInclusion n))
      ((π d (g • x)).comp (carInclusion n)) (collapseRankOneDensity (e d)) U
      (fun b => hU (carInclusion n b))
  · intro d x v w hv hw
    exact tendsto_matrixStage_average_rankOne_diff (fun n => 2 ^ n) hSize carInclusion
      monotone_carStageUnitaries dense_iUnion_carStageUnitaries (π d x) (hIrred d x) hv hw

end Papers.DixmierSpectra260926319v2.Certificate
