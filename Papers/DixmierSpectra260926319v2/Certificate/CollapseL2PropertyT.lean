module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2LinearAction
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedPropertyT
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The invariant vector in the collapse proof

For the fixed L² representation, pointwise convergence of the defects of
unit vectors is uniform on each finite test set. The cited Property (T)
result supplies a nonzero invariant vector.
-/

@[expose] public section

universe u v w

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory
open scoped ENNReal MeasureTheory Topology
open Toolkit.Foundations.Operator.Schatten
open CollapseS2L2CocyclePointwise CollapseS2L2LinearAction

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]
variable {Γ : Type v} [Group Γ]
variable {X : Type w} [MeasurableSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- The unitary action on L² from the Borel projective cocycle. -/
noncomputable def inducedSchatten2L2Representation
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) :
    Γ →* (Lp (Schatten2 H) 2 μ ≃ₗᵢ[ℂ] Lp (Schatten2 H) 2 μ) where
  toFun := inducedSchatten2L2Unitary c
  map_one' := inducedSchatten2L2Unitary_one c
  map_mul' g h := (inducedSchatten2L2Unitary_mul c g h).symm

theorem exists_L2_invariant_of_almost_invariant
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ)
    (hT : DiscretePropertyT.{v, max u w} Γ)
    (F : ℕ → Lp (Schatten2 H) 2 μ) (hUnit : ∀ n, ‖F n‖ = 1)
    (hLimit : ∀ g, Tendsto (fun n => ‖inducedSchatten2L2Unitary c g (F n) - F n‖)
      atTop (𝓝 0)) :
    ∃ f : Lp (Schatten2 H) 2 μ, f ≠ 0 ∧ ∀ g, inducedSchatten2L2Unitary c g f = f := by
  let π := inducedSchatten2L2Representation c
  have hAlmost : AlmostInvariantUnitVectors π := by
    intro Q ε hε
    have hEventually : ∀ᶠ n in atTop, ∀ g ∈ Q, ‖π g (F n) - F n‖ < ε :=
      (eventually_all_finset Q).mpr (fun g _ => (hLimit g).eventually_lt_const hε)
    obtain ⟨n, hn⟩ := hEventually.exists
    exact ⟨F n, hUnit n, hn⟩
  exact bhv2008_proposition_1_2_1_discrete π hT hAlmost

end Papers.DixmierSpectra260926319v2.Certificate
