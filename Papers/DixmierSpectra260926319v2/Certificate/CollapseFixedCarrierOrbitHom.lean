module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseBorelIntertwinerEndpoint
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseFixedCarrierIntertwinerSelector

/-!
# Collapse for Borel orbit homomorphisms on a fixed carrier

Restrict the Borel selector to the equivalent pairs indexed by a group
element and a point. Its intertwining relation supplies the compatible
unitaries called for by the natural-averaging argument.
-/

@[expose] public section

universe u v w

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory TopologicalSpace
open scoped Topology
open Toolkit.Foundations.Operator.Schatten
open CollapseS2StrongTopology

variable {D H : Type u} [NonUnitalCStarAlgebra D] [SeparableSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H]
variable {Γ : Type v} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [StandardBorelSpace Γ]
variable {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul Γ X μ]

local instance orbitHomHilbertBorel : MeasurableSpace H := borel _
local instance orbitHomHilbertBorelSpace : BorelSpace H := ⟨rfl⟩
noncomputable local instance orbitHomUnitaryTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance
noncomputable local instance orbitHomUnitaryBorel : MeasurableSpace (H ≃ₗᵢ[ℂ] H) := borel _

/-- An orbit homomorphism to fixed-carrier irreducible representations
is essentially constant up to equivalence under the natural averaging
hypotheses. The Borel field of intertwiners is constructed in the proof. -/
theorem ae_equivalent_of_fixedCarrier_orbit_hom
    (π : X → D →⋆ₙₐ[ℂ] BoundedOperator H)
    (hIrred : ∀ x, (fixedCollapseRepresentation (π x)).IsIrreducible)
    (hBorel : ∀ a v, Measurable (fun x => π x a v))
    (hT : DiscretePropertyT.{v, max u w} Γ)
    (hAction : Measurable (fun z : Γ × X => z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ)
    (hOrbit : ∀ (g : Γ) (x : X), ∃ U : H ≃ₗᵢ[ℂ] H,
      ∀ a v, U (π x a v) = π (g • x) a (U v))
    (e : H) (he : ‖e‖ = 1)
    (avg : ℕ → X → (Schatten1 H →L[ℂ] Schatten1 H))
    (hAvgBorel : ∀ n, @Measurable X (Schatten1 H) ‹MeasurableSpace X› (borel (Schatten1 H))
      (fun x => avg n x (collapseRankOneDensity e)))
    (hPositive : ∀ n x, 0 ≤ (traceData H).toOperator (avg n x (collapseRankOneDensity e)))
    (hTrace : ∀ n x, (traceData H).trace (avg n x (collapseRankOneDensity e)) =
      (traceData H).trace (collapseRankOneDensity e))
    (hNatural : ∀ (g : Γ) n (x : X) (U : H ≃ₗᵢ[ℂ] H),
      (∀ a, π (g • x) a = U.conjStarAlgEquiv (π x a)) →
      avg n (g • x) (collapseConjugateDensity (collapseRankOneDensity e) U) =
        collapseConjugateDensity (avg n x (collapseRankOneDensity e)) U)
    (hMix : ∀ x v w, ‖v‖ = 1 → ‖w‖ = 1 →
      Tendsto (fun n => ‖avg n x (collapseRankOneDensity v - collapseRankOneDensity w)‖)
        atTop (𝓝 0)) :
    ∃ x₀, ∀ᵐ x ∂μ, ∃ W : H ≃ₗᵢ[ℂ] H,
      ∀ (a : D) (v : H), W (π x a v) = π x₀ a (W v) := by
  let π₀ (z : Γ × X) := π z.2
  let π₁ (z : Γ × X) := π (z.1 • z.2)
  have he₀ : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  obtain ⟨_, U, hU, hSpec⟩ := exists_fixedCarrierBorelIntertwinerSelector π₀ π₁
    (fun z => hIrred z.2) (fun z => hIrred (z.1 • z.2))
    (fun a v => (hBorel a v).comp measurable_snd)
    (fun a v => (hBorel a v).comp hAction) e he₀
  have hPair (z : Γ × X) : z ∈ fixedCarrierEquivalentPairs π₀ π₁ := hOrbit z.1 z.2
  let pair (z : Γ × X) : fixedCarrierEquivalentPairs π₀ π₁ := ⟨z, hPair z⟩
  let W (z : Γ × X) := U (pair z)
  have hW : Measurable W := hU.comp (measurable_id.subtype_mk (h := hPair))
  have hIntertwine (g : Γ) (x : X) (a : D) :
      π (g • x) a = (W (g, x)).conjStarAlgEquiv (π x a) := by
    ext y
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    have h := hSpec (pair (g, x)) a ((W (g, x)).symm y)
    change W (g, x) (π x a ((W (g, x)).symm y)) =
      π (g • x) a (W (g, x) ((W (g, x)).symm y)) at h
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm
  exact ae_equivalent_of_fixedCarrier_natural_averaging π hIrred hBorel hT hPreserving
    W hW hIntertwine e he avg hAvgBorel hPositive hTrace
    (fun g n x => hNatural g n x (W (g, x)) (hIntertwine g x)) hMix

end Papers.DixmierSpectra260926319v2.Certificate
