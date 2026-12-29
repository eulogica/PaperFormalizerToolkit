module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Order.Filter.Finite

/-!
# Property (T) for discrete groups

The finite Kazhdan-pair definition specializes Bekka–de la Harpe–Valette
Definition 1.1.3 to the discrete topology. The theorem below is the direction
of Proposition 1.2.1 used in the collapse proof.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

/-- Kazhdan's Property (T) for a discrete group, tested on complex Hilbert
spaces in the given universe. -/
def DiscretePropertyT.{v, u} (Γ : Type v) [Group Γ] : Prop :=
  ∃ Q : Finset Γ, ∃ ε : ℝ, 0 < ε ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (π : Γ →* (E ≃ₗᵢ[ℂ] E)),
      (∃ ξ : E, ‖ξ‖ = 1 ∧ ∀ g ∈ Q, ‖π g ξ - ξ‖ < ε) →
        ∃ ξ : E, ξ ≠ 0 ∧ ∀ g, π g ξ = ξ

/-- Weak containment of the trivial representation, in its finite-set
almost-invariance formulation for a discrete group. -/
def AlmostInvariantUnitVectors {Γ E : Type*} [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (π : Γ →* (E ≃ₗᵢ[ℂ] E)) : Prop :=
  ∀ (Q : Finset Γ) (ε : ℝ), 0 < ε →
    ∃ ξ : E, ‖ξ‖ = 1 ∧ ∀ g ∈ Q, ‖π g ξ - ξ‖ < ε

/-- Bekka, de la Harpe and Valette, *Kazhdan's Property (T)* (2008),
Proposition 1.2.1 (i) → (ii), specialized to discrete groups. The two
predicates use Definitions 1.1.1 and 1.1.3, with compact sets replaced by
finite sets. -/
theorem bhv2008_proposition_1_2_1_discrete.{v, u}
    {Γ : Type v} [Group Γ] {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (hT : DiscretePropertyT.{v, u} Γ)
    (hAlmost : AlmostInvariantUnitVectors π) :
    ∃ ξ : E, ξ ≠ 0 ∧ ∀ g, π g ξ = ξ := by
  obtain ⟨Q, ε, hε, h⟩ := hT
  exact h E π (hAlmost Q ε hε)

end Papers.DixmierSpectra260926319v2.Certificate
