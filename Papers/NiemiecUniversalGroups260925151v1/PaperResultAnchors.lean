module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.AlgebraFacts
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ExactHalves

/-! Paper-level aliases for the algebraic hypotheses and finite-order exact halves.
Each alias retains the complete type and delegates to the existing proved lemma. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u

open scoped ENNReal

-- @node: lem:hypothesis-of-criterion-for-extreme-amenability-are-satisfied
/-- [Gamma zero has no positive annihilator, while every Gamma N with N at least two
has bounded exponent and satisfies the exponent condition: every positive Prüfer
multiplicity is followed, at the same prime and an index at least as large, by an
infinite multiplicity](goal). -/
lemma gammaExponentHypothesesAnchor :
    (¬AddMonoid.ExponentExists (gammaFraisse 0)) ∧
    ∀ N : ℕ, 2 ≤ N → BoundedExponent (gammaFraisse N) ∧ exponentCondition (gammaFraisse N) :=
  gammaExponentHypotheses

variable (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)]
  (v : ∀ r N, AddGroupNorm (U r N))

-- @node: lem:exact-halves-in-g-r-0
/-- Assume [the family of valued groups satisfies Niemiec's
characterization](hyp:niemiecCharacterization_of_gate)
and [Niemiec's extension property](hyp:niemiecExtensionProperty_of_gate). For
[a diameter parameter](hyp:r) [equal to one or infinity](hyp:hr) and
[an element of finite additive order in the characterized exponent-zero group](hyp:ha),
[there is an element of finite additive order in the same group whose double is the
original element and whose value is half the original value](goal). -/
lemma exactHalvesAnchor
    (niemiecCharacterization_of_gate : niemiecCharacterization U v)
    (niemiecExtensionProperty_of_gate :
      niemiecExtensionProperty U v niemiecCharacterization_of_gate)
    (r : ℝ≥0∞) (hr : ExactHalvesDiameterParameter r)
    (a : rootGroup U v niemiecCharacterization_of_gate r)
      -- @realizes a(element of the characterized exponent-zero universal group)
    (ha : IsOfFinAddOrder a) : -- @realizes a(finite order, including zero)
    ∃ b : rootGroup U v niemiecCharacterization_of_gate r,
      -- @realizes b(finite-order exact half in the same characterized group)
      IsOfFinAddOrder b ∧ 2 • b = a ∧ v r 0 b = v r 0 a / 2 :=
  exactHalves U v niemiecCharacterization_of_gate niemiecExtensionProperty_of_gate r hr a ha

end Papers.NiemiecUniversalGroups260925151v1
