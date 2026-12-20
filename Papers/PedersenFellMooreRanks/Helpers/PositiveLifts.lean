module
public import Papers.PedersenFellMooreRanks.Helpers.SectionSubalgebras
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Positive lifting through a C-star quotient
-/

public section

universe u

namespace Papers.PedersenFellMooreRanks


-- @env: S2
variable (A : Type u) [NonUnitalCStarAlgebra A]

-- @node: positiveLift_of_surjective
/-- If [a star-algebra homomorphism is surjective](hyp:hφ) and [p is positive
in its target algebra](hyp:hp), then [p is the image of a positive element
of the source algebra](goal). -/
lemma positiveLift_of_surjective {B : Type u} [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) (hφ : Function.Surjective φ) (p : B) (hp : IsPositive B p) :
    ∃ c : A, IsPositive A c ∧ φ c = p := by
  obtain ⟨b, rfl⟩ := hp
  obtain ⟨a, ha⟩ := hφ b
  refine ⟨star a * a, ⟨a, rfl⟩, ?_⟩
  rw [map_mul, map_star, ha]

/-- If [p is positive in the quotient of the local-section subalgebra by the closed
star ideal J](hyp:hp), then [there is a positive element of that subalgebra whose
image under the quotient map is p](goal).

Blackadar (2006), §II.5.1.5. Here the conclusion is proved from the algebraic quotient-class surjectivity and the
*-homomorphism laws, rather than assumed as a source axiom. -/
-- @node: lem:blackadar-quotient-positive-lift
lemma blackadarQuotientPositiveLift {t : AlgebraDual.{u, u} A}
    (s : PositiveLocalSection A t)
    (J : ClosedStarIdeal (localSectionSubalgebra A s))
    (p : ClosedStarIdeal.CStarQuotient J) (hp : IsPositive _ p) : -- @realizes p(scope)
    ∃ c : localSectionSubalgebra A s, IsPositive _ c ∧ -- @realizes c(positive element of B)
      ClosedStarIdeal.quotientMap J c = p := -- @realizes c(lifts p through the quotient map)
  by
    exact positiveLift_of_surjective (localSectionSubalgebra A s)
      (ClosedStarIdeal.quotientMap J) (ClosedStarIdeal.quotientMap_surjective J) p hp


end Papers.PedersenFellMooreRanks
