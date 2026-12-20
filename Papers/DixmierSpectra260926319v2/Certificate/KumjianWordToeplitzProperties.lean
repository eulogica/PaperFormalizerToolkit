module

public import Papers.DixmierSpectra260926319v2.Certificate.KatsuraWordToeplitzUniqueness
public import Toolkit.Foundations.Operator.RightHilbertModuleCompactSpan
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# The two Kumjian inputs for the standard word correspondence

Kumjian, *On certain Cuntz–Pimsner algebras*, Pacific J. Math. 217
(2004), Proposition 2.1 and Theorem 2.8. The compact-preimage conclusion
of Proposition 2.1 makes every Toeplitz coordinate covariant. In this
zero-ideal case the genuine covariance equations impose no conditions.
The same diagonal generated model therefore serves for both
universal algebras. Faithful word evaluation identifies it with the
mathematical Toeplitz algebra. Theorem 2.8 is used for the compression
of a nonzero positive element, expressed as a nonzero adjoint square.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator TopologicalSpace
open scoped CStarAlgebra

variable {I A : Type} [DecidableEq I] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local notation "L" => HilbertSumL2 I ℂ
local notation "e" => LinearIsometryEquiv.refl ℂ (HilbertSumL2 I ℂ)

variable (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)

set_option maxHeartbeats 2000000 in
axiom kumjian2004_proposition_2_1_wordLeftCompactPreimage
    [SeparableSpace A] [SeparableSpace L] [Nontrivial L] :
    let X := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
    (∀ a : A, IsCompactOperator (ρ a) → a = 0) →
    ∀ a : A, X.leftAction a ∈ rightHilbertModuleCompactSpan (A := A) → a = 0

set_option maxHeartbeats 2000000 in
theorem wordToeplitzCoordinates_covariant_of_compact_free
    [SeparableSpace A] [SeparableSpace L] [Nontrivial L]
    (hEssential : ∀ a : A, IsCompactOperator (ρ a) → a = 0) :
    ∀ R : ToeplitzHilbertCoordinate.{0, 0, 0} (wordToeplitzCorrespondence ρ hρ),
      R.representation.IsPimsnerCovariant := by
  intro R
  exact R.representation.isPimsnerCovariant_of_trivial_compact_preimage
    (kumjian2004_proposition_2_1_wordLeftCompactPreimage ρ hρ hEssential)

set_option maxHeartbeats 2000000 in
axiom kumjian2004_theorem_2_8_wordCuntzPimsner_compression
    [SeparableSpace A] [SeparableSpace L] [Nontrivial L] :
    let X := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
    let D := UniversalToeplitzAlgebra.{0, 0, 0} X
    (∀ a : A, IsCompactOperator (ρ a) → a = 0) →
    Function.Injective (wordToeplitzToConcrete ρ hρ e ρ) →
    (∀ R : ToeplitzHilbertCoordinate.{0, 0, 0} X, R.representation.IsPimsnerCovariant) →
    ∀ y : D, star y * y ≠ 0 → ∃ z : D, star z * (star y * y) * z = 1

set_option maxHeartbeats 2000000 in
theorem wordToeplitz_adjointSquare_compression
    [SeparableSpace A] [SeparableSpace L] [Nontrivial L]
    (hEssential : ∀ a : A, IsCompactOperator (ρ a) → a = 0) :
    let D := UniversalToeplitzAlgebra.{0, 0, 0} (wordToeplitzCorrespondence ρ hρ)
    ∀ y : D, star y * y ≠ 0 → ∃ z : D, star z * (star y * y) * z = 1 :=
  kumjian2004_theorem_2_8_wordCuntzPimsner_compression ρ hρ hEssential
    (injective_wordToeplitzToConcrete_of_faithful_vacuum ρ hρ e ρ hρ)
    (wordToeplitzCoordinates_covariant_of_compact_free ρ hρ hEssential)

#print axioms wordToeplitzCoordinates_covariant_of_compact_free
#print axioms wordToeplitz_adjointSquare_compression

end Papers.DixmierSpectra260926319v2.Certificate