module

public import Papers.DixmierSpectra260926319v2.Certificate.KatsuraWordToeplitzUniqueness
public import Papers.DixmierSpectra260926319v2.Certificate.SpatialTensorExactness
public import Toolkit.Foundations.Operator.NuclearTensorNorm

/-!
# Exactness and nuclearity of the Toeplitz algebra

Katsura, *On C*-algebras associated with C*-correspondences*, J. Funct.
Anal. 217 (2004), Theorems 7.1 and 7.2. The two equivalences are stated
separately for the paper's standard-column correspondence. Faithful
evaluation identifies the diagonal Toeplitz model with the universal
algebra, using Theorem 6.2 in the preceding module. The coefficient and
Toeplitz properties use the same test universe. For the mathematical
interpretation, a tensor exactness witness is contained in a separable
test extension by taking the countably many coefficients of its tensor
approximants, intersecting with the kernel and passing to the image.
A difference of two tensor norms is detected on a tensor with finitely
many coefficients, which also generates a separable test subalgebra.
Separable metric carriers can be encoded in a small universe by distances
to a countable dense sequence. This is the source interpretation of
the restricted-universe predicates in these named assumptions.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra

variable {I A : Type} [DecidableEq I] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local notation "L" => HilbertSumL2 I ℂ
local notation "e" => LinearIsometryEquiv.refl ℂ (HilbertSumL2 I ℂ)

variable (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ)) (hρ : Function.Injective ρ)

set_option maxHeartbeats 2000000 in
axiom katsura2004_theorem_7_1_wordToeplitz_exact :
    let X := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
    let D := UniversalToeplitzAlgebra.{0, 0, 0} X
    Function.Injective (wordToeplitzToConcrete ρ hρ e ρ) →
      (CStarExact.{0, 0} A ↔ CStarExact.{1, 0} D)

set_option maxHeartbeats 2000000 in
axiom katsura2004_theorem_7_2_wordToeplitz_nuclear :
    let X := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
    let D := UniversalToeplitzAlgebra.{0, 0, 0} X
    Function.Injective (wordToeplitzToConcrete ρ hρ e ρ) →
      (HasUniqueCStarTensorNorm.{0, 0} A ↔ HasUniqueCStarTensorNorm.{1, 0} D)

set_option maxHeartbeats 2000000 in
theorem wordToeplitz_exact (hA : CStarExact.{0, 0} A) :
    CStarExact.{1, 0}
      (UniversalToeplitzAlgebra.{0, 0, 0} (wordToeplitzCorrespondence ρ hρ)) :=
  (katsura2004_theorem_7_1_wordToeplitz_exact ρ hρ
    (injective_wordToeplitzToConcrete_of_faithful_vacuum ρ hρ e ρ hρ)).1 hA

set_option maxHeartbeats 2000000 in
theorem wordToeplitz_nuclear (hA : HasUniqueCStarTensorNorm.{0, 0} A) :
    HasUniqueCStarTensorNorm.{1, 0}
      (UniversalToeplitzAlgebra.{0, 0, 0} (wordToeplitzCorrespondence ρ hρ)) :=
  (katsura2004_theorem_7_2_wordToeplitz_nuclear ρ hρ
    (injective_wordToeplitzToConcrete_of_faithful_vacuum ρ hρ e ρ hρ)).1 hA

#print axioms wordToeplitz_exact
#print axioms wordToeplitz_nuclear

end Papers.DixmierSpectra260926319v2.Certificate
