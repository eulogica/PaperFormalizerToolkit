module

public import Papers.DixmierSpectra260926319v2.Certificate.ControlledExactness
public import Papers.DixmierSpectra260926319v2.Certificate.KatsuraWordToeplitzUniqueness
public import Papers.DixmierSpectra260926319v2.Certificate.SpatialTensorExactness
public import Toolkit.Foundations.Operator.NuclearTensorNorm

/-!
# Exactness and nuclearity of the Toeplitz algebra

Katsura, *On C*-algebras associated with C*-correspondences*, J. Funct.
Anal. 217 (2004), Theorems 7.1 and 7.2, for the paper's standard-column
correspondence, in the direction in which they are used: the Toeplitz
algebra is exact or nuclear if the coefficient algebra is. Both follow from
the estimate for C*-seminorms in
`Toolkit.Staging.CStarTensorNorms.CreationSystemNorm`. The converses are not
formalised.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra

variable {I A : Type} [DecidableEq I] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]


variable (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ)) (hρ : Function.Injective ρ)

set_option maxHeartbeats 2000000 in
-- The universal algebra of the word correspondence is unfolded here.
/-- The Toeplitz algebra is exact if the coefficient algebra is (Katsura, Theorem 7.1). -/
theorem wordToeplitz_exact (hA : CStarExact.{0, 0} A) :
    CStarExact.{1, 0}
      (UniversalToeplitzAlgebra.{0, 0, 0} (wordToeplitzCorrespondence ρ hρ)) :=
  hA.of_controls (controlsTensorNorms_wordToeplitz.{0, 0, 0} ρ hρ).2

set_option maxHeartbeats 2000000 in
-- The universal algebra of the word correspondence is unfolded here.
/-- The Toeplitz algebra is nuclear if the coefficient algebra is (Katsura, Theorem 7.2). -/
theorem wordToeplitz_nuclear (hA : HasUniqueCStarTensorNorm.{0, 0} A) :
    HasUniqueCStarTensorNorm.{1, 0}
      (UniversalToeplitzAlgebra.{0, 0, 0} (wordToeplitzCorrespondence ρ hρ)) :=
  have h := controlsTensorNorms_wordToeplitz.{0, 0, 0} ρ hρ
  hA.of_controls h.1 h.2

#print axioms wordToeplitz_exact
#print axioms wordToeplitz_nuclear

end Papers.DixmierSpectra260926319v2.Certificate
