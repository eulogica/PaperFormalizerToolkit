module

public import Toolkit.Foundations.Operator.WordToeplitzInduction

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

universe u i w

variable {A : Type u} {I : Type i}
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The word Toeplitz algebra in the representation universe of the carrier type. -/
abbrev WordToeplitzAlgebraAt (_carrier : Type w)
    (X : RightHilbertCorrespondence A (CStarStandardColumn I A)) : Type _ :=
  UniversalToeplitzAlgebra.{u, max u i, w} X

end Toolkit.Foundations.Operator
