module

public import Mathlib.Analysis.CStarAlgebra.Module.Defs
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Toeplitz representations of right Hilbert C*-correspondences

Use the opposite algebra for the right action in Mathlib's C*-module
convention. The inner-product relation implies contractivity of the
creation map in every Toeplitz representation.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

variable (A E : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Module Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

/-- A unital adjointable left action on a right Hilbert C*-module. -/
structure RightHilbertCorrespondence [CompleteSpace E]
    [IsScalarTower ℂ Aᵐᵒᵖ E] [SMulCommClass ℂ Aᵐᵒᵖ E] where
  leftAction : A →ₐ[ℂ] (E →L[ℂ] E)
  left_commutes_right (a b : A) (x : E) :
    leftAction a (MulOpposite.op b • x) = MulOpposite.op b • leftAction a x
  left_adjoint (a : A) (x y : E) :
    inner Aᵐᵒᵖ (leftAction a x) y = inner Aᵐᵒᵖ x (leftAction (star a) y)

variable {A E}
  [CompleteSpace E] [IsScalarTower ℂ Aᵐᵒᵖ E] [SMulCommClass ℂ Aᵐᵒᵖ E]

/-- A representation of the coefficient and creation generators. -/
structure ToeplitzRepresentation (X : RightHilbertCorrespondence A E)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  coefficient : A →⋆ₐ[ℂ] (H →L[ℂ] H)
  creation : E →ₗ[ℂ] (H →L[ℂ] H)
  creation_inner (x y : E) :
    star (creation x) * creation y = coefficient (inner Aᵐᵒᵖ x y).unop
  coefficient_creation (a : A) (x : E) :
    coefficient a * creation x = creation (X.leftAction a x)
  creation_coefficient (a : A) (x : E) :
    creation x * coefficient a = creation (MulOpposite.op a • x)

namespace ToeplitzRepresentation

variable {X : RightHilbertCorrespondence A E}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_creation_le (T : ToeplitzRepresentation X H) (x : E) :
    ‖T.creation x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖T.creation x‖ ^ 2 = ‖star (T.creation x) * T.creation x‖ := by
      rw [CStarRing.norm_star_mul_self, pow_two]
    _ = ‖T.coefficient (inner Aᵐᵒᵖ x x).unop‖ := by rw [T.creation_inner]
    _ ≤ ‖(inner Aᵐᵒᵖ x x).unop‖ :=
      NonUnitalStarAlgHom.norm_apply_le T.coefficient.toNonUnitalStarAlgHom _
    _ = ‖inner Aᵐᵒᵖ x x‖ := MulOpposite.norm_unop _
    _ = ‖x‖ ^ 2 := (CStarModule.norm_sq_eq Aᵐᵒᵖ).symm

def creationCLM (T : ToeplitzRepresentation X H) : E →L[ℂ] (H →L[ℂ] H) :=
  T.creation.mkContinuous 1 fun x => by
    simpa only [one_mul] using T.norm_creation_le x

#print axioms norm_creation_le

end ToeplitzRepresentation

end Toolkit.Foundations.Operator
