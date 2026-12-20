module

public import Toolkit.Foundations.Operator.AlgebraicBalancedTensor
public import Toolkit.Foundations.Operator.InternalTensorPureInner
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Two-fold creation products on balanced tensors

Multiplication of two creation operators descends to the algebraic
square of the correspondence. The adjoint product of two pure-tensor
images gives the represented internal inner product.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra

variable {A E H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [Module Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [IsScalarTower ℂ Aᵐᵒᵖ E] [SMulCommClass ℂ Aᵐᵒᵖ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The prescribed left action used for balancing. -/
def RightHilbertCorrespondence.leftSmul (X : RightHilbertCorrespondence A E) : SMul A E :=
  ⟨fun a x => X.leftAction a x⟩

/-- The algebraic square over the coefficient algebra. -/
abbrev RightHilbertCorrespondence.algebraicSquare (X : RightHilbertCorrespondence A E) :=
  letI : SMul A E := X.leftSmul
  AlgebraicBalancedTensor (R := ℂ) (A := A) (E := E) (F := E)

def RightHilbertCorrespondence.pureSquare (X : RightHilbertCorrespondence A E) (x y : E) :
    X.algebraicSquare :=
  letI : SMul A E := X.leftSmul
  AlgebraicBalancedTensor.pure (R := ℂ) (A := A) x y

variable {X : RightHilbertCorrespondence A E}

/-- The represented product of two creation operators, defined on the balanced quotient. -/
def ToeplitzRepresentation.balancedCreationSquare (T : ToeplitzRepresentation X H) :
    X.algebraicSquare →ₗ[ℂ] (H →L[ℂ] H) := by
  letI : SMul A E := X.leftSmul
  let B := (LinearMap.mul ℂ (H →L[ℂ] H)).compl₁₂ T.creation T.creation
  refine AlgebraicBalancedTensor.lift (A := A) B ?_
  intro a x y
  change T.creation (MulOpposite.op a • x) * T.creation y =
    T.creation x * T.creation (X.leftAction a y)
  rw [← T.creation_coefficient, ← T.coefficient_creation, mul_assoc]

@[simp]
theorem ToeplitzRepresentation.balancedCreationSquare_pure
    (T : ToeplitzRepresentation X H) (x y : E) :
    T.balancedCreationSquare (X.pureSquare x y) = T.creation x * T.creation y :=
  rfl

theorem ToeplitzRepresentation.balancedCreationSquare_star_mul
    (T : ToeplitzRepresentation X H) (x v y w : E) :
    star (T.balancedCreationSquare (X.pureSquare x v)) *
        T.balancedCreationSquare (X.pureSquare y w) =
      T.coefficient (internalTensorPureInner X x v y w).unop := by
  rw [T.balancedCreationSquare_pure, T.balancedCreationSquare_pure, star_mul]
  calc
    (star (T.creation v) * star (T.creation x)) * (T.creation y * T.creation w) =
        star (T.creation v) * ((star (T.creation x) * T.creation y) * T.creation w) := by
      simp only [mul_assoc]
    _ = _ := by
      rw [T.creation_inner, T.coefficient_creation, T.creation_inner, internalTensorPureInner]


theorem ToeplitzRepresentation.balancedCreationSquare_star_mul_mem_range
    (T : ToeplitzRepresentation X H) (p q : X.algebraicSquare) :
    star (T.balancedCreationSquare p) * T.balancedCreationSquare q ∈ T.coefficient.range := by
  letI : SMul A E := X.leftSmul
  induction p using (AlgebraicBalancedTensor.induction_on (R := ℂ) (A := A) (E := E) (F := E)) with
  | zero =>
    rw [map_zero, star_zero, zero_mul]
    exact T.coefficient.range.zero_mem
  | pureCase x v =>
    induction q using (AlgebraicBalancedTensor.induction_on (R := ℂ) (A := A) (E := E) (F := E)) with
    | zero =>
      rw [map_zero, mul_zero]
      exact T.coefficient.range.zero_mem
    | pureCase y w =>
      change star (T.balancedCreationSquare (X.pureSquare x v)) *
        T.balancedCreationSquare (X.pureSquare y w) ∈ T.coefficient.range
      exact ⟨(internalTensorPureInner X x v y w).unop,
        (T.balancedCreationSquare_star_mul x v y w).symm⟩
    | add q₁ q₂ ih₁ ih₂ =>
      rw [map_add, mul_add]
      exact T.coefficient.range.add_mem ih₁ ih₂
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, star_add, add_mul]
    exact T.coefficient.range.add_mem ih₁ ih₂

/-- Pull the represented inner product back to the coefficient algebra. -/
def ToeplitzRepresentation.balancedSquareInner
    (T : ToeplitzRepresentation X H) (p q : X.algebraicSquare) : A :=
  Classical.choose (T.balancedCreationSquare_star_mul_mem_range p q)

theorem ToeplitzRepresentation.coefficient_balancedSquareInner
    (T : ToeplitzRepresentation X H) (p q : X.algebraicSquare) :
    T.coefficient (T.balancedSquareInner p q) =
      star (T.balancedCreationSquare p) * T.balancedCreationSquare q :=
  Classical.choose_spec (T.balancedCreationSquare_star_mul_mem_range p q)

theorem ToeplitzRepresentation.balancedSquareInner_pure
    (T : ToeplitzRepresentation X H) (hT : Function.Injective T.coefficient) (x v y w : E) :
    T.balancedSquareInner (X.pureSquare x v) (X.pureSquare y w) =
      (internalTensorPureInner X x v y w).unop :=
  hT ((T.coefficient_balancedSquareInner _ _).trans (T.balancedCreationSquare_star_mul x v y w))

theorem ToeplitzRepresentation.balancedSquareInner_star
    (T : ToeplitzRepresentation X H) (hT : Function.Injective T.coefficient)
    (p q : X.algebraicSquare) :
    star (T.balancedSquareInner p q) = T.balancedSquareInner q p := by
  apply hT
  rw [map_star, T.coefficient_balancedSquareInner p q, star_mul, star_star,
    T.coefficient_balancedSquareInner q p]

theorem ToeplitzRepresentation.balancedSquareInner_add_right
    (T : ToeplitzRepresentation X H) (hT : Function.Injective T.coefficient)
    (p q r : X.algebraicSquare) :
    T.balancedSquareInner p (q + r) = T.balancedSquareInner p q + T.balancedSquareInner p r := by
  apply hT
  simp only [T.coefficient_balancedSquareInner, map_add, mul_add]

theorem ToeplitzRepresentation.balancedSquareInner_smul_right
    (T : ToeplitzRepresentation X H) (hT : Function.Injective T.coefficient)
    (z : ℂ) (p q : X.algebraicSquare) :
    T.balancedSquareInner p (z • q) = z • T.balancedSquareInner p q := by
  apply hT
  simp only [T.coefficient_balancedSquareInner, map_smul, mul_smul_comm]

theorem ToeplitzRepresentation.norm_balancedCreationSquare_sq
    (T : ToeplitzRepresentation X H) (hT : Function.Injective T.coefficient)
    (p : X.algebraicSquare) : ‖T.balancedCreationSquare p‖ ^ 2 = ‖T.balancedSquareInner p p‖ := by
  let b := T.balancedCreationSquare p
  calc
    ‖b‖ ^ 2 = ‖star b * b‖ := by rw [CStarRing.norm_star_mul_self, pow_two]
    _ = ‖T.coefficient (T.balancedSquareInner p p)‖ :=
      congrArg norm (T.coefficient_balancedSquareInner p p).symm
    _ = _ := NonUnitalStarAlgHom.norm_map T.coefficient hT _

#print axioms ToeplitzRepresentation.balancedCreationSquare_star_mul
#print axioms ToeplitzRepresentation.balancedSquareInner_pure
#print axioms ToeplitzRepresentation.norm_balancedCreationSquare_sq

end Toolkit.Foundations.Operator