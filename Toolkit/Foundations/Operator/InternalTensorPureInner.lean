module

public import Toolkit.Foundations.Operator.ToeplitzRepresentation

/-!
# Inner products on pure internal tensors

The standard pairing takes the inner product in the first factor,
applies it by the left action, and takes the inner product in the
second factor. The two balancing equations follow from right
linearity and from the adjoint of that left action.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra

variable {A E F : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Module Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [Module Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F] [IsScalarTower ℂ Aᵐᵒᵖ F] [SMulCommClass ℂ Aᵐᵒᵖ F]

variable (X : RightHilbertCorrespondence A F)

/-- The standard formula on two pure tensors. -/
def internalTensorPureInner (x : E) (v : F) (y : E) (w : F) : Aᵐᵒᵖ :=
  inner Aᵐᵒᵖ v (X.leftAction (inner Aᵐᵒᵖ x y).unop w)

theorem internalTensorPureInner_balance_first (a : A) (x y : E) (v w : F) :
    internalTensorPureInner X (MulOpposite.op a • x) v y w =
      internalTensorPureInner X x (X.leftAction a v) y w := by
  simp only [internalTensorPureInner, CStarModule.inner_op_smul_left, MulOpposite.unop_mul,
    MulOpposite.unop_star, MulOpposite.unop_op, map_mul]
  rw [mul_apply_eq_comp, X.left_adjoint]

theorem internalTensorPureInner_balance_second (a : A) (x y : E) (v w : F) :
    internalTensorPureInner X x v (MulOpposite.op a • y) w =
      internalTensorPureInner X x v y (X.leftAction a w) := by
  simp only [internalTensorPureInner, CStarModule.inner_op_smul_right, MulOpposite.unop_mul,
    MulOpposite.unop_op, map_mul, mul_apply_eq_comp]

theorem internalTensorPureInner_star (x y : E) (v w : F) :
    star (internalTensorPureInner X x v y w) = internalTensorPureInner X y w x v := by
  simp only [internalTensorPureInner]
  rw [CStarModule.star_inner, X.left_adjoint, ← MulOpposite.unop_star, CStarModule.star_inner]

theorem leftAction_inner_leftAction (a b : A) (v w : F) :
    inner Aᵐᵒᵖ (X.leftAction a v) (X.leftAction b w) =
      inner Aᵐᵒᵖ v (X.leftAction (star a * b) w) := by
  rw [X.left_adjoint, map_mul, mul_apply_eq_comp]

#print axioms internalTensorPureInner_balance_first
#print axioms internalTensorPureInner_balance_second
#print axioms internalTensorPureInner_star

end Toolkit.Foundations.Operator