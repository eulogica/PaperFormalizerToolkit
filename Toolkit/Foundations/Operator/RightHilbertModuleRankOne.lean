module

public import Toolkit.Foundations.Operator.ToeplitzRepresentation
public import Toolkit.Foundations.Operator.CStarModuleCompletedInner

/-!
# Rank-one operators of right Hilbert C*-modules

The rank-one map is given by the right action against the inner
product. Its boundedness, adjoint, and composition identities
prepare the norm closure of finite-rank module operators.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra

variable {A E : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Module Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [IsScalarTower ℂ Aᵐᵒᵖ E]

/-- The operator that sends an input to the first vector times its inner product with the second. -/
def rightHilbertModuleRankOne (x y : E) : E →L[ℂ] E := by
  let T : E →ₗ[ℂ] E :=
    { toFun := fun z => inner Aᵐᵒᵖ y z • x
      map_add' := fun v w => by
        rw [CStarModule.inner_add_right, add_smul]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, CStarModule.inner_smul_right_complex, smul_assoc] }
  refine T.mkContinuous (‖y‖ * ‖x‖) fun v => ?_
  change ‖inner Aᵐᵒᵖ y v • x‖ ≤ (‖y‖ * ‖x‖) * ‖v‖
  calc
    _ ≤ ‖inner Aᵐᵒᵖ y v‖ * ‖x‖ := cstarModule_norm_smul_le _ _
    _ ≤ (‖y‖ * ‖v‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right
        (CStarModule.norm_inner_le (A := Aᵐᵒᵖ) E (x := y) (y := v)) (norm_nonneg x)
    _ = _ := by ring

@[simp]
theorem rightHilbertModuleRankOne_apply (x y z : E) :
    rightHilbertModuleRankOne (A := A) x y z = inner Aᵐᵒᵖ y z • x :=
  rfl

theorem rightHilbertModuleRankOne_right_smul (a : Aᵐᵒᵖ) (x y z : E) :
    rightHilbertModuleRankOne (A := A) x y (a • z) =
      a • rightHilbertModuleRankOne (A := A) x y z := by
  rw [rightHilbertModuleRankOne_apply, rightHilbertModuleRankOne_apply,
    CStarModule.inner_op_smul_right, mul_smul]

theorem rightHilbertModuleRankOne_adjoint_inner (x y z t : E) :
    inner Aᵐᵒᵖ (rightHilbertModuleRankOne (A := A) x y z) t =
      inner Aᵐᵒᵖ z (rightHilbertModuleRankOne (A := A) y x t) := by
  simp only [rightHilbertModuleRankOne_apply, CStarModule.inner_op_smul_left,
    CStarModule.inner_op_smul_right, CStarModule.star_inner]

theorem rightHilbertModuleRankOne_comp (x y u v : E) :
    (rightHilbertModuleRankOne (A := A) x y).comp (rightHilbertModuleRankOne (A := A) u v) =
      rightHilbertModuleRankOne (A := A) (inner Aᵐᵒᵖ y u • x) v := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.comp_apply, rightHilbertModuleRankOne_apply,
    CStarModule.inner_op_smul_right, mul_smul]

variable [CompleteSpace E] [SMulCommClass ℂ Aᵐᵒᵖ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : RightHilbertCorrespondence A E}

/-- A represented rank-one product acts on all creation operators by the module rank-one map. -/
theorem ToeplitzRepresentation.rankOne_creation (T : ToeplitzRepresentation X H) (x y z : E) :
    (T.creation x * star (T.creation y)) * T.creation z =
      T.creation (rightHilbertModuleRankOne (A := A) x y z) := by
  rw [mul_assoc, T.creation_inner]
  simpa only [rightHilbertModuleRankOne_apply, MulOpposite.op_unop] using
    T.creation_coefficient (inner Aᵐᵒᵖ y z).unop x

#print axioms rightHilbertModuleRankOne
#print axioms rightHilbertModuleRankOne_adjoint_inner
#print axioms ToeplitzRepresentation.rankOne_creation

end Toolkit.Foundations.Operator