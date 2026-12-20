module

public import Toolkit.Foundations.Operator.OrthogonalIsometryWordCoefficient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# The vacuum coefficient representation

The norm-sum covariance makes the joint adjoint kernel invariant under
each coefficient and its adjoint. Restricting the coefficient action
to this closed submodule gives a unital star representation on the vacuum.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

variable {I A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : I → H →L[ℂ] H) (B : A →⋆ₐ[ℂ] (H →L[ℂ] H))
  (c : A → I → I → ℂ)
  (hCov : ∀ a i, HasSum (fun j => (c a i j) • S j) (B a * S i))

local notation "V" => orthogonalIsometryVacuum S

/-- The restriction of a single coefficient operator to the vacuum. -/
def orthogonalIsometryVacuumCoefficientOperator (a : A) : V →L[ℂ] V := by
  classical
  exact (B a).restrict (p := V) (q := V)
    (orthogonalIsometryVacuum_coefficient_mem S B c hCov a)

@[simp]
theorem orthogonalIsometryVacuumCoefficientOperator_coe_apply (a : A) (x : V) :
    (orthogonalIsometryVacuumCoefficientOperator S B c hCov a x : H) = B a (x : H) :=
  rfl

/-- Taking the adjoint commutes with restricting the coefficient action to the vacuum. -/
theorem orthogonalIsometryVacuumCoefficientOperator_adjoint (a : A) :
    (orthogonalIsometryVacuumCoefficientOperator S B c hCov a).adjoint =
      orthogonalIsometryVacuumCoefficientOperator S B c hCov (star a) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  change inner ℂ (B (star a) (x : H)) (y : H) = inner ℂ (x : H) (B a (y : H))
  rw [map_star, ContinuousLinearMap.star_eq_adjoint]
  exact (B a).adjoint_inner_left (y : H) (x : H)

/-- Restrict the unital coefficient representation to the exact joint kernel. -/
def orthogonalIsometryVacuumCoefficientRep : A →⋆ₐ[ℂ] (V →L[ℂ] V) where
  toFun := orthogonalIsometryVacuumCoefficientOperator S B c hCov
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change B 1 (x : H) = (x : H)
    rw [map_one, one_apply_eq_self]
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change B (a * b) (x : H) = B a (B b (x : H))
    rw [map_mul, mul_apply_eq_comp]
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change B 0 (x : H) = 0
    rw [map_zero, zero_apply]
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change B (a + b) (x : H) = B a (x : H) + B b (x : H)
    rw [map_add, add_apply]
  commutes' z := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change B (algebraMap ℂ A z) (x : H) = z • (x : H)
    rw [AlgHomClass.commutes, ContinuousLinearMap.algebraMap_apply]
  map_star' a := by
    change orthogonalIsometryVacuumCoefficientOperator S B c hCov (star a) =
      star (orthogonalIsometryVacuumCoefficientOperator S B c hCov a)
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (orthogonalIsometryVacuumCoefficientOperator_adjoint S B c hCov a).symm

@[simp]
theorem orthogonalIsometryVacuumCoefficientRep_coe_apply (a : A) (x : V) :
    (orthogonalIsometryVacuumCoefficientRep S B c hCov a x : H) = B a (x : H) :=
  rfl

theorem orthogonalIsometryVacuumCoefficientRep_adjoint (a : A) :
    (orthogonalIsometryVacuumCoefficientRep S B c hCov a).adjoint =
      orthogonalIsometryVacuumCoefficientRep S B c hCov (star a) :=
  orthogonalIsometryVacuumCoefficientOperator_adjoint S B c hCov a

#print axioms orthogonalIsometryVacuumCoefficientRep
#print axioms orthogonalIsometryVacuumCoefficientRep_coe_apply
#print axioms orthogonalIsometryVacuumCoefficientRep_adjoint

end Toolkit.Foundations.Operator
