module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Algebraic balancing over a possibly noncommutative coefficient ring

Start with the tensor product over the central ground ring. Impose the
relation between the right coefficient action on the first factor and
the left action on the second. This is the algebraic quotient used
before the null-space quotient and completion of an internal tensor
product.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator

section Balanced

variable {R A E F G : Type*} [CommRing R] [Ring A]
  [AddCommGroup E] [Module R E] [SMul Aᵐᵒᵖ E]
  [AddCommGroup F] [Module R F] [SMul A F]
  [AddCommGroup G] [Module R G]

open scoped TensorProduct

/-- The relations that balance the two coefficient actions. -/
def coefficientBalanceRelations : Submodule R (E ⊗[R] F) :=
  Submodule.span R (Set.range (fun p : A × E × F =>
    TensorProduct.tmul R (MulOpposite.op p.1 • p.2.1) p.2.2 -
      TensorProduct.tmul R p.2.1 (p.1 • p.2.2)))

/-- The ground-ring tensor product with the coefficient balancing relations imposed. -/
abbrev AlgebraicBalancedTensor :=
  (E ⊗[R] F) ⧸ coefficientBalanceRelations (R := R) (A := A) (E := E) (F := F)

namespace AlgebraicBalancedTensor

local notation "S" => coefficientBalanceRelations (R := R) (A := A) (E := E) (F := F)
local notation "Q" => AlgebraicBalancedTensor (R := R) (A := A) (E := E) (F := F)

def pure (x : E) (y : F) : Q :=
  (S).mkQ (TensorProduct.tmul R x y)

theorem pure_balanced (a : A) (x : E) (y : F) :
    pure (R := R) (A := A) (MulOpposite.op a • x) y =
      pure (R := R) (A := A) x (a • y) := by
  change (S).mkQ (TensorProduct.tmul R (MulOpposite.op a • x) y) =
    (S).mkQ (TensorProduct.tmul R x (a • y))
  apply sub_eq_zero.mp
  rw [← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact Submodule.subset_span ⟨(a, x, y), rfl⟩

/-- A ground-ring bilinear map respecting the coefficient actions descends to the quotient. -/
def lift (B : E →ₗ[R] F →ₗ[R] G)
    (hB : ∀ (a : A) x y, B (MulOpposite.op a • x) y = B x (a • y)) :
    Q →ₗ[R] G :=
  (S).liftQ (TensorProduct.lift B) (by
    apply Submodule.span_le.2
    rintro _ ⟨⟨a, x, y⟩, rfl⟩
    rw [LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      hB, sub_self])

@[simp]
theorem lift_pure (B : E →ₗ[R] F →ₗ[R] G)
    (hB : ∀ (a : A) x y, B (MulOpposite.op a • x) y = B x (a • y)) (x : E) (y : F) :
    lift (A := A) B hB (pure (R := R) (A := A) x y) = B x y := rfl

@[elab_as_elim]
theorem induction_on {motive : Q → Prop} (q : Q) (zero : motive 0)
    (pureCase : ∀ x y, motive (pure (R := R) (A := A) x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive q := by
  obtain ⟨z, rfl⟩ := (S).mkQ_surjective q
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · simpa only [map_zero] using zero
  · exact pureCase
  · intro x y hx hy
    rw [map_add]
    exact add _ _ hx hy

theorem hom_ext {f g : Q →ₗ[R] G}
    (h : ∀ x y, f (pure (R := R) (A := A) x y) = g (pure (R := R) (A := A) x y)) :
    f = g := by
  have hcomp : f.comp (S).mkQ = g.comp (S).mkQ :=
    TensorProduct.ext' (fun x y => h x y)
  apply LinearMap.ext
  intro q
  obtain ⟨z, rfl⟩ := (S).mkQ_surjective q
  exact DFunLike.congr_fun hcomp z

end AlgebraicBalancedTensor
end Balanced

namespace AlgebraicBalancedTensor

section LeftUnit

variable {R A F : Type*} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup F] [Module R F] [Module A F] [IsScalarTower R A F] [SMulCommClass A R F]

local notation "T" => AlgebraicBalancedTensor (R := R) (A := A) (E := A) (F := F)
local notation "P" => coefficientBalanceRelations (R := R) (A := A) (E := A) (F := F)

/-- Coefficient multiplication descends from a pure tensor to the left module. -/
def leftUnitMap : T →ₗ[R] F :=
  lift (A := A) (Algebra.lsmul R R F (A := A)).toLinearMap (by
    intro a b x
    change (MulOpposite.op a • b) • x = b • (a • x)
    rw [op_smul_eq_mul, mul_smul])

/-- The inverse of coefficient multiplication tensors with the coefficient unit. -/
def leftUnitInv : F →ₗ[R] T :=
  (P).mkQ.comp (TensorProduct.mk R A F 1)

@[simp] theorem leftUnitMap_pure (a : A) (x : F) :
    leftUnitMap (R := R) (A := A) (pure (R := R) (A := A) a x) = a • x := rfl

@[simp] theorem leftUnitInv_apply (x : F) :
    leftUnitInv (R := R) (A := A) x = pure (R := R) (A := A) (1 : A) x := rfl

/-- The canonical equivalence between a left module and the balanced tensor with its coefficients. -/
def leftUnit : T ≃ₗ[R] F :=
  LinearEquiv.ofLinearMap (leftUnitMap (R := R) (A := A)) (leftUnitInv (R := R) (A := A))
    (by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, leftUnitInv_apply, leftUnitMap_pure,
        LinearMap.id_apply, one_smul])
    (by
      apply hom_ext
      intro a x
      simp only [LinearMap.comp_apply, leftUnitMap_pure, leftUnitInv_apply, LinearMap.id_apply]
      simpa only [op_smul_eq_mul, one_mul] using
        (pure_balanced (R := R) (A := A) a (1 : A) x).symm)

end LeftUnit

end AlgebraicBalancedTensor

#print axioms AlgebraicBalancedTensor.pure_balanced
#print axioms AlgebraicBalancedTensor.lift_pure
#print axioms AlgebraicBalancedTensor.induction_on
#print axioms AlgebraicBalancedTensor.hom_ext
#print axioms AlgebraicBalancedTensor.leftUnit

end Toolkit.Foundations.Operator