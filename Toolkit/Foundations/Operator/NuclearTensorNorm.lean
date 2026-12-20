module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Nuclearity as uniqueness of the C*-tensor norm

Use Mathlib's actual algebraic tensor product and its algebraic multiplication
and involution. The norm is tested on the algebraic tensor product before
completion, including when the second algebra is nonunital.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open scoped TensorProduct

universe u v

/-- A complex ring norm on the algebraic tensor product satisfying the
C*-identity and the norm laws for scalar multiplication and involution. -/
def IsCStarTensorNorm {A : Type u} {D : Type v}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    (p : RingNorm (A ⊗[ℂ] D)) : Prop :=
  (∀ (c : ℂ) (x : A ⊗[ℂ] D), p (c • x) = ‖c‖ * p x) ∧
  (∀ x, p (star x) = p x) ∧
  (∀ x, p (star x * x) = p x * p x)

/-- Nuclearity in tensor form, testing against all C*-algebras in the
specified universe. The existential uniqueness also requires existence. -/
def HasUniqueCStarTensorNorm (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (D : Type v) [NonUnitalCStarAlgebra D],
    ∃! p : RingNorm (A ⊗[ℂ] D), IsCStarTensorNorm p

end Toolkit.Foundations.Operator.Nuclearity
