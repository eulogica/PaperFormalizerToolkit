module

public import Toolkit.Foundations.Operator.NuclearTensorNorm
public import Mathlib.Analysis.Normed.Module.Completion

/-!
# Completing under a C*-tensor norm

Attach the norm to the algebraic tensor carrier before completing it. This
provides the Banach-space part of the minimal tensor product. Multiplication,
involution, and functoriality of the minimal completion are separate layers.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open UniformSpace
open scoped TensorProduct

universe u v

variable {A : Type u} {D : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

/-- A least C*-tensor norm, with literal pointwise comparison on the
same algebraic tensor product. -/
def IsLeastCStarTensorNorm (p : RingNorm (A ⊗[ℂ] D)) : Prop :=
  IsCStarTensorNorm p ∧
    ∀ q : RingNorm (A ⊗[ℂ] D), IsCStarTensorNorm q → ∀ x, p x ≤ q x

theorem eq_of_isLeastCStarTensorNorm {p q : RingNorm (A ⊗[ℂ] D)}
    (hp : IsLeastCStarTensorNorm p) (hq : IsLeastCStarTensorNorm q) : p = q :=
  RingNorm.ext fun x => le_antisymm (hp.2 q hq.1 x) (hq.2 p hp.1 x)

/-- Complete the algebraic tensor product with the specified norm. -/
noncomputable def CStarTensorNormCompletion (p : RingNorm (A ⊗[ℂ] D)) : Type (max u v) := by
  letI : NormedAddCommGroup (A ⊗[ℂ] D) := p.toAddGroupNorm.toNormedAddCommGroup
  exact Completion (A ⊗[ℂ] D)

noncomputable instance cstarTensorNormCompletionNormedAddCommGroup
    (p : RingNorm (A ⊗[ℂ] D)) : NormedAddCommGroup (CStarTensorNormCompletion p) := by
  letI : NormedAddCommGroup (A ⊗[ℂ] D) := p.toAddGroupNorm.toNormedAddCommGroup
  change NormedAddCommGroup (Completion (A ⊗[ℂ] D))
  infer_instance

instance cstarTensorNormCompletionCompleteSpace
    (p : RingNorm (A ⊗[ℂ] D)) : CompleteSpace (CStarTensorNormCompletion p) := by
  letI : NormedAddCommGroup (A ⊗[ℂ] D) := p.toAddGroupNorm.toNormedAddCommGroup
  change CompleteSpace (Completion (A ⊗[ℂ] D))
  infer_instance

/-- Include algebraic tensors into the completion. -/
noncomputable def cstarTensorNormToCompletion (p : RingNorm (A ⊗[ℂ] D))
    (x : A ⊗[ℂ] D) : CStarTensorNormCompletion p := by
  letI : NormedAddCommGroup (A ⊗[ℂ] D) := p.toAddGroupNorm.toNormedAddCommGroup
  exact (x : Completion (A ⊗[ℂ] D))

/-- The induced norm of an algebraic tensor is precisely the input norm. -/
@[simp]
theorem norm_cstarTensorNormToCompletion (p : RingNorm (A ⊗[ℂ] D))
    (x : A ⊗[ℂ] D) : ‖cstarTensorNormToCompletion p x‖ = p x := by
  letI : NormedAddCommGroup (A ⊗[ℂ] D) := p.toAddGroupNorm.toNormedAddCommGroup
  exact Completion.norm_coe x

theorem denseRange_cstarTensorNormToCompletion (p : RingNorm (A ⊗[ℂ] D)) :
    DenseRange (cstarTensorNormToCompletion p) := by
  letI : NormedAddCommGroup (A ⊗[ℂ] D) := p.toAddGroupNorm.toNormedAddCommGroup
  exact Completion.denseRange_coe

end Toolkit.Foundations.Operator.Nuclearity
