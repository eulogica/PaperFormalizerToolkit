module

public import Toolkit.Foundations.Operator.CStarTensorNormCompletion
public import Toolkit.Staging.CStarTensorNorms.LeastNorm

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator.Nuclearity
open scoped TensorProduct

/-- Murphy, *C*-Algebras and Operator Theory*, Theorem 6.4.18.
The spatial C*-norm is the least norm among the C*-norms on the
algebraic tensor product. We use its existence in the intrinsic
least-norm formulation. It is proved in `Toolkit.Staging.CStarTensorNorms.LeastNorm`. -/
theorem murphy1990_theorem_6_4_18_exists_least_cstar_tensor_norm
    (A D : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D] :
    ∃ p : RingNorm (A ⊗[ℂ] D), IsLeastCStarTensorNorm p :=
  ⟨leastTensorNorm A D, isLeast_leastTensorNorm⟩

/-- The least C*-tensor norm on the algebraic tensor product. -/
noncomputable def minimalCStarTensorNorm
    (A D : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D] :
    RingNorm (A ⊗[ℂ] D) :=
  Classical.choose (murphy1990_theorem_6_4_18_exists_least_cstar_tensor_norm A D)

theorem isLeast_minimalCStarTensorNorm
    (A D : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D] :
    IsLeastCStarTensorNorm (minimalCStarTensorNorm A D) :=
  Classical.choose_spec (murphy1990_theorem_6_4_18_exists_least_cstar_tensor_norm A D)

/-- The normed-space carrier of the completed minimum tensor norm. -/
noncomputable abbrev MinimalCStarTensor
    (A D : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D] :=
  CStarTensorNormCompletion (minimalCStarTensorNorm A D)

#print axioms isLeast_minimalCStarTensorNorm

end Papers.DixmierSpectra260926319v2.Certificate
