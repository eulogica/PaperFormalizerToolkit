module

public import Papers.DixmierSpectra260926319v2.Certificate.PublishedSpatialTensorNorm
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Exactness for the minimal tensor completion

Use the actual factorwise map of algebraic tensor products, then extend it
to the two Banach completions. The map is contractive because the least
C*-norm is functorial.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open UniformSpace Toolkit.Foundations.Operator.Nuclearity
open scoped TensorProduct

variable {A D A' D' : Type*}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
  [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra D']

/-- Murphy, *C*-Algebras and Operator Theory*, Theorem 6.5.1,
restricted to the norm bound for the factorwise map. It is proved in
`Toolkit.Staging.CStarTensorNorms.LeastNorm`. -/
theorem murphy1990_theorem_6_5_1_minimal_tensor_map_contractive
    (φ : A →⋆ₙₐ[ℂ] A') (ψ : D →⋆ₙₐ[ℂ] D') (x : A ⊗[ℂ] D) :
    minimalCStarTensorNorm A' D'
        (TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D') x) ≤
      minimalCStarTensorNorm A D x :=
  (isLeast_minimalCStarTensorNorm A D).map_le (isLeast_minimalCStarTensorNorm A' D') φ ψ x

/-- Extend the algebraic map of the two factors to their spatial
Banach completions. -/
noncomputable def minimalCStarTensorMap
    (φ : A →⋆ₙₐ[ℂ] A') (ψ : D →⋆ₙₐ[ℂ] D') :
    MinimalCStarTensor A D → MinimalCStarTensor A' D' := by
  let p := minimalCStarTensorNorm A D
  let q := minimalCStarTensorNorm A' D'
  letI : NormedAddCommGroup (A ⊗[ℂ] D) := p.toAddGroupNorm.toNormedAddCommGroup
  letI : NormedAddCommGroup (A' ⊗[ℂ] D') := q.toAddGroupNorm.toNormedAddCommGroup
  letI : NormedSpace ℂ (A ⊗[ℂ] D) :=
    { toModule := inferInstance
      norm_smul_le := fun c x => ((isLeast_minimalCStarTensorNorm A D).1.1 c x).le }
  letI : NormedSpace ℂ (A' ⊗[ℂ] D') :=
    { toModule := inferInstance
      norm_smul_le := fun c x => ((isLeast_minimalCStarTensorNorm A' D').1.1 c x).le }
  let f := TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D')
  let F := f.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact murphy1990_theorem_6_5_1_minimal_tensor_map_contractive φ ψ x)
  change Completion (A ⊗[ℂ] D) → Completion (A' ⊗[ℂ] D')
  exact fun x => F.completion x

/-- Exactness of the sequence with zero at both ends. -/
def CStarShortExactPair {E F G : Type*} [Zero G] (i : E → F) (q : F → G) : Prop :=
  Function.Injective i ∧ Function.Surjective q ∧
    ∀ x : F, q x = 0 ↔ x ∈ Set.range i

universe u v

/-- Tensoring on the left by the same C*-algebra preserves all short
exact C*-sequences in the test universe. -/
def CStarExact (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (I D Q : Type v) [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra Q]
    (i : I →⋆ₙₐ[ℂ] D) (q : D →⋆ₙₐ[ℂ] Q),
    CStarShortExactPair i q →
      CStarShortExactPair
        (minimalCStarTensorMap (NonUnitalStarAlgHom.id ℂ A) i)
        (minimalCStarTensorMap (NonUnitalStarAlgHom.id ℂ A) q)

#print axioms CStarExact

end Papers.DixmierSpectra260926319v2.Certificate
