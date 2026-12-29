module

public import Papers.DixmierSpectra260926319v2.Certificate.SpatialTensorExactness
public import Papers.DixmierSpectra260926319v2.Certificate.CARStructuralProperties
public import Toolkit.Staging.CStarTensorNorms.Commutative
public import Toolkit.Staging.CStarTensorNorms.Exactness
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# Published inputs to the exactness argument

The spatial exactness predicate is applied to the commutative coefficient
algebra and to CAR. The reduced group algebra of the concrete linear group
is treated in `LinearGroupExactness`.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra TensorProduct

universe u v

/-- Murphy, *C*-Algebras and Operator Theory*, Theorem 6.5.2,
specialized to tensoring by a nuclear C*-algebra. We use the equivalent
left-factor statement under the spatial tensor flip. The proof uses the
injectivity of the least C*-norm and the quotient norm of A ⊗ D on A ⊗ Q. -/
theorem murphy1990_theorem_6_5_2_exact_of_nuclear
    {A : Type u} [NonUnitalCStarAlgebra A] :
    HasUniqueCStarTensorNorm.{u, v} A → CStarExact.{u, v} A := by
  intro hA I D Q _ _ _ i q ⟨hi, hq, hexact⟩
  let p₁ := minimalCStarTensorNorm A I
  let p₂ := minimalCStarTensorNorm A D
  let p₃ := minimalCStarTensorNorm A Q
  have h₁ := isLeast_minimalCStarTensorNorm A I
  have h₂ := isLeast_minimalCStarTensorNorm A D
  have h₃ := isLeast_minimalCStarTensorNorm A Q
  let _ : NormedAddCommGroup (A ⊗[ℂ] I) := p₁.toAddGroupNorm.toNormedAddCommGroup
  let _ : NormedAddCommGroup (A ⊗[ℂ] D) := p₂.toAddGroupNorm.toNormedAddCommGroup
  let _ : NormedAddCommGroup (A ⊗[ℂ] Q) := p₃.toAddGroupNorm.toNormedAddCommGroup
  let _ : NormedSpace ℂ (A ⊗[ℂ] I) :=
    { toModule := inferInstance
      norm_smul_le := fun c x ↦ (h₁.1.1 c x).le }
  let _ : NormedSpace ℂ (A ⊗[ℂ] D) :=
    { toModule := inferInstance
      norm_smul_le := fun c x ↦ (h₂.1.1 c x).le }
  let _ : NormedSpace ℂ (A ⊗[ℂ] Q) :=
    { toModule := inferInstance
      norm_smul_le := fun c x ↦ (h₃.1.1 c x).le }
  let e : A →⋆ₙₐ[ℂ] A := NonUnitalStarAlgHom.id ℂ A
  let j := (TensorProduct.map (e : A →ₗ[ℂ] A) (i : I →ₗ[ℂ] D)).mkContinuous 1 fun x ↦ by
    rw [one_mul]
    exact murphy1990_theorem_6_5_1_minimal_tensor_map_contractive e i x
  let r := (TensorProduct.map (e : A →ₗ[ℂ] A) (q : D →ₗ[ℂ] Q)).mkContinuous 1 fun x ↦ by
    rw [one_mul]
    exact murphy1990_theorem_6_5_1_minimal_tensor_map_contractive e q x
  have hex : Function.Exact (i : I →ₗ[ℂ] D) (q : D →ₗ[ℂ] Q) := hexact
  exact completion_shortExact (j := j) (q := r) (h₁.map_eq h₂ Function.injective_id hi)
    (fun y c hc ↦ exists_lift_lt h₂ h₃ (hA Q) i q hq hexact hc)
    (lTensor_exact A hex hq)

/-- Takesaki's theorem, Murphy Theorem 6.4.15, in the unital case
needed for the compact coefficient algebra. It is proved in
`Toolkit.Staging.CStarTensorNorms.Commutative`. -/
theorem murphy1990_theorem_6_4_15_commutative_nuclear
    (A : Type u) [CommCStarAlgebra A] : HasUniqueCStarTensorNorm.{u, v} A :=
  hasUniqueCStarTensorNorm_of_comm A

theorem compactCoefficients_exact (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    CStarExact.{u, v} C(X, ℂ) :=
  murphy1990_theorem_6_5_2_exact_of_nuclear
    (murphy1990_theorem_6_4_15_commutative_nuclear C(X, ℂ))

theorem carAlgebra_exact : CStarExact.{0, 0} CARAlgebra :=
  murphy1990_theorem_6_5_2_exact_of_nuclear carAlgebra_nuclear

#print axioms compactCoefficients_exact
#print axioms carAlgebra_exact

end Papers.DixmierSpectra260926319v2.Certificate
