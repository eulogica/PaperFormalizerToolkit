module

public import Papers.DixmierSpectra260926319v2.Certificate.SpatialTensorExactness
public import Toolkit.Staging.CStarTensorNorms.Exactness

/-!
# Exactness as a lifting property of algebraic tensors

Let 0 → I → D → Q → 0 be an exact sequence of C*-algebras. The sequence of the least tensor products
with A is exact if and only if the algebraic tensors in A ⊗ Q lift to A ⊗ D with a uniform bound on
the least norms. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra TensorProduct

universe u v

variable (A : Type u) [NonUnitalCStarAlgebra A] {I D Q : Type v} [NonUnitalCStarAlgebra I]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra Q]

/-- The algebraic tensors in A ⊗ Q lift to A ⊗ D with a uniform bound on the least norms. -/
def HasBoundedLifts (q : D →⋆ₙₐ[ℂ] Q) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ y : A ⊗[ℂ] Q, ∃ x : A ⊗[ℂ] D,
    LinearMap.lTensor A (q : D →ₗ[ℂ] Q) x = y ∧
      minimalCStarTensorNorm A D x ≤ K * minimalCStarTensorNorm A Q y

/-- The least tensor products with A preserve an exact sequence if and only if the algebraic tensors
have lifts with a uniform bound on the norm. -/
theorem minimalCStarTensorMap_shortExact_iff {i : I →⋆ₙₐ[ℂ] D} {q : D →⋆ₙₐ[ℂ] Q}
    (h : CStarShortExactPair i q) :
    CStarShortExactPair (minimalCStarTensorMap (NonUnitalStarAlgHom.id ℂ A) i)
      (minimalCStarTensorMap (NonUnitalStarAlgHom.id ℂ A) q) ↔ HasBoundedLifts A q := by
  obtain ⟨hi, hq, hexact⟩ := h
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
  have hex' := lTensor_exact A hex hq
  have hj : ∀ x, ‖j x‖ = ‖x‖ := h₁.map_eq h₂ Function.injective_id hi
  constructor
  · rintro ⟨-, hsurj, hker⟩
    exact exists_bounded_lift_of_completion (j := j) (q := r) hj (LinearMap.lTensor_surjective A hq)
      (fun x ↦ (hex' _).mpr ⟨x, rfl⟩) hsurj fun x hx ↦ (hker x).mp hx
  · rintro ⟨K, -, hK⟩
    exact completion_shortExact_of_bounded_lift (j := j) (q := r) (K := K) hj hK hex'

/-- A C*-algebra is exact if and only if algebraic tensors lift along each surjective *-homomorphism
with a uniform bound on the norm. -/
theorem cstarExact_iff_hasBoundedLifts :
    CStarExact.{u, v} A ↔ ∀ (I D Q : Type v) [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra D]
      [NonUnitalCStarAlgebra Q] (i : I →⋆ₙₐ[ℂ] D) (q : D →⋆ₙₐ[ℂ] Q),
      CStarShortExactPair i q → HasBoundedLifts A q := by
  refine ⟨fun h I D Q _ _ _ i q hiq ↦ ?_, fun h I D Q _ _ _ i q hiq ↦ ?_⟩
  · exact (minimalCStarTensorMap_shortExact_iff A hiq).mp (h I D Q i q hiq)
  · exact (minimalCStarTensorMap_shortExact_iff A hiq).mpr (h I D Q i q hiq)

end Papers.DixmierSpectra260926319v2.Certificate
