module

public import Papers.DixmierSpectra260926319v2.Certificate.ExactnessLifting
public import Toolkit.Staging.CStarTensorNorms.ToeplitzNorm

/-!
# Exactness and the control of tensor norms

If a *-homomorphism from A to B controls the tensor norms and A is exact, then B is exact: apply the
definition to the quotient of the least C*-norm on B ⊗ D along a surjective *-homomorphism D → Q.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra TensorProduct

universe u v w

/-- If [a *-homomorphism from A to B controls the tensor norms](hyp:h) and [A is exact](hyp:hA),
then [B is exact](goal). -/
theorem CStarExact.of_controls {A : Type u} {B : Type w} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (hA : CStarExact.{u, v} A) {j : A →⋆ₙₐ[ℂ] B}
    (h : ControlsTensorNorms.{u, v, w} j) : CStarExact.{w, v} B := by
  refine (cstarExact_iff_hasBoundedLifts B).mpr fun I D Q _ _ _ i q hex ↦ ?_
  obtain ⟨K, -, hK⟩ := (cstarExact_iff_hasBoundedLifts A).mp hA I D Q i q hex
  obtain ⟨-, hq, hker⟩ := hex
  let p : RingSeminorm (B ⊗[ℂ] D) := (minimalCStarTensorNorm B D).toRingSeminorm
  have hp : IsCStarSeminorm p := (isLeast_minimalCStarTensorNorm B D).1.isCStarSeminorm
  have hT : Function.Surjective (TensorProduct.map
      ((NonUnitalStarAlgHom.id ℂ B : B →⋆ₙₐ[ℂ] B) : B →ₗ[ℂ] B) (q : D →ₗ[ℂ] Q)) :=
    LinearMap.lTensor_surjective B hq
  let s := quotientSeminorm p _ hT (map_starAlgHom_mul (NonUnitalStarAlgHom.id ℂ B) q)
  have hs : IsCStarSeminorm s := isCStarSeminorm_tensorQuotient hp i q hq hker hT
  have h1 : ∀ z, s z ≤ minimalCStarTensorNorm B Q z := by
    intro z
    rw [eq_of_isLeastCStarTensorNorm (isLeast_minimalCStarTensorNorm B Q) isLeast_leastTensorNorm]
    refine h Q s hs ⟨K, fun y ↦ ?_⟩ z
    obtain ⟨x, hx, hxy⟩ := hK y
    have h2 : TensorProduct.map (j : A →ₗ[ℂ] B)
        ((NonUnitalStarAlgHom.id ℂ Q : Q →⋆ₙₐ[ℂ] Q) : Q →ₗ[ℂ] Q) y =
        TensorProduct.map ((NonUnitalStarAlgHom.id ℂ B : B →⋆ₙₐ[ℂ] B) : B →ₗ[ℂ] B)
          (q : D →ₗ[ℂ] Q) (TensorProduct.map (j : A →ₗ[ℂ] B)
            ((NonUnitalStarAlgHom.id ℂ D : D →⋆ₙₐ[ℂ] D) : D →ₗ[ℂ] D) x) := by
      rw [← hx]
      clear hx hxy
      induction x with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a d => rfl
    rw [h2]
    refine (quotientSeminorm_apply_le hT _ _).trans ?_
    refine ((isLeast_minimalCStarTensorNorm A D).map_le (isLeast_minimalCStarTensorNorm B D) j
      (NonUnitalStarAlgHom.id ℂ D) x).trans ?_
    rwa [← eq_of_isLeastCStarTensorNorm (isLeast_minimalCStarTensorNorm A Q)
      isLeast_leastTensorNorm]
  refine ⟨2, zero_le_two, fun y ↦ ?_⟩
  rcases (apply_nonneg (minimalCStarTensorNorm B Q) y).eq_or_lt with hy | hy
  · refine ⟨0, ?_, ?_⟩
    · rw [map_zero, (minimalCStarTensorNorm B Q).eq_zero_of_map_eq_zero' y hy.symm]
    · rw [map_zero, ← hy, mul_zero]
  · obtain ⟨x, hx, hxy⟩ := exists_lt_of_quotientSeminorm_lt hT
      (map_starAlgHom_mul (NonUnitalStarAlgHom.id ℂ B) q)
      (show s y < 2 * minimalCStarTensorNorm B Q y by linarith [h1 y])
    exact ⟨x, hx, hxy.le⟩

end Papers.DixmierSpectra260926319v2.Certificate
