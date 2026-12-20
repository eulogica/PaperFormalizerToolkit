module
public import Papers.PedersenFellMooreRanks.Helpers.ProductRepresentations
public import Papers.PedersenFellMooreRanks.Helpers.ProductTrivial
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The completed Hilbert tensor product with the trivial representation

The finite-dimensional tensor carrier is identified unitarily with its first factor.
The identification intertwines tensor operators with scalar operators on the trivial factor.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open scoped TensorProduct

/-- For [a complete complex inner product space](hyp:E), the [canonical linear isometric
identification of its completion with itself](goal) is obtained from [the uniform
identification of the completion with the original space](step:1). -/
noncomputable def completeHilbertEquiv (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : UniformSpace.Completion E ≃ₗᵢ[ℂ] E := by
  let e : UniformSpace.Completion E ≃ᵤ E :=
    UniformSpace.Completion.UniformCompletion.completeEquivSelf
  have he (x : E) : e (x : UniformSpace.Completion E) = x := by
    change (UniformSpace.Completion.cPkg).compare AbstractCompletion.ofComplete
      ((UniformSpace.Completion.cPkg).coe x) = _
    rw [AbstractCompletion.compare_coe]
    rfl
  have hsurj : Function.Surjective (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)) := by
    intro x
    refine ⟨e x, ?_⟩
    apply e.injective
    simpa [UniformSpace.Completion.coe_toComplₗᵢ] using he (e x)
  exact (LinearIsometryEquiv.ofSurjective (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)) hsurj).symm

/-- [The canonical identification of a complete complex inner product space's completion
with the original space sends each embedded vector back to that vector](goal). -/
@[simp] lemma completeHilbertEquiv_coe (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (x : E) :
    completeHilbertEquiv E (x : UniformSpace.Completion E) = x := by
  exact (LinearIsometryEquiv.ofSurjective _ _).symm_apply_apply x

/-- For [a finite-dimensional complex inner product space](hyp:E), the [canonical linear
isometric identification of its completed tensor product with the trivial one-dimensional
space with itself](goal) uses [completeness of the tensor product](step:1), then identifies
the trivial factor with the complex numbers and contracts the scalar factor. -/
noncomputable def tensorTrivialHilbertEquiv (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    UniformSpace.Completion (E ⊗[ℂ] ProductTrivialHilbert.{u}) ≃ₗᵢ[ℂ] E := by
  letI : CompleteSpace (E ⊗[ℂ] ProductTrivialHilbert.{u}) := FiniteDimensional.complete ℂ _
  exact (completeHilbertEquiv _).trans
    ((TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ E)
      productTrivialHilbertEquiv).trans (TensorProduct.ridIsometry ℂ E))

/-- [The identification of the completed tensor product with a trivial one-dimensional
factor sends a pure tensor to its first vector multiplied by the complex coordinate
of its second vector](goal). -/
@[simp] lemma tensorTrivialHilbertEquiv_coe_tmul (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (x : E) (y : ProductTrivialHilbert.{u}) :
    tensorTrivialHilbertEquiv E ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] ProductTrivialHilbert.{u}) :
      UniformSpace.Completion (E ⊗[ℂ] ProductTrivialHilbert.{u})) =
      productTrivialHilbertEquiv y • x := by
  simp [tensorTrivialHilbertEquiv]

/-- [Under the identification with the first factor, the completed tensor operator formed
from a linear operator and a scalar multiple of the identity on the trivial factor acts
as that scalar times the first-factor operator](goal). -/
lemma tensorTrivialHilbertEquiv_map (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (S : E →L[ℂ] E) (c : ℂ)
    (z : UniformSpace.Completion (E ⊗[ℂ] ProductTrivialHilbert.{u})) :
    tensorTrivialHilbertEquiv E ((TensorProduct.mapL S
      (c • (1 : ProductTrivialHilbert.{u} →L[ℂ] ProductTrivialHilbert.{u}))).completion z) =
      c • S (tensorTrivialHilbertEquiv E z) := by
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih z =>
    rw [ContinuousLinearMap.completion_apply_coe]
    induction z using TensorProduct.induction_on with
    | zero => rw [UniformSpace.Completion.coe_zero]; simp
    | tmul x y => simp [smul_smul]
    | add x y hx hy =>
      simp only [map_add, UniformSpace.Completion.coe_add, smul_add]
      exact congrArg₂ (· + ·) hx hy

end Papers.PedersenFellMooreRanks
