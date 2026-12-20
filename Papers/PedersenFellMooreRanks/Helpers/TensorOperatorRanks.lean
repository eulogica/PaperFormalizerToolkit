module
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Finite operator-range dimensions under Hilbert tensor products
-/

@[expose] public section

universe u v
namespace Papers.PedersenFellMooreRanks
open scoped TensorProduct

/-- For [a continuous linear operator on one complex inner product space](hyp:S) and
[a continuous linear operator on another](hyp:T), [the range dimension of their tensor
product equals the product of their range dimensions](goal), with the natural-number
dimension convention that an infinite-dimensional space has dimension zero. -/
lemma finrank_range_tensorMap {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : E →L[ℂ] E) (T : F →L[ℂ] F) :
    Module.finrank ℂ (LinearMap.range (TensorProduct.map S.toLinearMap T.toLinearMap)) =
      Module.finrank ℂ (LinearMap.range S.toLinearMap) *
        Module.finrank ℂ (LinearMap.range T.toLinearMap) := by
  rw [TensorProduct.range_map, ← TensorProduct.range_mapIncl]
  have hinj : Function.Injective
      (TensorProduct.mapIncl (LinearMap.range S.toLinearMap) (LinearMap.range T.toLinearMap)) :=
    (TensorProduct.mapIsometry (LinearMap.range S.toLinearMap).subtypeₗᵢ
      (LinearMap.range T.toLinearMap).subtypeₗᵢ).injective
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_tensorProduct]

/-- For [a continuous linear operator on a finite-dimensional complex normed space](hyp:S),
[extending the operator to the completion preserves its range dimension](goal). -/
lemma finrank_range_completion {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (S : E →L[ℂ] E) :
    Module.finrank ℂ (LinearMap.range S.completion.toLinearMap) =
      Module.finrank ℂ (LinearMap.range S.toLinearMap) := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let e : UniformSpace.Completion E ≃ᵤ E :=
    UniformSpace.Completion.UniformCompletion.completeEquivSelf
  have he (x : E) : e (x : UniformSpace.Completion E) = x := by
    change (UniformSpace.Completion.cPkg).compare AbstractCompletion.ofComplete
      ((UniformSpace.Completion.cPkg).coe x) = _
    rw [AbstractCompletion.compare_coe]
    rfl
  let f : E →ₗ[ℂ] UniformSpace.Completion E :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
  have hsurj : Function.Surjective f := by
    intro x
    refine ⟨e x, ?_⟩
    apply e.injective
    simpa [f, UniformSpace.Completion.coe_toComplₗᵢ] using he (e x)
  let j : E ≃ₗ[ℂ] UniformSpace.Completion E := LinearEquiv.ofBijective f
    ⟨(UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).injective, hsurj⟩
  have hrange : LinearMap.range S.completion.toLinearMap =
      (LinearMap.range S.toLinearMap).map j.toLinearMap := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := j.surjective y
      refine ⟨S x, ⟨x, rfl⟩, ?_⟩
      change ((S x : E) : UniformSpace.Completion E) = S.completion (x : UniformSpace.Completion E)
      exact (ContinuousLinearMap.completion_apply_coe S x).symm
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
      refine ⟨j y, ?_⟩
      change S.completion (y : UniformSpace.Completion E) = ((S y : E) : UniformSpace.Completion E)
      exact ContinuousLinearMap.completion_apply_coe S y
  rw [hrange, j.finrank_map_eq]

/-- For [a continuous linear operator on one finite-dimensional complex inner product
space](hyp:S) and [a continuous linear operator on another](hyp:T), [the range dimension
of their completed tensor product equals the product of their range dimensions](goal). -/
lemma finrank_range_completedTensorMap {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (S : E →L[ℂ] E) (T : F →L[ℂ] F) :
    Module.finrank ℂ (LinearMap.range (TensorProduct.mapL S T).completion.toLinearMap) =
      Module.finrank ℂ (LinearMap.range S.toLinearMap) *
        Module.finrank ℂ (LinearMap.range T.toLinearMap) := by
  rw [finrank_range_completion, TensorProduct.toLinearMap_mapL]
  exact finrank_range_tensorMap S T

end Papers.PedersenFellMooreRanks
