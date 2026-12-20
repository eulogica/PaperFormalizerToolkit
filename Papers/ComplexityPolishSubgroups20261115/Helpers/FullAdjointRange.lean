module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.WeakLinearContinuity
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.UniformSpace.UniformEmbedding

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace

/-- A dense injective map from a Banach space into a metrizable real topological
vector space is an isomorphism if every source functional extends through the map. -/
theorem continuousLinearEquiv_of_full_adjoint_range
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [AddCommGroup X] [Module ℝ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℝ X] [MetrizableSpace X]
    (r : E →L[ℝ] X) (hr : Function.Injective r) (hDense : DenseRange r)
    (hFull : ∀ φ : StrongDual ℝ E, ∃ ψ : StrongDual ℝ X, ∀ x, ψ (r x) = φ x) :
    ∃ e : E ≃L[ℝ] X, ∀ x, e x = r x := by
  let e : E ≃ₗ[ℝ] LinearMap.range r.toLinearMap := LinearEquiv.ofInjective r.toLinearMap hr
  have he (x : E) : (e x : X) = r x := rfl
  have heInv (y : LinearMap.range r.toLinearMap) : r (e.symm y) = (y : X) :=
    (he (e.symm y)).symm.trans (congrArg Subtype.val (e.apply_symm_apply y))
  have hInv : Continuous e.symm := by
    let : MetrizableSpace (LinearMap.range r.toLinearMap) := MetrizableSpace.subtype _
    apply linear_continuous_of_continuous_dual_compositions e.symm.toLinearMap
    intro φ
    obtain ⟨ψ, hψ⟩ := hFull φ
    have hEq : (fun y : LinearMap.range r.toLinearMap ↦ φ (e.symm y)) =
        ψ ∘ Subtype.val := by
      funext y
      exact (hψ (e.symm y)).symm.trans (congrArg ψ (heInv y))
    change Continuous (fun y : LinearMap.range r.toLinearMap ↦ φ (e.symm y))
    rw [hEq]
    exact ψ.continuous.comp continuous_subtype_val
  have hE : Continuous e := r.continuous.subtype_mk _
  let homeo : E ≃ₜ LinearMap.range r.toLinearMap := ⟨e.toEquiv, hE, hInv⟩
  have hEmb : IsEmbedding r := by
    exact IsEmbedding.subtypeVal.comp homeo.isEmbedding
  have hUni : IsUniformInducing r :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := r.toLinearMap.toAddMonoidHom) hEmb.isInducing
  have hClosed : IsClosed (range r) := hUni.isComplete_range.isClosed
  have hSurj : Function.Surjective r := range_eq_univ.mp (hClosed.closure_eq.symm.trans hDense.closure_range)
  let iso : E ≃ₗ[ℝ] X := LinearEquiv.ofBijective r.toLinearMap ⟨hr, hSurj⟩
  have hIso (y : X) : iso.symm y = e.symm ⟨y, hSurj y⟩ := by
    apply hr
    exact (iso.apply_symm_apply y).trans (heInv ⟨y, hSurj y⟩).symm
  have hIsoInv : Continuous iso.symm :=
    (hInv.comp (continuous_id.subtype_mk (fun y ↦ hSurj y))).congr (fun y ↦ (hIso y).symm)
  exact ⟨⟨iso, r.continuous, hIsoInv⟩, fun _ ↦ rfl⟩

end Papers.ComplexityPolishSubgroups20261115
