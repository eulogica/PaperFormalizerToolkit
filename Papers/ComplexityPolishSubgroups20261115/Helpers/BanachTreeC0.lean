module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTree
public import Mathlib.Order.Filter.Cofinite

/-!
# Discrete c0 semantics and finite-fiber norm control

These lemmas use Mathlib's actual C0 sup norm. Finite crossing fibers are a proved
input from BanachTreeCofinal, not an extra property imposed on the source tree.
No completeness or separability assertion about the tree spaces is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology
open scoped ZeroAtInfty

/-- On a discrete set the actual C0 condition is exactly cofinite convergence to zero. -/
theorem hasC0Representative_iff_tendsto_cofinite {I V : Type*}
    [TopologicalSpace V] [Zero V] (f : I → V) :
    HasC0Representative f ↔ Tendsto f cofinite (𝓝 0) := by
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  constructor
  · rintro ⟨g, hg⟩
    have h := zero_at_infty g
    have heq : (fun i ↦ g i) = f := funext hg
    change Tendsto (fun i ↦ g i) (cocompact I) (𝓝 0) at h
    rw [heq, Filter.cocompact_eq_cofinite] at h
    exact h
  · intro hf
    let g : DiscreteC0 I V :=
      { toFun := f
        continuous_toFun := continuous_of_discreteTopology
        zero_at_infty' := by simpa only [Filter.cocompact_eq_cofinite] using hf }
    exact ⟨g, fun _ ↦ rfl⟩

/-- Sup-norm evaluation on the actual discrete C0 space is continuous. -/
theorem continuous_discreteC0_eval {I V : Type*} [NormedAddCommGroup V] (i : I) :
    Continuous (fun f : DiscreteC0 I V ↦ f i) := by
  let : TopologicalSpace I := ⊥
  exact (continuous_apply i).comp
    (BoundedContinuousFunction.continuous_coe.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous)

/-- Injective restriction preserves c0, including its actual vanishing semantics. -/
theorem hasC0Representative_restrict {I E V : Type*} [TopologicalSpace V] [Zero V]
    {g : I → V} (hg : HasC0Representative g) (e : E → I) (he : Function.Injective e) :
    HasC0Representative (fun j ↦ g (e j)) := by
  apply (hasC0Representative_iff_tendsto_cofinite _).2
  exact ((hasC0Representative_iff_tendsto_cofinite g).1 hg).comp he.tendsto_cofinite

/-- Norm domination along finite fibers preserves the genuine c0 condition. -/
theorem hasC0Representative_of_norm_le_finite_fibers {I E V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] {g : I → V}
    (hg : HasC0Representative g) (p : E → I)
    (hp : ∀ i, Set.Finite (p ⁻¹' {i})) (f : E → W)
    (hfg : ∀ j, ‖f j‖ ≤ ‖g (p j)‖) : HasC0Representative f := by
  apply (hasC0Representative_iff_tendsto_cofinite f).2
  have hgp := ((hasC0Representative_iff_tendsto_cofinite g).1 hg).comp
    (Filter.Tendsto.cofinite_of_finite_preimage_singleton hp)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have he := Metric.tendsto_nhds.1 hgp ε hε
  filter_upwards [he] with j hj
  have hj' : ‖g (p j)‖ < ε := by simpa only [Function.comp_def, dist_zero_right] using hj
  simpa only [dist_zero_right] using (hfg j).trans_lt hj'

/-- The same pointwise comparison gives the exact corresponding sup-norm bound. -/
theorem norm_c0Representative_le_of_norm_le {I E V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] {g : I → V} {f : E → W}
    (hg : HasC0Representative g) (hf : HasC0Representative f) (p : E → I)
    (hfg : ∀ j, ‖f j‖ ≤ ‖g (p j)‖) :
    ‖c0Representative hf‖ ≤ ‖c0Representative hg‖ := by
  let : TopologicalSpace I := ⊥
  let : TopologicalSpace E := ⊥
  apply (BoundedContinuousFunction.norm_le
    (f := (c0Representative hf).toBCF) (norm_nonneg (c0Representative hg))).2
  intro j
  change ‖c0Representative hf j‖ ≤ ‖c0Representative hg‖
  rw [c0Representative_apply]
  exact (hfg j).trans (by
    simpa only [c0Representative_apply] using norm_discreteC0_apply_le (c0Representative hg) (p j))

end Papers.ComplexityPolishSubgroups20261115.BanachTree
