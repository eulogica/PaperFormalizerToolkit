module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Complex.Basic

/-!
# Compact-open indicators as actual C0 coefficients

The real and complex indicators below are continuous functions vanishing at infinity, not
formal characteristic-function surrogates.
-/

@[expose] public section

open Set Filter Topology
open scoped ZeroAtInfty

namespace Papers.LiminaryCharacterization20261113.Helpers.ContinuousField

universe u

variable {X : Type u} [TopologicalSpace X]

/-- On [the base topological space](hyp:X), for
[a real-valued continuous function vanishing at infinity](hyp:f), its
[complexification](goal) is the same function with its values viewed as complex numbers. -/
noncomputable def complexification (f : C₀(X, ℝ)) : C₀(X, ℂ) where
  toFun x := (f x : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (map_continuous f)
  zero_at_infty' := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp (zero_at_infty f)
    simpa only [Function.comp_def, Complex.ofReal_zero] using h

/-- [The complexification of a real-valued continuous function vanishing at infinity has,
at every point, the original real value viewed as a complex number](goal). -/
theorem complexification_apply (f : C₀(X, ℝ)) (x : X) :
    complexification f x = (f x : ℂ) := rfl

/-- In [the base topological space](hyp:X), for [a subset](hyp:V) that is [compact](hyp:hcompact) and
[both closed and open](hyp:hclopen), the [real indicator](goal) is the continuous function
vanishing at infinity that equals one on the subset and zero elsewhere. -/
noncomputable def compactOpenIndicator (V : Set X) (hcompact : IsCompact V)
    (hclopen : IsClopen V) : C₀(X, ℝ) := by
  classical
  refine ⟨⟨V.indicator 1, hclopen.continuous_indicator continuous_const⟩, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [mem_cocompact.mpr ⟨V, hcompact, subset_rfl⟩] with x hx
  have hxV : x ∉ V := by simpa using hx
  simp [hxV, hε]

/-- If the subset is [compact](hyp:hcompact) and [both closed and open](hyp:hclopen),
[its real indicator equals one at points in the subset and zero at all other points](goal). -/
@[simp]
theorem compactOpenIndicator_apply (V : Set X) (hcompact : IsCompact V)
    (hclopen : IsClopen V) (x : X) [Decidable (x ∈ V)] :
    compactOpenIndicator V hcompact hclopen x = if x ∈ V then 1 else 0 := by
  by_cases hx : x ∈ V <;> simp [compactOpenIndicator, hx]

/-- In [the base topological space](hyp:X), for [a subset](hyp:V) that is [compact](hyp:hcompact) and
[both closed and open](hyp:hclopen), the [complex indicator](goal) is the continuous function
vanishing at infinity with complex value one on the subset and zero elsewhere. -/
noncomputable def compactOpenIndicatorComplex (V : Set X) (hcompact : IsCompact V)
    (hclopen : IsClopen V) : C₀(X, ℂ) := complexification (compactOpenIndicator V hcompact hclopen)

/-- If the subset is [compact](hyp:hcompact) and [both closed and open](hyp:hclopen),
[its complex indicator equals one at points in the subset and zero elsewhere](goal). -/
theorem compactOpenIndicatorComplex_apply (V : Set X) (hcompact : IsCompact V)
    (hclopen : IsClopen V) (x : X) [Decidable (x ∈ V)] :
    compactOpenIndicatorComplex V hcompact hclopen x = if x ∈ V then (1 : ℂ) else 0 := by
  rw [compactOpenIndicatorComplex, complexification_apply, compactOpenIndicator_apply]
  split_ifs <;> simp

end Papers.LiminaryCharacterization20261113.Helpers.ContinuousField
