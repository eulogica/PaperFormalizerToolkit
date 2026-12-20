module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.JamesSumDual

open Filter Set Topology TopologicalSpace
open scoped ENNReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {ι : Type*} {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)]
  [∀ i, NormedSpace ℝ (X i)]

set_option maxHeartbeats 800000 in
/-- A countable `ℓ₂` sum of separable real normed spaces is separable in its actual norm. -/
theorem separableSpace_lpTwo [Countable ι] [∀ i, SeparableSpace (X i)] : SeparableSpace (lp X 2) := by
  classical
  let d (k : Σ _ : ι, ℕ) : lp X 2 := lp.single 2 k.1 (denseSeq (X k.1) k.2)
  let L : Submodule ℝ (lp X 2) := Submodule.span ℝ (Set.range d)
  let V := L.topologicalClosure
  have hClosed : IsClosed (V : Set (lp X 2)) := L.isClosed_topologicalClosure
  have hSingle (i : ι) (x : X i) : lp.single 2 i x ∈ V := by
    let S := (lp.single 2 i) ⁻¹' (V : Set (lp X 2))
    have hS : IsClosed S := hClosed.preimage (lp.isometry_single (p := 2) i).continuous
    have hDenseSub : Set.range (denseSeq (X i)) ⊆ S := by
      rintro _ ⟨n, rfl⟩
      exact L.le_topologicalClosure
        (Submodule.subset_span (Set.mem_range_self (f := d) (⟨i, n⟩ : Σ _ : ι, ℕ)))
    exact closure_minimal hDenseSub hS (denseRange_denseSeq (X i) x)
  have hV : (V : Set (lp X 2)) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro w
    apply hClosed.mem_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) w)
    exact Filter.Eventually.of_forall fun s ↦ V.sum_mem fun i _ ↦ hSingle i (w i)
  have hSep : IsSeparable (V : Set (lp X 2)) := (Set.countable_range d).isSeparable.span.closure
  rw [hV] at hSep
  exact isSeparable_univ_iff.mp hSep

end Papers.ComplexityPolishSubgroups20261115.JamesSumDual
