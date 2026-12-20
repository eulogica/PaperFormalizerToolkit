module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A quotient image inside the domain subspace is closed when its literal
saturation is closed in the original ambient space. -/
theorem isClosed_range_quotient_inclusion_of_closed_sum
    (Z K : Submodule ℝ B) (j : E →L[ℝ] Z)
    (hClosed : IsClosed (((Z.subtypeL.comp j).range ⊔ K : Submodule ℝ B) : Set B)) :
    IsClosed (range ((K.comap Z.subtype).mkQL.comp j)) := by
  let P := K.comap Z.subtype
  let q := P.mkQL
  let V : Submodule ℝ B := (Z.subtypeL.comp j).range ⊔ K
  have hPre : q ⁻¹' range (q.comp j) = ((↑) : Z → B) ⁻¹' (V : Set B) := by
    ext z
    constructor
    · rintro ⟨x, hx⟩
      have hq : q z = q (j x) := hx.symm
      have hdiff : z - j x ∈ P := (Submodule.Quotient.eq P).mp hq
      change (z : B) ∈ V
      apply Submodule.mem_sup.mpr
      exact ⟨j x, ⟨x, rfl⟩, (z : B) - (j x : B), hdiff, by abel⟩
    · intro hz
      change (z : B) ∈ V at hz
      obtain ⟨_, ⟨x, rfl⟩, k, hk, hEq⟩ := Submodule.mem_sup.mp hz
      have hEq' : (j x : B) + k = z := hEq
      have hdiff : z - j x ∈ P := by
        change ((z : B) - (j x : B)) ∈ K
        rw [← hEq', add_sub_cancel_left]
        exact hk
      exact ⟨x, ((Submodule.Quotient.eq P).mpr hdiff).symm⟩
  change IsClosed (range (q.comp j))
  apply (P.isQuotientMap_mkQL.isClosed_preimage).mp
  rw [hPre]
  exact hClosed.preimage continuous_subtype_val

/-- Compactness descends through the actual norm quotient. Each element of
the quotient unit ball has a representative in the ball of radius two. -/
theorem isCompactOperator_of_isCompactOperator_comp_mkQL
    (P : Submodule ℝ E) [IsClosed (P : Set E)] (U : (E ⧸ P) →L[ℝ] B)
    (hU : IsCompactOperator (U.comp P.mkQL)) : IsCompactOperator U := by
  have hU' : IsCompactOperator (U.comp P.mkQL).toLinearMap := hU
  obtain ⟨C, hC, hInside⟩ := hU'.image_closedBall_subset_compact 2
  apply (isCompactOperator_iff_image_closedBall_subset_compact U.toLinearMap zero_lt_one).mpr
  refine ⟨C, hC, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hzNorm : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  obtain ⟨x, hx, hxNorm⟩ := Submodule.Quotient.norm_mk_lt z (ε := 1) zero_lt_one
  apply hInside
  refine ⟨x, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hxNorm.le.trans (by linarith)
  · change U (P.mkQL x) = U z
    exact congrArg U hx

end Papers.ComplexityPolishSubgroups20261115
