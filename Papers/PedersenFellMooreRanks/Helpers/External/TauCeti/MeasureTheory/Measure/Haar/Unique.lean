/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Finite Haar measures are bi-invariant (extracted subsection)

Adapted from TauCeti commit a6027b1d24fcb935c53bd5b50d11b40991cda418.
This paper-owned port retains the declarations needed by the SU(2) proof.
Module imports are rewritten for PaperFormalizerToolkit; the Lean 4.33.0 pin is retained.
-/

public section

open MeasureTheory MeasureTheory.Measure

namespace MeasureTheory.Measure

section FiniteHaar

open Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- If [a left-invariant measure has the same total mass as a finite Haar measure](hyp:h)
on a locally compact group, [the two measures coincide](goal). -/
@[to_additive /-- A left-invariant measure with the same total mass as a finite additive Haar
measure on a locally compact additive group coincides with it. -/]
theorem isMulLeftInvariant_eq_of_measure_univ_eq (μ' μ : Measure G)
    [μ'.IsMulLeftInvariant] [μ.IsHaarMeasure] [IsFiniteMeasure μ] (h : μ' univ = μ univ) :
    μ' = μ := by
  have : CompactSpace G := by
    by_contra H
    rw [not_compactSpace_iff] at H
    exact measure_ne_top μ univ (measure_univ_of_isMulLeftInvariant μ)
  have : IsFiniteMeasure μ' := ⟨h ▸ measure_lt_top μ univ⟩
  obtain ⟨c, rfl⟩ : ∃ c : NNReal, μ' = c • μ :=
    ⟨_, isMulInvariant_eq_smul_of_compactSpace μ' μ⟩
  have hc : (c : ENNReal) * μ univ = 1 * μ univ := by simpa using h
  rw [ENNReal.mul_left_inj (NeZero.ne _) (measure_ne_top _ _), ENNReal.coe_eq_one] at hc
  rw [hc, one_smul]

/-- [Every finite Haar measure on a locally compact group is invariant under right
multiplication](goal). -/
@[to_additive /-- Every finite additive Haar measure on a locally compact additive group is
right-invariant. -/]
theorem isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (μ : Measure G)
    [μ.IsHaarMeasure] [IsFiniteMeasure μ] : μ.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have : (map (· * g) μ).IsHaarMeasure := isHaarMeasure_map_mul_right μ g
    refine isMulLeftInvariant_eq_of_measure_univ_eq _ _ ?_
    rw [map_apply (measurable_mul_const g) .univ, preimage_univ]

/-- [Every finite Haar measure on a locally compact group is invariant under inversion](goal). -/
@[to_additive /-- Every finite additive Haar measure on a locally compact additive group is
invariant under negation. -/]
theorem isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure (μ : Measure G)
    [μ.IsHaarMeasure] [IsFiniteMeasure μ] : μ.IsInvInvariant := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  exact ⟨isMulLeftInvariant_eq_of_measure_univ_eq _ _ <| by simp [inv_apply]⟩

end FiniteHaar


end MeasureTheory.Measure
