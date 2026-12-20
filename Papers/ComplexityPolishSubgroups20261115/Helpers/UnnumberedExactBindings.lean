module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRankFractionalRounding
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachFixedTargetTransfer
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachC0ExplicitInjection
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Function Topology TopologicalSpace BorelHierarchy FractionalOrdinal BanachRealizations
open scoped Ordinal ZeroAtInfty

section Solecki

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Source monotonicity gives continuity of the inclusion between actual canonical stages. -/
theorem soleckiStage_source_inclusion_continuous {H K : PolishSubgroup G}
    (hHK : H.subgroup ≤ K.subgroup) (a : CountableOrdinal) :
    @Continuous (soleckiStage H a).subgroup (soleckiStage K a).subgroup
      (soleckiStage H a).topology (soleckiStage K a).topology
      (Subgroup.inclusion (soleckiStage_mono_source hHK a)) :=
  PolishSubgroup.continuous_subgroup_inclusion (soleckiStage_mono_source hHK a)

/-- Rank zero is equivalent to closedness of the original carrier. -/
theorem soleckiRank_zero_iff_isClosed (H : PolishSubgroup G) :
    soleckiRank H = 0 ↔ IsClosed (H.subgroup : Set G) := by
  constructor
  · intro h
    obtain ⟨a, ha, hStage⟩ := exists_soleckiRank_stage_eq H
    have haz : a = CountableOrdinal.zero := Subtype.ext (ha.trans h)
    subst a
    have hCarrier := congrArg PolishSubgroup.subgroup hStage
    unfold CountableOrdinal.zero at hCarrier
    rw [soleckiStage_zero_subgroup] at hCarrier
    rw [← hCarrier]
    exact H.subgroup.isClosed_topologicalClosure
  · intro h
    have hStage : soleckiStage H CountableOrdinal.zero = H := by
      apply PolishSubgroup.eq_of_subgroup_eq
      unfold CountableOrdinal.zero
      rw [soleckiStage_zero_subgroup]
      apply SetLike.coe_injective
      rw [Subgroup.topologicalClosure_coe, h.closure_eq]
    exact le_antisymm (soleckiRank_le_of_stage_eq H _ hStage) zero_le

end Solecki

/-- In an infinite-dimensional target the range of the stated one-dimensional
operator has the exact nonopen closed class. -/
theorem operator_line_exact_closed_class {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : ¬ FiniteDimensional ℝ Y) (y : Y) :
    let T := ContinuousLinearMap.toSpanSingleton ℝ y
    IsPi Y 1 (range T) ∧ ¬ IsSigma Y 1 (range T) := by
  let T := ContinuousLinearMap.toSpanSingleton ℝ y
  have hClosed : IsClosed (range T) := T.toLinearMap.range.closed_of_finiteDimensional
  refine ⟨(isPi_one_iff Y).mpr hClosed, ?_⟩
  intro hSigma
  let : PathConnectedSpace Y := IsTopologicalAddGroup.pathConnectedSpace
  have hAll := IsClopen.eq_univ ⟨hClosed, (isSigma_one_iff Y).mp hSigma⟩ (range_nonempty T)
  apply hY
  apply LinearMap.finiteDimensional_of_surjective T.toLinearMap
  exact LinearMap.range_eq_top.mpr (range_eq_univ.mp hAll)

/-- The literal weighted norming-family map to `c₀` preserves compactness,
injectivity and the least Borel index of the constructed nonclosed range. -/
theorem explicit_c0_compact_realization_same_index
    {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [Nontrivial Z]
    (T : E →L[ℝ] Y) (hCompact : IsCompactOperator T) (hInj : Injective T)
    (hNonclosed : ¬ IsClosed (range T)) (hBorel : MeasurableSet (range T)) :
    let : MeasurableSpace C₀(ℕ, Z) := borel _
    let : BorelSpace C₀(ℕ, Z) := ⟨rfl⟩
    ∃ (h : ℕ → StrongDual ℝ Y) (z : Z) (P : Y →L[ℝ] C₀(ℕ, Z)),
      (∀ n, ‖h n‖ ≤ 1) ∧ (∀ x, IsLUB (range (fun n ↦ ‖h n x‖)) ‖x‖) ∧ ‖z‖ = 1 ∧
      (∀ x n, P x n = (((2 : ℝ) ^ (n + 1))⁻¹ * h n x) • z) ∧
      IsCompactOperator (P.comp T) ∧ Injective (P.comp T) ∧
      ∃ hImage : MeasurableSet (range (P.comp T)),
        borelIndex C₀(ℕ, Z) (range (P.comp T)) hImage = borelIndex Y (range T) hBorel := by
  let : MeasurableSpace C₀(ℕ, Z) := borel _
  let : BorelSpace C₀(ℕ, Z) := ⟨rfl⟩
  obtain ⟨h, z, P, hh, hNorming, hz, hInjective, _, hFormula⟩ :=
    exists_explicitC0Injection (E := Y) (Z := Z)
  exact ⟨h, z, P, hh, hNorming, hz, hFormula, hCompact.clm_comp P, hInjective.comp hInj,
    borelIndex_comp_of_compactOperator T hCompact P hInjective hNonclosed hBorel⟩

end Papers.ComplexityPolishSubgroups20261115
