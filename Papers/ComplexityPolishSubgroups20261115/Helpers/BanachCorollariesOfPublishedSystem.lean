module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SaintRaymondRecursiveCompactness
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachCompactRealizationInitial

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachRealizations

open Set TopologicalSpace FractionalOrdinal SaintRaymondRealizations
open scoped ZeroAtInfty

/-- The compact realization of every Banach index from the exact published
recursive system. Compactness of its operators is proved locally. -/
theorem compactRealizations_of_publishedSystem (S : PublishedRecursiveSystem)
    (ξ : FractionalOrdinal) (hξ : IsBanachIndex ξ) : Nonempty (CompactRealization ξ) :=
  nonempty_compactRealization_of_positiveMultiplicativeFactors
    (fun b _ ↦ S.nonempty_compactFactor b) ξ hξ

/-- Fixed-target and vector-valued c₀ realizations from the same published
recursive system, with dense ranges at every positive index. -/
theorem fixedTargetRealizations_of_publishedSystem (S : PublishedRecursiveSystem)
    (ξ : FractionalOrdinal) (hξ : IsBanachIndex ξ) :
    (∀ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [CompleteSpace Y] [SeparableSpace Y],
      (¬ FiniteDimensional ℝ Y) →
      ∃ V : CompactRangeOperator Y, V.HasIndex ξ ∧
        (whole CountableOrdinal.zero < ξ → DenseRange V.operator)) ∧
    (∀ (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [CompleteSpace Z] [SeparableSpace Z] [Nontrivial Z],
      ∃ V : CompactRangeOperator C₀(ℕ, Z), V.HasIndex ξ ∧
        (whole CountableOrdinal.zero < ξ → DenseRange V.operator)) := by
  obtain ⟨W⟩ := compactRealizations_of_publishedSystem S ξ hξ
  exact ⟨fun Y _ _ _ _ hY ↦ exists_fixedTarget_of_compactRealization W Y hY,
    fun Z _ _ _ _ _ ↦ exists_c0Target_of_compactRealization W Z⟩

end Papers.ComplexityPolishSubgroups20261115.BanachRealizations
