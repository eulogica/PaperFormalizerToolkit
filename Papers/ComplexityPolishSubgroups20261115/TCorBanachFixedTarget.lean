module

public import Papers.ComplexityPolishSubgroups20261115.TCorBanachRealizations
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachCorollariesOfPublishedSystem

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set TopologicalSpace FractionalOrdinal BanachRealizations
open scoped ZeroAtInfty

/-- Every Banach index occurs by compact injection in every prescribed
separable infinite-dimensional real Banach target, and in the literal
vector-valued c₀ targets. Positive indices can be realized densely. -/
-- @node: thm:cor-banach-fixed-target
theorem cor_banach_fixed_target (ξ : FractionalOrdinal) (hξ : IsBanachIndex ξ) :
    (∀ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [CompleteSpace Y] [SeparableSpace Y],
      (¬ FiniteDimensional ℝ Y) →
      ∃ V : CompactRangeOperator Y, V.HasIndex ξ ∧
        (whole CountableOrdinal.zero < ξ → DenseRange V.operator)) ∧
    (∀ (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [CompleteSpace Z] [SeparableSpace Z] [Nontrivial Z],
      ∃ V : CompactRangeOperator C₀(ℕ, Z), V.HasIndex ξ ∧
        (whole CountableOrdinal.zero < ξ → DenseRange V.operator)) := by
  obtain ⟨W⟩ := cor_banach_realizations ξ hξ
  exact ⟨fun Y _ _ _ _ hY ↦ exists_fixedTarget_of_compactRealization W Y hY,
    fun Z _ _ _ _ _ ↦ exists_c0Target_of_compactRealization W Z⟩

end Papers.ComplexityPolishSubgroups20261115
