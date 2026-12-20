module

public import Papers.ComplexityPolishSubgroups20261115.TCorCosetBijection
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BorelSubgroupMultiplicative
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRelativeStabilization
public import Papers.ComplexityPolishSubgroups20261115.TTheoremCharacterizeSolecki

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set BorelHierarchy CosetComplexity
open scoped Ordinal

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H]

private theorem soleckiRank_le_of_coset_reduction (N : PolishSubgroup G) (M : PolishSubgroup H)
    (f : G → H) (hf : @Measurable G H (borel G) (borel H) f)
    (hRed : ∀ x y, (x, y) ∈ relation N.subgroup ↔ (f x, f y) ∈ relation M.subgroup) :
    soleckiRank N ≤ soleckiRank M := by
  obtain ⟨ρ, hρ, hStage⟩ := exists_soleckiRank_stage_eq M
  have hM := (theorem_characterize_solecki M ρ).2.1.2
  rw [hStage] at hM
  let α := (CountableOrdinal.one.add ρ).succ
  have hα : 1 ≤ α.val := by
    change (1 : Ordinal) ≤ 1 + ρ.val + 1
    exact le_self_add.trans le_self_add
  have hN := isPi_of_measurable_coset_reduction N.subgroup α hα (relation M.subgroup)
    ((isPi_relation_iff M.subgroup _).mpr hM) f hf hRed
  have hEq : soleckiStage N ρ = N := PolishSubgroup.eq_of_subgroup_eq _ _
    (le_antisymm ((theorem_characterize_solecki N ρ).2.2 ⟨le_rfl, hN⟩) (soleckiStage_contains N ρ))
  exact hρ ▸ soleckiRank_le_of_stage_eq N ρ hEq

/-- Corollary 7.4. A Borel injection on left cosets lowers Solecki rank in
the queried direction, and a Borel bijection on left cosets preserves rank. -/
-- @node: thm:cor-solecki-rank-borel
theorem cor_solecki_rank_borel (N : PolishSubgroup G) (M : PolishSubgroup H) (f : G → H)
    (hf : @Measurable G H (borel G) (borel H) f)
    (hRed : ∀ x y, (x, y) ∈ relation N.subgroup ↔ (f x, f y) ∈ relation M.subgroup) :
    soleckiRank N ≤ soleckiRank M ∧
      ((∀ y, ∃ x, (f x, y) ∈ relation M.subgroup) → soleckiRank N = soleckiRank M) := by
  have hLe := soleckiRank_le_of_coset_reduction N M f hf hRed
  refine ⟨hLe, fun hSurj ↦ ?_⟩
  obtain ⟨g, hg, _, _, hgRed⟩ := classwise_inverse_lift N M f hf hRed hSurj
  exact le_antisymm hLe (soleckiRank_le_of_coset_reduction M N g hg hgRed)

end Papers.ComplexityPolishSubgroups20261115
