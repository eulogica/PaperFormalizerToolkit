module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRelativeStabilization
public import Papers.ComplexityPolishSubgroups20261115.TTheoremCharacterizeSolecki
public import Papers.ComplexityPolishSubgroups20261115.TTheoremPolishableComplexity

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order BorelHierarchy FractionalOrdinal CosetComplexity
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Integral bounds on the least fractional index are exactly the bounds
on the Solecki rank. The statement includes open subgroups. -/
theorem cosetBorelIndex_le_whole_iff_soleckiRank_le (H : PolishSubgroup G) (a : CountableOrdinal) :
    cosetBorelIndex H ≤ whole a ↔ soleckiRank H ≤ a.val := by
  have hCum := ((theorem_polishable_complexity H).2.2.2 (whole a)).2
  have hLeast := (theorem_characterize_solecki H a).1
  rw [← hCum]
  constructor
  · intro h
    have hEq := PolishSubgroup.eq_of_subgroup_eq _ _ (le_antisymm
      (hLeast.2 (show H.subgroup ∈ _ from ⟨le_rfl, h⟩)) (soleckiStage_contains H a))
    exact soleckiRank_le_of_stage_eq H a hEq
  · intro h
    obtain ⟨b, hb, hStage⟩ := exists_soleckiRank_stage_eq H
    have hba : b.val ≤ a.val := by simpa only [hb] using h
    have hEq := soleckiStage_eq_source_of_le_of_eq H b a hba
      (congrArg PolishSubgroup.subgroup hStage)
    have hMem := hLeast.1.2
    rwa [hEq] at hMem

/-- The rank is the least countable ordinal whose whole index bounds
the Borel index, as in the paragraph after Theorem 6.8. -/
theorem soleckiRank_isLeast_integral_bound (H : PolishSubgroup G) :
    ∃ a : CountableOrdinal, a.val = soleckiRank H ∧
      IsLeast {b : CountableOrdinal | cosetBorelIndex H ≤ whole b} a := by
  obtain ⟨a, ha, _⟩ := exists_soleckiRank_stage_eq H
  refine ⟨a, ha, (cosetBorelIndex_le_whole_iff_soleckiRank_le H a).2 ha.ge, ?_⟩
  intro b hb
  change a.val ≤ b.val
  rw [ha]
  exact (cosetBorelIndex_le_whole_iff_soleckiRank_le H b).1 hb

end Papers.ComplexityPolishSubgroups20261115
