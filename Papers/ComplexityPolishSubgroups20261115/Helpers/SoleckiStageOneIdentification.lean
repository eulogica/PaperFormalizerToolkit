module

public import Papers.ComplexityPolishSubgroups20261115.TTheoremCharacterizeSolecki
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceSoleckiSuccessorCriterion

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set BorelHierarchy
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The first-stage formula and stage one of the actual tower give equal
Polish-subgroup data. Both carriers have the same least multiplicative property. -/
theorem soleckiStage_one_eq_first (H : PolishSubgroup G) :
    soleckiStage H CountableOrdinal.one = soleckiFirstPolishSubgroup H := by
  have hLevel : (1 : Ordinal.{0}) + CountableOrdinal.one.val + 1 = 3 := by
    rw [show CountableOrdinal.one.val = (1 : Ordinal.{0}) from rfl]
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      (congrArg (fun n : ℕ ↦ (n : Ordinal.{0})) (show (1 : ℕ) + 1 + 1 = 3 by decide))
  have hLeast := (theorem_characterize_solecki H CountableOrdinal.one).2
  apply PolishSubgroup.eq_of_subgroup_eq
  apply le_antisymm
  · apply hLeast.2
    exact ⟨soleckiFirstPolishSubgroup_contains H,
      by simpa only [hLevel] using soleckiFirstPolishSubgroup_isPi3 H⟩
  · exact soleckiFirstPolishSubgroup_le_of_isPi_three H _ hLeast.1.1
      (by simpa only [hLevel] using hLeast.1.2)

end Papers.ComplexityPolishSubgroups20261115
