module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiCharacterization

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Theorem 5.4. The Solecki stage is the least subgroup containing `H` in the cumulative
class at its index and in the corresponding ambient multiplicative class. -/
-- @node: thm:theorem-characterize-solecki
theorem theorem_characterize_solecki (H : PolishSubgroup G) (a : CountableOrdinal) :
    IsLeast {L : Subgroup G | H.subgroup ≤ L ∧ FractionalOrdinal.Cumulative G
      (FractionalOrdinal.whole a) (L : Set G)} (soleckiStage H a).subgroup ∧
    IsLeast {L : Subgroup G | H.subgroup ≤ L ∧ BorelHierarchy.IsPi G (1 + a.val + 1) (L : Set G)}
      (soleckiStage H a).subgroup :=
  soleckiStage_isLeast_cumulative_and_pi H a

/-- Increasing the generating subgroup increases the carrier of every Solecki stage. -/
theorem soleckiStage_mono_source {H K : PolishSubgroup G} (hHK : H.subgroup ≤ K.subgroup)
    (a : CountableOrdinal) : (soleckiStage H a).subgroup ≤ (soleckiStage K a).subgroup := by
  have hK := (theorem_characterize_solecki K a).2.1
  exact (theorem_characterize_solecki H a).2.2 ⟨hHK.trans hK.1, hK.2⟩

end Papers.ComplexityPolishSubgroups20261115
