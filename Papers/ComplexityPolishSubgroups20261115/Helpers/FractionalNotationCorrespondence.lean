module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.CumulativeMonotonicity
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRealizationIndices

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal

open Set Order
open scoped Ordinal

/-- The manuscript's `ω₁[1/2]`, inside the refined fractional scale. -/
def halfScale : Set FractionalOrdinal :=
  {ξ | ∃ a : CountableOrdinal, ξ = whole a ∨ ξ = half a}

theorem mem_halfScale_iff_tag (ξ : FractionalOrdinal) :
    ξ ∈ halfScale ↔ tag ξ = 0 ∨ tag ξ = 2 := by
  constructor
  · rintro ⟨a, rfl | rfl⟩
    · exact Or.inl (tag_whole a)
    · exact Or.inr (tag_half a)
  · rintro (h | h)
    · exact ⟨base ξ, Or.inl (eq_whole_of_tag_zero h)⟩
    · exact ⟨base ξ, Or.inr (eq_half_of_tag_two h)⟩

theorem isDeltaIndex_iff_avoids_successor_upper (ξ : FractionalOrdinal) :
    IsDeltaIndex ξ ↔ ¬ ∃ σ : CountableOrdinal,
      (∃ β : Ordinal.{0}, σ.val = β + 1) ∧ ξ = upper σ := by
  constructor
  · intro h
    rintro ⟨σ, hσ, rfl⟩
    exact h ⟨tag_upper σ, by simpa only [HasSuccessorBase, base_upper] using hσ⟩
  · intro h
    rintro ⟨hTag, hBase⟩
    exact h ⟨base ξ, hBase, eq_upper_of_tag_three hTag⟩

theorem realizationIndexZ_eq_halfScale_union :
    realizationIndexZ = halfScale ∪ {ξ | ∃ a : CountableOrdinal,
      (a.val = 0 ∨ IsSuccLimit a.val) ∧ ξ = upper a} := rfl

theorem realizationIndexB_eq_removing_positive_limit_whole :
    realizationIndexB = {ξ | IsDeltaIndex ξ} \ {ξ | ∃ a : CountableOrdinal,
      0 < a.val ∧ IsSuccLimit a.val ∧ ξ = whole a} := by
  have h : {ξ | ∃ a : CountableOrdinal, IsSuccLimit a.val ∧ ξ = whole a} =
      {ξ | ∃ a : CountableOrdinal, 0 < a.val ∧ IsSuccLimit a.val ∧ ξ = whole a} := by
    ext ξ
    constructor
    · rintro ⟨a, hLimit, hWhole⟩
      exact ⟨a, hLimit.pos, hLimit, hWhole⟩
    · rintro ⟨a, _, hLimit, hWhole⟩
      exact ⟨a, hLimit, hWhole⟩
  unfold realizationIndexB
  rw [h]

#print axioms mem_halfScale_iff_tag
#print axioms isDeltaIndex_iff_avoids_successor_upper
#print axioms realizationIndexZ_eq_halfScale_union
#print axioms realizationIndexB_eq_removing_positive_limit_whole

end Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal
