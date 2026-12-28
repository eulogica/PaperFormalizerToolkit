module

public import Papers.LiminaryCharacterization20261113.Helpers.CitedSources
public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryCorners

/-!
# Strictly positive elements of separable C*-algebras

B. Blackadar, *Operator Algebras* (2006), Proposition II.4.2.4 and the paragraph after it, printed
p. 81: a separable C*-algebra has a positive element `h` with `hAh` dense. This is proved in
`Helpers.HereditaryCorners` as `blackadar_separable_dense_sandwich_exists`. This module converts it
to the closed hereditary-algebra predicate used in the paper.
-/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- If [h is positive and the products h x h, as x ranges over A, are dense in
A](hyp:hh), then [h is strictly positive: it is positive and its closed hereditary
algebra is all of A](goal). -/
theorem blackadar_dense_sandwich_to_representationWeightsStrictPositive
    {h : A} (hh : Positive h ∧
      closure (Set.range fun x : A ↦ h * x * h) = Set.univ) :
    RepresentationWeightsStrictPositive h := by
  change Positive h ∧ hereditaryAlgebra h = ⊤
  refine ⟨hh.1, ?_⟩
  apply top_unique
  intro x _
  have hsubset : closure (Set.range fun y : A ↦ h * y * h) ⊆
      (hereditaryAlgebra h : Set A) := by
    apply closure_minimal
    · rintro z ⟨y, rfl⟩
      exact NonUnitalStarSubalgebra.le_topologicalClosure _
        (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨y, rfl⟩)
    · exact NonUnitalStarSubalgebra.isClosed_topologicalClosure _
  have hx : x ∈ closure (Set.range fun y : A ↦ h * y * h) := by
    rw [hh.2]
    exact Set.mem_univ x
  exact hsubset hx

/-- If [A is separable](hyp:hSep), then [A contains a positive element whose
closed hereditary algebra is all of A](goal). -/
theorem blackadar_separable_strictly_positive_exists (hSep : Separability A) :
    ∃ h : A, RepresentationWeightsStrictPositive h := by
  obtain ⟨h, hh⟩ := blackadar_separable_dense_sandwich_exists hSep
  exact ⟨h, blackadar_dense_sandwich_to_representationWeightsStrictPositive hh⟩

end Papers.LiminaryCharacterization20261113



