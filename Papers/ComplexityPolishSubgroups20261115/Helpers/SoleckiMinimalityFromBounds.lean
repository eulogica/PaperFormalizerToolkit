module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiVaughtInduction

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The full countable Vaught openness induction reduces to the geometric closed-set
transfer at every actual successor of the tower. -/
theorem soleckiStageVaughtOpen_of_successorClosed (H : PolishSubgroup G)
    (hClosed : ∀ a : CountableOrdinal, SoleckiSuccessorVaughtClosed H a)
    (a : CountableOrdinal) : SoleckiStageVaughtOpen H a :=
  (@Ordinal.limitRecOn (fun α ↦ ∀ h : α < ω₁, SoleckiStageVaughtOpen H ⟨α, h⟩) a.val
    (fun _ ↦ soleckiStageVaughtOpen_zero H)
    (fun β ih hβ ↦
      let b : CountableOrdinal := ⟨β, (lt_add_one β).trans hβ⟩
      soleckiStageVaughtOpen_succ H b (ih b.property) (hClosed b))
    (fun l hl ih h ↦ soleckiStageVaughtOpen_limit H ⟨l, h⟩ hl
      (fun b hb ↦ ih b.val hb b.property))) a.property

/-- The manuscript's least ambient Pi-class subgroup assertion follows from
Vaught openness and the displayed upper membership of the actual stage. -/
theorem soleckiStage_isLeast_pi_of_bounds (H : PolishSubgroup G) (a : CountableOrdinal)
    (hOpen : SoleckiStageVaughtOpen H a)
    (hUpper : BorelHierarchy.IsPi G (1 + a.val + 1) ((soleckiStage H a).subgroup : Set G)) :
    IsLeast {L : Subgroup G | H.subgroup ≤ L ∧ BorelHierarchy.IsPi G (1 + a.val + 1) (L : Set G)}
      (soleckiStage H a).subgroup :=
  ⟨⟨soleckiStage_contains H a, hUpper⟩, fun L hL ↦
    soleckiStage_le_of_vaughtOpen H a hOpen L hL.1 hL.2⟩

/-- The two formulations of the manuscript's minimality theorem follow simultaneously
from actual Vaught openness and membership in the specified cumulative class. -/
theorem soleckiStage_isLeast_cumulative_and_pi_of_bounds (H : PolishSubgroup G)
    (a : CountableOrdinal) (hOpen : SoleckiStageVaughtOpen H a)
    (hUpper : FractionalOrdinal.Cumulative G (FractionalOrdinal.whole a)
      ((soleckiStage H a).subgroup : Set G)) :
    IsLeast {L : Subgroup G | H.subgroup ≤ L ∧ FractionalOrdinal.Cumulative G
      (FractionalOrdinal.whole a) (L : Set G)} (soleckiStage H a).subgroup ∧
    IsLeast {L : Subgroup G | H.subgroup ≤ L ∧ BorelHierarchy.IsPi G (1 + a.val + 1) (L : Set G)}
      (soleckiStage H a).subgroup := by
  let : PseudoMetricSpace G := TopologicalSpace.pseudoMetrizableSpacePseudoMetric G
  have hPi (A : Set G) (hA : FractionalOrdinal.Cumulative G (FractionalOrdinal.whole a) A) :
      BorelHierarchy.IsPi G (1 + a.val + 1) A := by
    by_cases hSucc : ∃ b : Ordinal.{0}, a.val = b + 1
    · exact (FractionalOrdinal.cumulative_whole_of_successor G a hSucc A).mp hA
    · have hSharp := (FractionalOrdinal.cumulative_whole_of_not_successor G a hSucc A).mp hA
      exact hSharp.mono (zero_lt_one.trans_le le_self_add) (lt_add_one _).le
  have hLeast := soleckiStage_isLeast_pi_of_bounds H a hOpen (hPi _ hUpper)
  exact ⟨⟨⟨soleckiStage_contains H a, hUpper⟩, fun L hL ↦ hLeast.2 ⟨hL.1, hPi _ hL.2⟩⟩,
    hLeast⟩

end Papers.ComplexityPolishSubgroups20261115
