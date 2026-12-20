module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.Solecki

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- At a nonzero limit the carrier is the intersection over all earlier countable
ordinals, as in the manuscript. The recursive definition uses a cofinal sequence. -/
theorem soleckiStage_limit_subgroup_eq_iInf (H : PolishSubgroup G)
    (a : CountableOrdinal) (ha : Order.IsSuccLimit a.val) :
    (soleckiStage H a).subgroup =
      ⨅ b : {b : CountableOrdinal // b.val < a.val}, (soleckiStage H b.val).subgroup := by
  let sys := SequenceGroups.chosenCofinalSystem
  have hne : a.val ≠ 0 := by
    intro hzero
    exact Ordinal.not_isSuccLimit_zero (hzero ▸ ha)
  apply le_antisymm
  · exact le_iInf fun b => soleckiStage_antitone H b.val a b.property.le
  · rw [soleckiStage_limit_stage H a ha, PolishSubgroup.intersection_subgroup]
    apply le_iInf
    intro n
    let child : {b : CountableOrdinal // b.val < a.val} :=
      ⟨sys.childLevel a n, sys.childLevel_lt a hne n⟩
    exact iInf_le (fun b : {b : CountableOrdinal // b.val < a.val} =>
      (soleckiStage H b.val).subgroup) child

#print axioms soleckiStage_limit_subgroup_eq_iInf

end Papers.ComplexityPolishSubgroups20261115
