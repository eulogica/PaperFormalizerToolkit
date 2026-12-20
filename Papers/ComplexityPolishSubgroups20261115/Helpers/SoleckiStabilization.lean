module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.Solecki
public import Papers.ComplexityPolishSubgroups20261115.Foundations.TopologyUniqueness

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Once the stage reaches the source carrier, the later stages equal the source with its
intrinsic Polish topology. Existence of a first such ordinal is separate. -/
theorem soleckiStage_eq_source_of_le_of_eq (H : PolishSubgroup G) (a b : CountableOrdinal)
    (hab : a.val ≤ b.val) (ha : (soleckiStage H a).subgroup = H.subgroup) :
    soleckiStage H b = H := by
  apply PolishSubgroup.eq_of_subgroup_eq
  refine le_antisymm ?_ (soleckiStage_contains H b)
  simpa only [ha] using soleckiStage_antitone H a b hab

end Papers.ComplexityPolishSubgroups20261115
