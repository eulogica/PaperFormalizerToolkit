module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRelativeExtension
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Pointclasses
public import Papers.ComplexityPolishSubgroups20261115.TThmSaintRaymondRank

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set TopologicalSpace BorelHierarchy
open scoped Ordinal

theorem sourceBaireClassLE_iff_closedPreimages {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (a : CountableOrdinal) :
    SourceBaireClassLE f a ↔
      ∀ C : Set Y, IsClosed C → IsPi X (1 + a.val) (f ⁻¹' C) := by
  constructor
  · intro h C hC
    simpa only [IsPi, preimage_compl] using h Cᶜ hC.isOpen_compl
  · intro h U hU
    simpa only [IsPi, preimage_compl, compl_compl] using h Uᶜ hU.isClosed_compl

theorem sourceBaireClassLE_iff_borel_and_additivePreimages {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] (f : X → Y) (a : CountableOrdinal) :
    SourceBaireClassLE f a ↔
      Measurable f ∧ ∀ U : Set Y, IsOpen U → IsSigma X (1 + a.val) (f ⁻¹' U) := by
  constructor
  · intro h
    exact ⟨measurable_of_isOpen (fun U hU ↦ (h U hU).measurable X), h⟩
  · exact And.right

/-- The trace condition is the inverse identity's additive class with the
inherited topology on the domain and the intrinsic topology on the codomain. -/
theorem sourceHasOpenTrace_iff_identity_sourceBaireClassLE {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (H : PolishSubgroup G) (a : CountableOrdinal) :
    sourceHasOpenTrace H a ↔
      @SourceBaireClassLE H.subgroup H.subgroup inferInstance H.topology id a := by
  constructor
  · intro h U hU
    obtain ⟨A, hA, hEq⟩ := h U hU
    change IsSigma H.subgroup (1 + a.val) U
    rw [← hEq]
    exact hA.preimage continuous_subtype_val
  · intro h U hU
    exact IsSigma.exists_ambient (h U hU)

#print axioms sourceBaireClassLE_iff_closedPreimages
#print axioms sourceBaireClassLE_iff_borel_and_additivePreimages
#print axioms sourceHasOpenTrace_iff_identity_sourceBaireClassLE

end Papers.ComplexityPolishSubgroups20261115
