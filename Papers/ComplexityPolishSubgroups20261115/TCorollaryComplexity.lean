module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactFractionalPointclass
public import Papers.ComplexityPolishSubgroups20261115.Helpers.IntegerPowerRealizationZ
public import Papers.ComplexityPolishSubgroups20261115.Helpers.DeltaRealizationPartition
public import Papers.ComplexityPolishSubgroups20261115.TThmAdditiveRanges

@[expose] public section

noncomputable section

namespace Papers.ComplexityPolishSubgroups20261115

open Set TopologicalSpace BorelHierarchy FractionalOrdinal CosetComplexity BidualImages
open scoped Ordinal

local instance : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable
local instance : PolishSpace (Multiplicative RealSequenceHilbert) :=
  inferInstanceAs (PolishSpace RealSequenceHilbert)
local instance : MeasurableSpace RealSequenceHilbert := borel RealSequenceHilbert
local instance : BorelSpace RealSequenceHilbert := ⟨rfl⟩

/-- The additional successor-base lower indices occur in actual Hilbert operator ranges. -/
theorem exists_hilbertRange_of_nextLower (a : CountableOrdinal) :
    ∃ (η : CountableOrdinal) (W : AdditiveHilbertRangeWitness η),
      ¬ IsOpen (W.polishRange.subgroup : Set (Multiplicative RealSequenceHilbert)) ∧
        cosetBorelIndex W.polishRange = nextLower a := by
  obtain ⟨b, n, hb, hab⟩ := a.exists_limitBase_add_nat
  have heq : additiveRangePredecessor b n = a := Subtype.ext hab.symm
  obtain ⟨W, hB, hIndex, _, _⟩ := thm_additive_ranges b hb (n + 1)
  refine ⟨additiveRangePredecessor b (n + 1), W, ?_, ?_⟩
  · intro hOpen
    have hClosed : IsClosed (range W.operator) := W.polishRange.subgroup.isClosed_of_isOpen hOpen
    apply W.range_not_pi
    exact ((isPi_one_iff _).2 hClosed).mono zero_lt_one ((le_self_add :
      (1 : Ordinal) ≤ 1 + (additiveRangePredecessor b (n + 1)).val).trans le_self_add)
  · rw [← heq]
    exact hIndex

/-- An actual nonopen Polish subgroup with the indicated least coset index. -/
structure PolishIndexRealization (ξ : FractionalOrdinal) where
  Ambient : Type
  [group : Group Ambient]
  [topology : TopologicalSpace Ambient]
  [topologicalGroup : IsTopologicalGroup Ambient]
  [polish : PolishSpace Ambient]
  source : PolishSubgroup Ambient
  nonopen : ¬ IsOpen (source.subgroup : Set Ambient)
  index_eq : cosetBorelIndex source = ξ

/-- The complete introductory list, its exact Borel class, and its integer-power part. -/
-- @node: thm:corollary-complexity
theorem corollary_complexity :
    (∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
        (H : PolishSubgroup G),
      ¬ IsOpen (H.subgroup : Set G) → IsDeltaIndex (cosetBorelIndex H) ∧
        ExactFractionalPointclass G (H.subgroup : Set G) (cosetBorelIndex H)) ∧
    (∀ ξ : FractionalOrdinal, IsDeltaIndex ξ → Nonempty (PolishIndexRealization ξ)) ∧
    (∀ ξ : FractionalOrdinal, ξ ∈ realizationIndexZ →
      ∃ H : PolishSubgroup (ℕ → Multiplicative ℤ),
        ¬ IsOpen (H.subgroup : Set (ℕ → Multiplicative ℤ)) ∧ cosetBorelIndex H = ξ) := by
  refine ⟨fun H h => exactFractionalPointclass_cosetBorelIndex H h, ?_,
    exists_intPower_of_realizationIndexZ⟩
  intro ξ hξ
  rcases (isDeltaIndex_iff_realizationIndexZ_or_nextLower ξ).1 hξ with hZ | ⟨a, rfl⟩
  · obtain ⟨H, hNotOpen, hIndex⟩ := exists_intPower_of_realizationIndexZ ξ hZ
    exact ⟨⟨ℕ → Multiplicative ℤ, H, hNotOpen, hIndex⟩⟩
  · obtain ⟨η, W, hNotOpen, hIndex⟩ := exists_hilbertRange_of_nextLower a
    exact ⟨⟨Multiplicative RealSequenceHilbert, W.polishRange, hNotOpen, hIndex⟩⟩

end Papers.ComplexityPolishSubgroups20261115
