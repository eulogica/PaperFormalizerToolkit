module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFrechetStageModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ClosedEmbeddingFractionalIndex
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactFractionalIndices
public import Papers.ComplexityPolishSubgroups20261115.TTheoremPolishableComplexity

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Topology TopologicalSpace BorelHierarchy FractionalOrdinal CanonicalModels
open scoped Ordinal

/-- A continuous real-linear map from a bundled separable Fréchet domain into
the original ambient topological vector space. -/
abbrev FrechetModelInto (E : SeparableFrechetSpace.{0}) (A : Type*) [AddCommGroup A]
    [Module ℝ A] [TopologicalSpace A] :=
  let : AddCommGroup E.Carrier := E.instAddCommGroup
  let : Module ℝ E.Carrier := E.instModule
  let : TopologicalSpace E.Carrier := E.instTopologicalSpace
  E.Carrier →L[ℝ] A

/-- The proper linear range of an injective continuous map from a separable
Fréchet space, with the manuscript's least fractional Borel index. -/
def FrechetIndexRealization (A : Type*) [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    (ξ : FractionalOrdinal) : Prop :=
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  ∃ (E : SeparableFrechetSpace.{0}) (f : FrechetModelInto E A),
    Function.Injective f ∧ Set.range f ≠ Set.univ ∧
      ∃ hB : MeasurableSet (Set.range f), borelIndex A (Set.range f) hB = ξ

variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
  [AddCommGroup B] [Module ℝ B] [TopologicalSpace B]

/-- Realize the same Borel index of an actual polished subgroup by its real
linear Fréchet presentation. -/
theorem frechetIndexRealization_of_polishedRange [IsTopologicalGroup (Multiplicative A)]
    [PolishSpace (Multiplicative A)] {N : PolishSubgroup (Multiplicative A)}
    {ξ : FractionalOrdinal} (E : SeparableFrechetSpace.{0}) (f : FrechetModelInto E A)
    (hf : Function.Injective f)
    (hRange : Set.range f = (N.subgroup : Set (Multiplicative A)))
    (hProper : (N.subgroup : Set (Multiplicative A)) ≠ Set.univ)
    (hξ : CosetComplexity.cosetBorelIndex N = ξ) : FrechetIndexRealization A ξ := by
  refine ⟨E, f, hf, ?_, ?_⟩
  · rw [hRange]
    exact hProper
  · rw [hRange]
    exact ⟨N.borel_carrier, hξ⟩

/-- Closed linear embeddings preserve the proper Fréchet range and its exact
least fractional Borel index. -/
theorem FrechetIndexRealization.image [MetrizableSpace A] [MetrizableSpace B]
    {ξ : FractionalOrdinal} (hA : FrechetIndexRealization A ξ) (e : A →L[ℝ] B)
    (he : IsClosedEmbedding e) : FrechetIndexRealization B ξ := by
  let : PseudoMetricSpace A := pseudoMetrizableSpacePseudoMetric A
  let : PseudoMetricSpace B := pseudoMetrizableSpacePseudoMetric B
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  obtain ⟨E, f, hf, hProper, hB, hξ⟩ := hA
  let : AddCommGroup E.Carrier := E.instAddCommGroup
  let : Module ℝ E.Carrier := E.instModule
  let : TopologicalSpace E.Carrier := E.instTopologicalSpace
  let g : FrechetModelInto E B := e.comp f
  have hg : Set.range g = e '' Set.range f := Set.range_comp e f
  have hImage := he.measurableEmbedding.measurableSet_image.mpr hB
  refine ⟨E, g, he.injective.comp hf, ?_, ?_⟩
  · intro hgUniv
    apply hProper
    ext a
    constructor
    · exact fun _ ↦ Set.mem_univ a
    · intro _
      have ha : e a ∈ e '' Set.range f := by rw [← hg, hgUniv]; exact Set.mem_univ _
      obtain ⟨x, hx, hxa⟩ := ha
      exact (he.injective hxa) ▸ hx
  · rw [hg]
    exact ⟨hImage, (borelIndex_image_of_isClosedEmbedding he hB hImage).trans hξ⟩

/-- The closed class is realized by the zero subspace in any nonzero ambient
real vector space with metrizable topology. -/
theorem frechetIndexRealization_zero [MetrizableSpace A] [Nontrivial A] :
    FrechetIndexRealization A (whole CountableOrdinal.zero) := by
  let : PseudoMetricSpace A := pseudoMetrizableSpacePseudoMetric A
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let M : Submodule ℝ ℝ := ⊥
  have hClosed : IsClosed (M : Set ℝ) := by simp [M]
  let E := CofinalSystem.closedSubmoduleFrechetModel M hClosed
  let f : FrechetModelInto E A := 0
  have hRange : Set.range f = {0} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact Set.mem_singleton_iff.mpr rfl
    · intro hx
      exact ⟨⟨0, M.zero_mem⟩, (Set.mem_singleton_iff.mp hx).symm⟩
  refine ⟨E, f, ?_, ?_, ?_⟩
  · intro x y _
    apply Subtype.ext
    have hx : x.val = 0 := (Submodule.mem_bot (R := ℝ)).mp x.property
    have hy : y.val = 0 := (Submodule.mem_bot (R := ℝ)).mp y.property
    exact hx.trans hy.symm
  · rw [hRange]
    exact Set.singleton_ne_univ 0
  · rw [hRange]
    have hb : MeasurableSet ({0} : Set A) := isClosed_singleton.measurableSet
    refine ⟨hb, borelIndex_eq_whole_of_nonsuccessor_pi_and_no_lower_pi hb CountableOrdinal.zero ?_ ?_ ?_⟩
    · rintro ⟨b, h⟩
      exact (ne_of_gt (add_pos_of_right (zero_lt_one' Ordinal) b)) h.symm
    · simpa only [show CountableOrdinal.zero.val = 0 from rfl, add_zero] using
        (isPi_one_iff A).mpr (isClosed_singleton (x := (0 : A)))
    · intro b hb hLt _
      exact (not_lt_of_ge (Order.one_le_iff_ne_zero.mpr (ne_of_gt hb)))
        (by simpa only [show CountableOrdinal.zero.val = 0 from rfl, add_zero] using hLt)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
