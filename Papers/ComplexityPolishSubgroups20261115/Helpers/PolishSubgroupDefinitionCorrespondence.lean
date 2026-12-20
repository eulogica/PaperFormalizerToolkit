module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishSubgroup

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.PolishSubgroup

open Function Set MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The open-set and inherited-Borel presentations use the same topology on the same subgroup. -/
theorem ambient_borel_opens_iff_borel_compatibility (S : Subgroup G)
    (t : TopologicalSpace S) (hp : @PolishSpace S t) :
    (∀ U : Set S, @IsOpen S t U →
      @MeasurableSet G (borel G) ((fun x : S ↦ (x : G)) '' U)) ↔
    @MeasurableSet G (borel G) (S : Set G) ∧
      @borel S t = MeasurableSpace.comap (fun x : S ↦ (x : G)) (borel G) := by
  let : TopologicalSpace S := t
  let : PolishSpace S := hp
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let m := MeasurableSpace.comap (fun x : S ↦ (x : G)) (borel G)
  let n := @borel S t
  let nBorel : @BorelSpace S t n := ⟨rfl⟩
  have nSeparated : @MeasurableSpace.CountablySeparated S n := by
    let : MeasurableSpace S := n
    let : BorelSpace S := nBorel
    infer_instance
  constructor
  · intro hOpen
    have hCarrier : MeasurableSet (S : Set G) := by
      simpa using hOpen univ isOpen_univ
    have mStandard : @StandardBorelSpace S m := hCarrier.standardBorel
    have hMeas : @Measurable S S m n id := by
      apply @measurable_of_isOpen _ _ t n nBorel m
      intro U hU
      exact MeasurableSpace.measurableSet_comap.mpr
        ⟨(fun x : S ↦ (x : G)) '' U, hOpen U hU, Subtype.val_injective.preimage_image U⟩
    have hEmbed : @MeasurableEmbedding S S m n id :=
      @Measurable.measurableEmbedding S S n id nSeparated m mStandard hMeas injective_id
    exact ⟨hCarrier, by simpa [m, n] using @MeasurableEmbedding.comap_eq S S m n id hEmbed⟩
  · rintro ⟨_, hBorel⟩ U hU
    let : MeasurableSpace S := n
    let : BorelSpace S := nBorel
    have hf : Measurable (fun x : S ↦ (x : G)) := by
      change @Measurable S G n (borel G) _
      rw [show n = m from hBorel]
      exact measurable_iff_comap_le.mpr le_rfl
    exact (hf.measurableEmbedding Subtype.val_injective).measurableSet_image.mpr hU.measurableSet

#print axioms ambient_borel_opens_iff_borel_compatibility

end Papers.ComplexityPolishSubgroups20261115.PolishSubgroup
