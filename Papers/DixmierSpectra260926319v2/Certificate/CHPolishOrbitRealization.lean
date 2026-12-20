module

public import Papers.DixmierSpectra260926319v2.Certificate.CHGeometricOrdinaryQuotientEquivalence
public import Papers.DixmierSpectra260926319v2.Certificate.CountableBorelRealization
public import Mathlib.Algebra.Group.ULift

/-!
# Realizing the same quotient by a continuous Polish action

The presenting setoid and sigma-algebra stay fixed. We retain the
continuous action and a sequence of closed pieces covering its orbits.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

universe u

/-- Reindex a countable closed union as the sequence used in the CH proof.
Adding the empty set also permits an empty presenting space. -/
theorem nonempty_closedOrbitCover_of_countable_closedUnion
    {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    (C : Set (Set (X × X))) (hC : C.Countable) (hClosed : ∀ B ∈ C, IsClosed B)
    (hOrbit : ∀ x y : X, y ∈ MulAction.orbit G x ↔ (x, y) ∈ ⋃₀ C) :
    Nonempty (ClosedOrbitCover G X) := by
  let D := insert (∅ : Set (X × X)) C
  letI : Countable D := hC.insert _
  letI : Nonempty D := ⟨⟨∅, mem_insert _ _⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat D
  refine ⟨⟨fun n => (f n).val, ?_, ?_⟩⟩
  · intro n
    rcases mem_insert_iff.mp (f n).property with he | h
    · rw [he]
      exact isClosed_empty
    · exact hClosed _ h
  · intro x y
    rw [hOrbit]
    constructor
    · intro h
      obtain ⟨B, hB, hmem⟩ := mem_sUnion.mp h
      obtain ⟨n, hn⟩ := hf ⟨B, mem_insert_of_mem _ hB⟩
      exact ⟨n, by simpa only [hn] using hmem⟩
    · rintro ⟨n, hn⟩
      rcases mem_insert_iff.mp (f n).property with he | h
      · rw [he] at hn
        exact (notMem_empty _ hn).elim
      · exact mem_sUnion.mpr ⟨(f n).val, h, hn⟩

/-- A continuous Polish action with a closed orbit cover and the original
quotient sigma-algebra. The acting group and the representative carrier
lie in the same universe. -/
structure CHPolishOrbitRealization {X : Type u} [mX : MeasurableSpace X]
    [StandardBorelSpace X] (P : BorelQuotientPresentation X) where
  G : Type u
  group : Group G
  topology : TopologicalSpace G
  topologicalGroup : @IsTopologicalGroup G topology group
  polish : @PolishSpace G topology
  measurable : MeasurableSpace G
  borel : @BorelSpace G topology measurable
  action : @MulAction G X group.toMonoid
  retained : @CHRetainedActionTopology G X group action topology mX
  orbit_iff :
    letI : Group G := group
    letI : MulAction G X := action
    ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x

/-- Realize a countable Borel equivalence relation by a continuous action
with its original sigma-algebra. The two published inputs are the
Feldman–Moore realization and Becker–Kechris's compatible topology. -/
theorem nonempty_CHPolishOrbitRealization_of_countable
    {X : Type u} [mX : MeasurableSpace X] [StandardBorelSpace X]
    (P : BorelQuotientPresentation X)
    (hCountable : ∀ x : X, Set.Countable {y | P.relation.r x y}) :
    Nonempty (CHPolishOrbitRealization P) := by
  obtain ⟨data⟩ := kechrisCBER_theorem_2_3_feldmanMoore P hCountable
  letI : Group data.G := data.group
  letI : MulAction data.G X := data.action
  letI : Countable data.G := data.countable
  letI : MeasurableSpace data.G := ⊤
  let G := ULift.{u} data.G
  letI : Group G := inferInstanceAs (Group (ULift.{u} data.G))
  letI : Countable G := Function.Injective.countable (Equiv.ulift : G ≃ data.G).injective
  letI : MulAction G X :=
    { smul := fun g x => g.down • x
      one_smul := one_smul data.G
      mul_smul := fun g h x => mul_smul g.down h.down x }
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := discreteTopology_bot G
  letI : MeasurableSpace G := ⊤
  letI : DiscreteMeasurableSpace G := inferInstanceAs (@DiscreteMeasurableSpace G ⊤)
  letI : BorelSpace G := ⟨borel_eq_top_of_discrete.symm⟩
  letI : PolishSpace G := by
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat G
    have hEmbed : Topology.IsClosedEmbedding f :=
      .of_continuous_injective_isClosedMap continuous_of_discreteTopology hf
        (fun s _ => isClosed_discrete (f '' s))
    exact hEmbed.polishSpace
  have hLift : Measurable (fun g : G => g.down) := Measurable.of_discrete
  have hAction : Measurable (fun gx : G × X => gx.1 • gx.2) :=
    data.borel_action.comp ((hLift.comp measurable_fst).prodMk measurable_snd)
  have hOrbit (x y : X) : P.relation.r x y ↔ y ∈ MulAction.orbit G x := by
    rw [data.orbit_iff x y, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨ULift.up g, hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨g.down, hg⟩
  obtain ⟨t, hPolish, hBorel, hContinuous, C, hC, hClosed, hUnion⟩ :=
    countableBorelOrbitRelation_polishClosedUnion hAction
  letI : TopologicalSpace X := t
  have hCover (x y : X) : y ∈ MulAction.orbit G x ↔ (x, y) ∈ ⋃₀ C := by
    rw [← hUnion]
    exact MulAction.mem_orbit_iff
  obtain ⟨cover⟩ := nonempty_closedOrbitCover_of_countable_closedUnion C hC hClosed hCover
  exact ⟨⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨t, hPolish, ⟨hBorel.symm⟩, hContinuous, cover⟩, hOrbit⟩⟩

/-- The CH theorem applies to the actual quotient σ-algebras of two such
realizations. -/
theorem CHPolishOrbitRealization.nonempty_quotientEquiv_of_CH
    {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (left : CHPolishOrbitRealization P) (right : CHPolishOrbitRealization R)
    (hP : ¬ QuotientHasBorelClassifier P) (hR : ¬ QuotientHasBorelClassifier R)
    (hCH : (Cardinal.continuum : Cardinal.{u}) = Cardinal.aleph 1) :
    Nonempty (Quotient P.relation ≃ᵐ Quotient R.relation) := by
  letI : Group left.G := left.group
  letI : TopologicalSpace left.G := left.topology
  letI : IsTopologicalGroup left.G := left.topologicalGroup
  letI : PolishSpace left.G := left.polish
  letI : MeasurableSpace left.G := left.measurable
  letI : BorelSpace left.G := left.borel
  letI : MulAction left.G X := left.action
  letI : Group right.G := right.group
  letI : TopologicalSpace right.G := right.topology
  letI : IsTopologicalGroup right.G := right.topologicalGroup
  letI : PolishSpace right.G := right.polish
  letI : MeasurableSpace right.G := right.measurable
  letI : BorelSpace right.G := right.borel
  letI : MulAction right.G Y := right.action
  exact nonempty_measurableQuotientEquiv_of_CH P R left.retained right.retained
    hP hR left.orbit_iff right.orbit_iff hCH

end Papers.DixmierSpectra260926319v2.Certificate
