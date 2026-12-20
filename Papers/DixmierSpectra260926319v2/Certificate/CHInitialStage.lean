module

public import Papers.DixmierSpectra260926319v2.Certificate.ActiveClosureReservoirs
public import Papers.DixmierSpectra260926319v2.Certificate.OrbitRetractionCore
public import Papers.DixmierSpectra260926319v2.Certificate.CHQuotientStage
public import Papers.DixmierSpectra260926319v2.Certificate.ClasswiseRangeEquivalence

/-!
# The singleton-labeled initial CH stage

Two disjoint canonical copies are available on each nonsmooth side.
The first is the core, the second remains outside, and the cores are
matched through the common eventual-equality quotient. The second core
sampler is the first sampler followed by the matching representative lift.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

local notation "One" => (PUnit : Type)
local notation "P₀" => parametrizedEventualEqualityPresentation

private theorem exists_singletonParametrizedE0Embedding
    {D : Type*} [MeasurableSpace D] [StandardBorelSpace D] (d : D) :
    Nonempty (ClasswiseBorelEmbedding (P₀ One) (P₀ D)) := by
  let f : One × (ℕ → Bool) → D × (ℕ → Bool) := fun a => (d, a.2)
  have hf : Measurable f := measurable_const.prodMk measurable_snd
  have hReduce (a b : One × (ℕ → Bool)) :
      (P₀ One).relation.r a b ↔ (P₀ D).relation.r (f a) (f b) := by
    change (a.1 = b.1 ∧ beckerKechrisE0 a.2 b.2) ↔ (d = d ∧ beckerKechrisE0 a.2 b.2)
    exact ⟨fun h => ⟨rfl, h.2⟩, fun h => ⟨Subsingleton.elim _ _, h.2⟩⟩
  exact classwiseBorelEmbedding_of_countable_reduction (P₀ One) (P₀ D) f hf hReduce
    (countable_parametrizedEventualEquality_class One)

/-- A nonsmooth orbit quotient contains the two disjoint initial
classwise copies with singleton parameter. -/
theorem exists_initialCHCopies
    {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [SeparableSpace G]
    [tX : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
    [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hNS : ¬ QuotientHasBorelClassifier P)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x) :
    ∃ F W : ClasswiseBorelEmbedding (P₀ One) P, Disjoint (range F.map) (range W.map) := by
  let D := GoodOrbitClosure G tX
  letI : StandardBorelSpace D := standardBorelSpace_goodOrbitClosure K
  obtain ⟨d⟩ := nonempty_goodOrbitClosure_of_nonsmooth P K hNS hOrbit
  obtain ⟨F⟩ := exists_singletonParametrizedE0Embedding d
  obtain ⟨J₀, J₁, hDisjoint, _, _, _, _⟩ := exists_activeClosureReservoirs P K hOrbit
  refine ⟨J₀.comp F, J₁.comp F, ?_⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨q, hq⟩ ⟨u, hu⟩
  exact Set.disjoint_left.mp hDisjoint ⟨F.map q, hq⟩ ⟨F.map u, hu⟩

section InitialSide

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}

private noncomputable def initialSide (F W : ClasswiseBorelEmbedding (P₀ One) P)
    (hDisjoint : Disjoint (range F.map) (range W.map)) : CHQuotientSide (T := One) P where
  core := range F.map
  measurable_core := F.map_embedding.measurableSet_range
  essentiallyHyperfinite_core := EssentiallyHyperfinitePiece.range_of_parametrizedE0Embedding F
  label := fun _ => PUnit.unit
  measurable_label := measurable_const
  reservoir := W
  reservoir_outside := fun q h => Set.disjoint_left.mp hDisjoint h (mem_range_self q)
  reservoir_label := fun _ => Subsingleton.elim _ _
  sampler z := ⟨F.forwardLift z, ⟨(P₀ One).quotientMap z, (F.forwardLift_quotient z).symm⟩⟩
  measurable_sampler := F.measurable_forwardLift.subtype_mk
  sampler_reduces := by
    intro t a b
    calc
      _ ↔ P.quotientMap (F.forwardLift (t, a)) = P.quotientMap (F.forwardLift (t, b)) := by
        constructor
        · exact congrArg Subtype.val
        · intro h
          apply Subtype.ext
          exact h
      _ ↔ beckerKechrisE0 a b := by
        simp only [F.forwardLift_quotient, F.map_embedding.injective.eq_iff, (P₀ One).quotientMap_eq_iff]
        exact ⟨And.right, fun h => ⟨rfl, h⟩⟩

/-- Match the first copies of the two quotients and use the second
copies as the old outside reservoirs. -/
theorem exists_initialCHQuotientStage_of_copies
    (F W : ClasswiseBorelEmbedding (P₀ One) P) (hF : Disjoint (range F.map) (range W.map))
    (G V : ClasswiseBorelEmbedding (P₀ One) R) (hG : Disjoint (range G.map) (range V.map)) :
    Nonempty (CHQuotientStage (T := One) P R) := by
  let left := initialSide F W hF
  let rightBase := initialSide G V hG
  let e := ClasswiseBorelPieceEquivalence.ofCommonSource F G
  let right : CHQuotientSide (T := One) R :=
    { rightBase with
      sampler := e.forwardLift ∘ left.sampler
      measurable_sampler := e.measurable_forwardLift.comp left.measurable_sampler
      sampler_reduces := e.transfer_cantorFiber_reduces left.sampler left.sampler_reduces }
  let stage : CHQuotientStage (T := One) P R :=
    { label_nonempty := ⟨PUnit.unit⟩
      left := left
      right := right
      coreEquiv := e
      laws_match := fun t _ hB => e.coreCantorLaw_image left.sampler left.measurable_sampler t hB }
  exact ⟨stage⟩

end InitialSide

/-- The initial stage of the CH construction for two nonsmooth orbit
quotients of the stated kind. -/
theorem exists_initialCHQuotientStage
    {G J X Y : Type*}
    [Group G] [MulAction G X] [TopologicalSpace G] [SeparableSpace G]
    [Group J] [MulAction J Y] [TopologicalSpace J] [SeparableSpace J]
    [TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
    [TopologicalSpace Y] [PolishSpace Y] [ContinuousSMul J Y]
    [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (K : ClosedOrbitCover G X) (L : ClosedOrbitCover J Y)
    (hP : ¬ QuotientHasBorelClassifier P) (hR : ¬ QuotientHasBorelClassifier R)
    (hOrbitP : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hOrbitR : ∀ x y : Y, R.relation.r x y ↔ y ∈ MulAction.orbit J x) :
    Nonempty (CHQuotientStage (T := One) P R) := by
  obtain ⟨F, W, hF⟩ := exists_initialCHCopies P K hP hOrbitP
  obtain ⟨G', V, hG⟩ := exists_initialCHCopies R L hR hOrbitR
  exact exists_initialCHQuotientStage_of_copies F W hF G' V hG

end Papers.DixmierSpectra260926319v2.Certificate
