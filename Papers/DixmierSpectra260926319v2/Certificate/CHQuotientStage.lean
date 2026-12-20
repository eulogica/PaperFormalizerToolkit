module

public import Papers.DixmierSpectra260926319v2.Certificate.EssentiallyHyperfiniteQuotientPiece
public import Papers.DixmierSpectra260926319v2.Certificate.SuccessorCoreKernels
public import Papers.DixmierSpectra260926319v2.Certificate.ReservoirComparison
public import Mathlib.Data.Set.Inclusion

/-!
# Measurable data at a stage of the CH construction

The same two quotient presentations are used throughout. A stage
specifies each core, its outside reservoir and its representative
sampler, with matching core laws. An extension records the bonding map
and the two identities for all earlier section events.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set

local notation "P₀" => parametrizedEventualEqualityPresentation
local notation "Cantor" => (ℕ → Bool)

/-- The core, residual label, reservoir and sampler on one side. -/
structure CHQuotientSide
    {X T : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace T] [StandardBorelSpace T] (P : BorelQuotientPresentation X) where
  core : Set (Quotient P.relation)
  measurable_core : MeasurableSet core
  essentiallyHyperfinite_core : EssentiallyHyperfinitePiece P core
  label : (coreᶜ : Set (Quotient P.relation)) → T
  measurable_label : Measurable label
  reservoir : ClasswiseBorelEmbedding (P₀ T) P
  reservoir_outside : ∀ q, reservoir.map q ∉ core
  reservoir_label : ∀ q, label ⟨reservoir.map q, reservoir_outside q⟩ = parametrizedE0Label T q
  sampler : T × Cantor → (P.quotientMap ⁻¹' core : Set X)
  measurable_sampler : Measurable sampler
  sampler_reduces : ∀ t a b, pieceQuotientMap P core (sampler (t, a)) =
    pieceQuotientMap P core (sampler (t, b)) ↔ beckerKechrisE0 a b

namespace CHQuotientSide

variable {X T : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace T] [StandardBorelSpace T] {P : BorelQuotientPresentation X}
  (d : CHQuotientSide (T := T) P)

noncomputable def law (t : T) : Measure d.core := coreCantorLaw P d.core d.sampler t

theorem law_properties :
    (∀ t, IsProbabilityMeasure (d.law t)) ∧
    (∀ t, IsZeroOneMeasure (d.law t)) ∧
    (∀ t x, d.law t {x} = 0) ∧
    (∀ B, MeasurableSet B → Measurable (fun t => d.law t B)) :=
  coreCantorLaw_properties P d.core d.sampler d.measurable_sampler d.sampler_reduces

theorem law_smoothNull (t : T) {B : Set d.core} (hB : MeasurableSet B)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
    (f : B → Z) (hf : Measurable f) (hInj : Function.Injective f) :
    d.law t B = 0 :=
  coreCantorLaw_smoothNull P d.core d.sampler d.measurable_sampler d.sampler_reduces t hB f hf hInj

/-- The reservoir realizes every label, with a measurable choice of
quotient point in its range. -/
theorem exists_labelSection :
    ∃ j : T → (d.coreᶜ : Set (Quotient P.relation)),
      Measurable j ∧ Function.RightInverse j d.label ∧ ∀ t, (j t).val ∈ range d.reservoir.map := by
  let j (t : T) : (d.coreᶜ : Set (Quotient P.relation)) :=
    ⟨d.reservoir.map ((P₀ T).quotientMap (t, fun _ => false)), d.reservoir_outside _⟩
  have hj : Measurable j :=
    (d.reservoir.map_embedding.measurable.comp ((P₀ T).measurable_quotientMap.comp
      (measurable_id.prodMk measurable_const))).subtype_mk
  exact ⟨j, hj, fun t => (d.reservoir_label _).trans (parametrizedE0Label_quotientMap T _),
    fun _ => mem_range_self _⟩

theorem surjective_label : Function.Surjective d.label := by
  obtain ⟨j, _, hRight, _⟩ := d.exists_labelSection
  exact hRight.surjective

/-- Extend an event of the core to the whole quotient by the stage law. -/
noncomputable def sectionEvent (B : Set d.core) : Set (Quotient P.relation) :=
  QuotientRetraction.extend d.law d.label B

theorem measurableSet_sectionEvent {B : Set d.core} (hB : MeasurableSet B) :
    MeasurableSet (d.sectionEvent B) :=
  QuotientRetraction.measurableSet_extend d.measurable_core d.measurable_label d.law_properties.2.2.2 hB

theorem restrict_sectionEvent (B : Set d.core) :
    (Subtype.val : d.core → Quotient P.relation) ⁻¹' d.sectionEvent B = B :=
  QuotientRetraction.preimage_extend d.law d.label B

end CHQuotientSide

/-- The paired measurable stage and its kernel correspondence. -/
structure CHQuotientStage
    {X Y T : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace T] [StandardBorelSpace T]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y) where
  label_nonempty : Nonempty T
  left : CHQuotientSide (T := T) P
  right : CHQuotientSide (T := T) R
  coreEquiv : ClasswiseBorelPieceEquivalence P R left.core right.core
  laws_match : ∀ t (B : Set left.core), MeasurableSet B →
    right.law t (coreEquiv.quotientEquiv '' B) = left.law t B

/-- The measurable compatibility required between an earlier and a
later stage, including the case of a limit-stage bonding map. -/
structure CHStageExtension
    {X Y T D : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace T] [StandardBorelSpace T]
    [MeasurableSpace D] [StandardBorelSpace D]
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (earlier : CHQuotientStage (T := T) P R) (later : CHQuotientStage (T := D) P R) where
  left_le : earlier.left.core ⊆ later.left.core
  right_le : earlier.right.core ⊆ later.right.core
  coreExtends : ∀ q : earlier.left.core,
    later.coreEquiv.quotientEquiv (Set.inclusion left_le q) =
      Set.inclusion right_le (earlier.coreEquiv.quotientEquiv q)
  bond : D → T
  measurable_bond : Measurable bond
  surjective_bond : Function.Surjective bond
  left_factor : ∀ q, bond (later.left.label q) =
    earlier.left.label ⟨q.val, fun h => q.property (left_le h)⟩
  right_factor : ∀ q, bond (later.right.label q) =
    earlier.right.label ⟨q.val, fun h => q.property (right_le h)⟩
  left_absorption : ∀ B : Set earlier.left.core, MeasurableSet B →
    later.left.sectionEvent ((Subtype.val : later.left.core → _) ⁻¹' earlier.left.sectionEvent B) =
      earlier.left.sectionEvent B
  right_absorption : ∀ B : Set earlier.right.core, MeasurableSet B →
    later.right.sectionEvent ((Subtype.val : later.right.core → _) ⁻¹' earlier.right.sectionEvent B) =
      earlier.right.sectionEvent B
  core_matching : ∀ B : Set earlier.left.core, MeasurableSet B →
    later.coreEquiv.quotientEquiv '' ((Subtype.val : later.left.core → _) ⁻¹' earlier.left.sectionEvent B) =
      (Subtype.val : later.right.core → _) ⁻¹'
        earlier.right.sectionEvent (earlier.coreEquiv.quotientEquiv '' B)

end Papers.DixmierSpectra260926319v2.Certificate
