module

public import Papers.DixmierSpectra260926319v2.Certificate.CHQuotientStage
public import Papers.DixmierSpectra260926319v2.Certificate.PairedSuccessorConstruction

/-!
# The measurable successor stage from its active construction

Adjoin the constructed increment, retain the two reservoirs, and
take the two actual new representative samplers. Finite union and
transport of essential hyperfiniteness give the core invariant.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

/-- Assemble the next measurable stage and its compatibility with the
preceding one. The active side is the first quotient. -/
theorem exists_CHStageSuccessor_of_active_with_label
    {X Y T D : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace D] [StandardBorelSpace D]
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (old : CHQuotientStage (T := T) P R) (A : Set (Quotient P.relation))
    (a : ActiveAmbientSuccessorData (D := D) P old.left.core A old.left.label) :
    ∃ next : CHQuotientStage (T := D) P R,
      ∃ transition : CHStageExtension old next,
        (∃ s : T → D, Measurable s ∧ Function.RightInverse s transition.bond) ∧
        next.left.sectionEvent ((Subtype.val : next.left.core → _) ⁻¹' A) = A ∧
        ∃ hCore : next.left.core = old.left.core ∪ a.increment,
          ∀ q : (next.left.coreᶜ : Set (Quotient P.relation)),
            next.left.label q = a.label ⟨q.val, hCore ▸ q.property⟩ := by
  let H := old.left.core
  let K := old.right.core
  have hH : MeasurableSet H := old.left.measurable_core
  have hK : MeasurableSet K := old.right.measurable_core
  obtain ⟨N, hN, _, hKN, f, W, c₁', _, hc₁', hBond₁, ⟨hOut, hOn⟩, _,
      hκ₁, _, hReduce₁, hMatch, hFixed, hAbsorb₀, hAbsorb₁, hCore⟩ :=
    receivingSide_of_activeAmbientSuccessor hH hK old.coreEquiv old.left.label old.left.measurable_label
      old.right.label old.right.measurable_label a old.right.reservoir old.right.reservoir_outside
      old.right.reservoir_label old.left.law old.right.law old.left.law_properties.2.1
      old.right.law_properties.2.1 old.laws_match
  let e' := ClasswiseBorelPieceEquivalence.paste hH hK a.disjoint_old hKN old.coreEquiv f
  have hIncrement : EssentiallyHyperfinitePiece P a.increment :=
    EssentiallyHyperfinitePiece.of_parametrizedE0Embedding a.measurable_increment a.incrementEmbedding
  have hLeftCore : EssentiallyHyperfinitePiece P (H ∪ a.increment) :=
    old.left.essentiallyHyperfinite_core.union hIncrement hH
  let left : CHQuotientSide (T := D) P :=
    { core := H ∪ a.increment
      measurable_core := hH.union a.measurable_increment
      essentiallyHyperfinite_core := hLeftCore
      label := a.label
      measurable_label := a.measurable_label
      reservoir := a.reservoir
      reservoir_outside := a.reservoir_outside
      reservoir_label := a.reservoir_label
      sampler := includeIncrementSampler P H a.sampler
      measurable_sampler := measurable_includeIncrementSampler P H a.sampler a.measurable_sampler
      sampler_reduces := includeIncrementSampler_reduces P H a.sampler a.sampler_reduces }
  let right : CHQuotientSide (T := D) R :=
    { core := K ∪ N
      measurable_core := hK.union hN
      essentiallyHyperfinite_core := hLeftCore.transfer e'
      label := c₁'
      measurable_label := hc₁'
      reservoir := W
      reservoir_outside := hOut
      reservoir_label := hOn
      sampler := ClasswiseBorelPieceEquivalence.pasteIncrementSampler hH hK
        a.disjoint_old hKN old.coreEquiv f a.sampler
      measurable_sampler := hκ₁
      sampler_reduces := hReduce₁ }
  let next : CHQuotientStage (T := D) P R :=
    { label_nonempty := ⟨a.s (Classical.choice old.label_nonempty)⟩
      left := left
      right := right
      coreEquiv := e'
      laws_match := hMatch }
  let transition : CHStageExtension old next :=
    { left_le := subset_union_left
      right_le := subset_union_left
      coreExtends := ClasswiseBorelPieceEquivalence.paste_quotientEquiv_left hH hK
        a.disjoint_old hKN old.coreEquiv f
      bond := a.r
      measurable_bond := a.measurable_r
      surjective_bond := a.section_r.surjective
      left_factor := a.factor_label
      right_factor := hBond₁
      left_absorption := fun B _ => hAbsorb₀ B
      right_absorption := fun B _ => hAbsorb₁ B
      core_matching := hCore }
  exact ⟨next, transition, ⟨a.s, a.measurable_s, a.section_r⟩, hFixed, rfl, fun _ => rfl⟩

/-- The measurable stage and its compatibility, with the original interface. -/
theorem exists_CHStageSuccessor_of_active
    {X Y T D : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace D] [StandardBorelSpace D]
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (old : CHQuotientStage (T := T) P R) (A : Set (Quotient P.relation))
    (a : ActiveAmbientSuccessorData (D := D) P old.left.core A old.left.label) :
    ∃ next : CHQuotientStage (T := D) P R,
      ∃ transition : CHStageExtension old next,
        (∃ s : T → D, Measurable s ∧ Function.RightInverse s transition.bond) ∧
        next.left.sectionEvent ((Subtype.val : next.left.core → _) ⁻¹' A) = A := by
  obtain ⟨next, transition, hSection, hFixed, _⟩ :=
    exists_CHStageSuccessor_of_active_with_label old A a
  exact ⟨next, transition, hSection, hFixed⟩

end Papers.DixmierSpectra260926319v2.Certificate
