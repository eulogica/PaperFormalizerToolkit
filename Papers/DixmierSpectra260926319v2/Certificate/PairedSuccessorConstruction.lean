module

public import Papers.DixmierSpectra260926319v2.Certificate.AmbientActiveSuccessor
public import Papers.DixmierSpectra260926319v2.Certificate.PastedSuccessorCoherence
public import Papers.DixmierSpectra260926319v2.Certificate.ReceivingSuccessor

/-!
# Joining the active and receiving successor constructions

The ambient active increment supplies the labeled classwise embedding
used on the receiving side. Its actual pasted sampler gives matching
new laws, range absorption on both sides, and matching of the old core
events.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set

local notation "P₀" => parametrizedEventualEqualityPresentation

/-- Given the constructed active side, assemble the receiving side,
including its actual new reservoir and all previous-section identities
for the two pasted cores. -/
theorem receivingSide_of_activeAmbientSuccessor
    {X Y T D : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace D] [StandardBorelSpace D]
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    {H A : Set (Quotient P.relation)} {K : Set (Quotient R.relation)}
    (hH : MeasurableSet H) (hK : MeasurableSet K)
    (old : ClasswiseBorelPieceEquivalence P R H K)
    (c₀ : (Hᶜ : Set (Quotient P.relation)) → T) (hc₀ : Measurable c₀)
    (c₁ : (Kᶜ : Set (Quotient R.relation)) → T) (hc₁ : Measurable c₁)
    (a : ActiveAmbientSuccessorData (D := D) P H A c₀)
    (V : ClasswiseBorelEmbedding (P₀ T) R) (hVOut : ∀ q, V.map q ∉ K)
    (hVLabel : ∀ q, c₁ ⟨V.map q, hVOut q⟩ = parametrizedE0Label T q)
    (oldLaws₀ : T → Measure H) (oldLaws₁ : T → Measure K)
    (hZero₀ : ∀ t, IsZeroOneMeasure (oldLaws₀ t)) (hZero₁ : ∀ t, IsZeroOneMeasure (oldLaws₁ t))
    (hMatch : ∀ t (B : Set H), MeasurableSet B →
      oldLaws₁ t (old.quotientEquiv '' B) = oldLaws₀ t B) :
    ∃ N : Set (Quotient R.relation), MeasurableSet N ∧ N ⊆ range V.map ∧
      ∃ (hKN : Disjoint K N) (f : ClasswiseBorelPieceEquivalence P R a.increment N)
        (W : ClasswiseBorelEmbedding (P₀ D) R)
        (c₁' : ((K ∪ N)ᶜ : Set (Quotient R.relation)) → D),
        range W.map ⊆ range V.map ∧ Measurable c₁' ∧
        (∀ q, a.r (c₁' q) = c₁ ⟨q.val, fun h => q.property (Or.inl h)⟩) ∧
        (∃ hOut : ∀ q, W.map q ∉ K ∪ N,
          ∀ q, c₁' ⟨W.map q, hOut q⟩ = parametrizedE0Label D q) ∧
        (∃ j : D → ((K ∪ N)ᶜ : Set (Quotient R.relation)),
          Measurable j ∧ Function.RightInverse j c₁' ∧ ∀ d, (j d).val ∈ range W.map) ∧
        let e' := ClasswiseBorelPieceEquivalence.paste hH hK a.disjoint_old hKN old f
        let κ₁ := ClasswiseBorelPieceEquivalence.pasteIncrementSampler hH hK a.disjoint_old hKN old f a.sampler
        let ν₀ := coreCantorLaw P (H ∪ a.increment) (includeIncrementSampler P H a.sampler)
        let ν₁ := coreCantorLaw R (K ∪ N) κ₁
        Measurable κ₁ ∧
        (∀ z, R.quotientMap (κ₁ z).val ∈ N) ∧
        (∀ d x y, pieceQuotientMap R (K ∪ N) (κ₁ (d, x)) =
          pieceQuotientMap R (K ∪ N) (κ₁ (d, y)) ↔ beckerKechrisE0 x y) ∧
        (∀ d (B : Set (H ∪ a.increment : Set (Quotient P.relation))), MeasurableSet B →
          ν₁ d (e'.quotientEquiv '' B) = ν₀ d B) ∧
        (QuotientRetraction.extend ν₀ a.label
          ((Subtype.val : (H ∪ a.increment : Set (Quotient P.relation)) → _) ⁻¹' A) = A) ∧
        (∀ B : Set H,
          QuotientRetraction.extend ν₀ a.label
            ((Subtype.val : (H ∪ a.increment : Set (Quotient P.relation)) → _) ⁻¹'
              QuotientRetraction.extend oldLaws₀ c₀ B) = QuotientRetraction.extend oldLaws₀ c₀ B) ∧
        (∀ B : Set K,
          QuotientRetraction.extend ν₁ c₁'
            ((Subtype.val : (K ∪ N : Set (Quotient R.relation)) → _) ⁻¹'
              QuotientRetraction.extend oldLaws₁ c₁ B) = QuotientRetraction.extend oldLaws₁ c₁ B) ∧
        (∀ B : Set H, MeasurableSet B →
          e'.quotientEquiv '' ((Subtype.val : (H ∪ a.increment : Set (Quotient P.relation)) → _) ⁻¹'
            QuotientRetraction.extend oldLaws₀ c₀ B) =
          (Subtype.val : (K ∪ N : Set (Quotient R.relation)) → _) ⁻¹'
            QuotientRetraction.extend oldLaws₁ c₁ (old.quotientEquiv '' B)) := by
  let cM (q : a.increment) : T :=
    c₀ ⟨q.val, fun h => Set.disjoint_left.mp a.disjoint_old h q.property⟩
  obtain ⟨N, hN, hNRange, hKN, f, hIncrementLabel, _, _, _, W, c₁', hWRange, hc₁', hBond₁, _,
      hOut, j, hj, hjRight, hjRange⟩ :=
    receivingSuccessor_from_labeled_increment P R hH a.measurable_increment hK a.disjoint_old old
      a.incrementQuotient a.incrementQuotient_apply a.incrementEmbedding cM a.incrementEmbedding_label
      c₁ hc₁ V hVOut hVLabel a.r a.s a.measurable_r a.measurable_s a.section_r
  have hLabels (p : a.increment) (hp : p.val ∈ Hᶜ) (hq : (f.quotientEquiv p).val ∈ Kᶜ) :
      c₁ ⟨(f.quotientEquiv p).val, hq⟩ = c₀ ⟨p.val, hp⟩ := hIncrementLabel p
  obtain ⟨hAbsorb₀, hAbsorb₁, hCore⟩ := QuotientRetraction.pastedSuccessor_coherence
    hH hK a.disjoint_old hKN old f a.sampler a.measurable_sampler c₀ hc₀ c₁ hc₁ a.label c₁'
    a.r a.factor_label hBond₁ oldLaws₀ oldLaws₁ hZero₀ hZero₁ hMatch a.sampler_old_label hLabels
  exact ⟨N, hN, hNRange, hKN, f, W, c₁', hWRange, hc₁', hBond₁, hOut, ⟨j, hj, hjRight, hjRange⟩,
    ClasswiseBorelPieceEquivalence.measurable_pasteIncrementSampler hH hK a.disjoint_old hKN
      old f a.sampler a.measurable_sampler,
    ClasswiseBorelPieceEquivalence.pasteIncrementSampler_mem_increment hH hK a.disjoint_old hKN
      old f a.sampler,
    ClasswiseBorelPieceEquivalence.pasteIncrementSampler_reduces hH hK a.disjoint_old hKN
      old f a.sampler a.sampler_reduces,
    fun d _ hB => ClasswiseBorelPieceEquivalence.pasteIncrementSampler_coreCantorLaw_image
      hH hK a.disjoint_old hKN old f a.sampler a.measurable_sampler d hB,
    a.fixes_test, hAbsorb₀, hAbsorb₁, hCore⟩

end Papers.DixmierSpectra260926319v2.Certificate
