module

public import Papers.DixmierSpectra260926319v2.Certificate.PastedSuccessorCoreKernels
public import Papers.DixmierSpectra260926319v2.Certificate.SuccessorCoreMatching
public import Papers.DixmierSpectra260926319v2.Certificate.SuccessorRangeAbsorption

/-!
# Coherence for the pasted successor cores

The support of the two actual new samplers gives range absorption.
The pasted equivalence extends the earlier equivalence and preserves
old labels on its increment, so it also matches the old events.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.QuotientRetraction

open MeasureTheory Set

variable {X Y S T : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace T]

/-- The two whole-quotient range absorption identities and the core
matching identity for the pasted successor. -/
theorem pastedSuccessor_coherence
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    {H M : Set (Quotient P.relation)} {K N : Set (Quotient R.relation)}
    (hH : MeasurableSet H) (hK : MeasurableSet K) (hHM : Disjoint H M) (hKN : Disjoint K N)
    (e : ClasswiseBorelPieceEquivalence P R H K) (f : ClasswiseBorelPieceEquivalence P R M N)
    (κ : T × (ℕ → Bool) → (P.quotientMap ⁻¹' M : Set X)) (hκ : Measurable κ)
    (c₀ : (Hᶜ : Set (Quotient P.relation)) → S) (hc₀ : Measurable c₀)
    (c₁ : (Kᶜ : Set (Quotient R.relation)) → S) (hc₁ : Measurable c₁)
    (c₀' : ((H ∪ M)ᶜ : Set (Quotient P.relation)) → T)
    (c₁' : ((K ∪ N)ᶜ : Set (Quotient R.relation)) → T)
    (r : T → S)
    (hBond₀ : ∀ q, r (c₀' q) = c₀ ⟨q.val, fun h => q.property (Or.inl h)⟩)
    (hBond₁ : ∀ q, r (c₁' q) = c₁ ⟨q.val, fun h => q.property (Or.inl h)⟩)
    (oldLaws₀ : S → Measure H) (oldLaws₁ : S → Measure K)
    (hZero₀ : ∀ s, IsZeroOneMeasure (oldLaws₀ s)) (hZero₁ : ∀ s, IsZeroOneMeasure (oldLaws₁ s))
    (hMatch : ∀ s (B : Set H), MeasurableSet B →
      oldLaws₁ s (e.quotientEquiv '' B) = oldLaws₀ s B)
    (hSamples : ∀ t a, ∃ hp : P.quotientMap (κ (t, a)).val ∈ Hᶜ,
      c₀ ⟨P.quotientMap (κ (t, a)).val, hp⟩ = r t)
    (hLabels : ∀ (p : M) (hp : p.val ∈ Hᶜ) (hq : (f.quotientEquiv p).val ∈ Kᶜ),
      c₁ ⟨(f.quotientEquiv p).val, hq⟩ = c₀ ⟨p.val, hp⟩) :
    let e' := ClasswiseBorelPieceEquivalence.paste hH hK hHM hKN e f
    let ν₀ := coreCantorLaw P (H ∪ M) (includeIncrementSampler P H κ)
    let ν₁ := coreCantorLaw R (K ∪ N)
      (ClasswiseBorelPieceEquivalence.pasteIncrementSampler hH hK hHM hKN e f κ)
    (∀ B : Set H,
      extend ν₀ c₀' ((Subtype.val : (H ∪ M : Set (Quotient P.relation)) → _) ⁻¹'
        extend oldLaws₀ c₀ B) = extend oldLaws₀ c₀ B) ∧
    (∀ B : Set K,
      extend ν₁ c₁' ((Subtype.val : (K ∪ N : Set (Quotient R.relation)) → _) ⁻¹'
        extend oldLaws₁ c₁ B) = extend oldLaws₁ c₁ B) ∧
    (∀ B : Set H, MeasurableSet B →
      e'.quotientEquiv '' ((Subtype.val : (H ∪ M : Set (Quotient P.relation)) → _) ⁻¹'
        extend oldLaws₀ c₀ B) =
      (Subtype.val : (K ∪ N : Set (Quotient R.relation)) → _) ⁻¹'
        extend oldLaws₁ c₁ (e.quotientEquiv '' B)) := by
  let e' := ClasswiseBorelPieceEquivalence.paste hH hK hHM hKN e f
  let k₀ := includeIncrementSampler P H κ
  let k₁ := ClasswiseBorelPieceEquivalence.pasteIncrementSampler hH hK hHM hKN e f κ
  let ν₀ := coreCantorLaw P (H ∪ M) k₀
  let ν₁ := coreCantorLaw R (K ∪ N) k₁
  have hProb₀ (t : T) : IsProbabilityMeasure (ν₀ t) := cantorFiberLaw_isProbability
    ((measurable_pieceQuotientMap P (H ∪ M)).comp (measurable_includeIncrementSampler P H κ hκ)) t
  have hProb₁ (t : T) : IsProbabilityMeasure (ν₁ t) := cantorFiberLaw_isProbability
    ((measurable_pieceQuotientMap R (K ∪ N)).comp
      (ClasswiseBorelPieceEquivalence.measurable_pasteIncrementSampler hH hK hHM hKN e f κ hκ)) t
  have hSupport (t : T) :=
    ClasswiseBorelPieceEquivalence.pasteIncrementSampler_ae_oldLabel hH hK hHM hKN e f κ hκ
      c₀ hc₀ c₁ hc₁ r hSamples hLabels t
  refine ⟨extend_preimage_extend_eq_of_successor oldLaws₀ c₀ ν₀ c₀' r subset_union_left
      hZero₀ hProb₀ hBond₀ (fun t => (hSupport t).1),
    extend_preimage_extend_eq_of_successor oldLaws₁ c₁ ν₁ c₁' r subset_union_left
      hZero₁ hProb₁ hBond₁ (fun t => (hSupport t).2), ?_⟩
  intro B hB
  refine image_preimage_extend_eq_of_successor subset_union_left subset_union_left
    e.quotientEquiv.toEquiv e'.quotientEquiv.toEquiv oldLaws₀ c₀ oldLaws₁ c₁
    (ClasswiseBorelPieceEquivalence.paste_quotientEquiv_left hH hK hHM hKN e f) ?_ B
    (fun s => hMatch s B hB)
  intro p hp hp'
  let x : M := ⟨p.val, p.property.resolve_left hp⟩
  have heq : (e'.quotientEquiv p).val = (f.quotientEquiv x).val :=
    congrArg Subtype.val (ClasswiseBorelPieceEquivalence.paste_quotientEquiv_right hH hK hHM hKN e f x)
  have hx' : (f.quotientEquiv x).val ∈ Kᶜ := heq ▸ hp'
  exact (congrArg c₁ (Subtype.ext heq)).trans (hLabels x hp hx')

end Papers.DixmierSpectra260926319v2.Certificate.QuotientRetraction
