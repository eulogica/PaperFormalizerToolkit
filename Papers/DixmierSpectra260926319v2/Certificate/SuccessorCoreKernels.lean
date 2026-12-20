module

public import Papers.DixmierSpectra260926319v2.Certificate.ClasswiseCorePasting
public import Papers.DixmierSpectra260926319v2.Certificate.CantorFiberProbability
public import Papers.DixmierSpectra260926319v2.Certificate.ZeroOneQuotientRetraction

/-!
# Matching Bernoulli laws on two successor cores

Compose the active representative family with the core forward lift.
The induced quotient family is the old family followed by the core
equivalence, so its law is the corresponding pushforward.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set

variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y] [MeasurableSpace T]

theorem measurable_pieceQuotientMap (P : BorelQuotientPresentation X)
    (H : Set (Quotient P.relation)) : Measurable (pieceQuotientMap P H) :=
  (P.measurable_quotientMap.comp measurable_subtype_coe).subtype_mk

/-- The quotient law of the Bernoulli pushforward on the representative
space of a core. -/
noncomputable def coreCantorLaw (P : BorelQuotientPresentation X)
    (H : Set (Quotient P.relation)) (κ : T × (ℕ → Bool) → (P.quotientMap ⁻¹' H : Set X))
    (t : T) : Measure H :=
  cantorFiberLaw (pieceQuotientMap P H ∘ κ) t

theorem coreCantorLaw_properties (P : BorelQuotientPresentation X)
    (H : Set (Quotient P.relation)) (κ : T × (ℕ → Bool) → (P.quotientMap ⁻¹' H : Set X))
    (hκ : Measurable κ)
    (hReduce : ∀ t a b, pieceQuotientMap P H (κ (t, a)) = pieceQuotientMap P H (κ (t, b)) ↔
      beckerKechrisE0 a b) :
    (∀ t, IsProbabilityMeasure (coreCantorLaw P H κ t)) ∧
    (∀ t, IsZeroOneMeasure (coreCantorLaw P H κ t)) ∧
    (∀ t x, coreCantorLaw P H κ t {x} = 0) ∧
    (∀ B, MeasurableSet B → Measurable (fun t => coreCantorLaw P H κ t B)) := by
  have hf := (measurable_pieceQuotientMap P H).comp hκ
  letI := measurableSingletonClass_quotient P
  exact ⟨cantorFiberLaw_isProbability hf,
    cantorFiberLaw_isZeroOne hf (fun t a b => (hReduce t a b).2),
    cantorFiberLaw_singleton hf (fun t a b => (hReduce t a b).1),
    fun _ hB => measurable_cantorFiberLaw_apply hf hB⟩

/-- Each core law vanishes on measurable events with a measurable
one-to-one classification by a countably separated space. -/
theorem coreCantorLaw_smoothNull (P : BorelQuotientPresentation X)
    (H : Set (Quotient P.relation)) (κ : T × (ℕ → Bool) → (P.quotientMap ⁻¹' H : Set X))
    (hκ : Measurable κ)
    (hReduce : ∀ t a b, pieceQuotientMap P H (κ (t, a)) = pieceQuotientMap P H (κ (t, b)) ↔
      beckerKechrisE0 a b) (t : T) {B : Set H} (hB : MeasurableSet B)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
    (g : B → Z) (hg : Measurable g) (hInj : Function.Injective g) :
    coreCantorLaw P H κ t B = 0 := by
  obtain ⟨hProb, hZeroOne, hNull, _⟩ := coreCantorLaw_properties P H κ hκ hReduce
  letI := hProb t
  letI := hZeroOne t
  exact QuotientRetraction.measure_eq_zero_of_measurable_injection (hNull t) hB g hg hInj

/-- Pointwise old-label preservation of the representative family gives the
almost-everywhere support condition for successor range absorption. -/
theorem coreCantorLaw_ae_oldLabel
    (P : BorelQuotientPresentation X) {H K : Set (Quotient P.relation)} (hH : MeasurableSet H)
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (c : (Hᶜ : Set (Quotient P.relation)) → S) (hc : Measurable c) (r : T → S)
    (κ : T × (ℕ → Bool) → (P.quotientMap ⁻¹' K : Set X)) (hκ : Measurable κ)
    (hSamples : ∀ t a, ∃ hp : P.quotientMap (κ (t, a)).val ∈ Hᶜ,
      c ⟨P.quotientMap (κ (t, a)).val, hp⟩ = r t)
    (t : T) : ∀ᵐ p ∂coreCantorLaw P K κ t, ∃ hp : p.val ∈ Hᶜ, c ⟨p.val, hp⟩ = r t := by
  let A := c ⁻¹' ({r t} : Set S)
  have hA : MeasurableSet A := hc (measurableSet_singleton (r t))
  let D := (Subtype.val : (Hᶜ : Set (Quotient P.relation)) → Quotient P.relation) '' A
  have hD : MeasurableSet D :=
    (MeasurableEmbedding.subtype_coe hH.compl).measurableSet_image.mpr hA
  have hGood : MeasurableSet {p : K | ∃ hp : p.val ∈ Hᶜ, c ⟨p.val, hp⟩ = r t} := by
    have hEq : {p : K | ∃ hp : p.val ∈ Hᶜ, c ⟨p.val, hp⟩ = r t} =
        (Subtype.val : K → Quotient P.relation) ⁻¹' D := by
      ext p
      change (∃ hp : p.val ∈ Hᶜ, c ⟨p.val, hp⟩ = r t) ↔ p.val ∈ D
      constructor
      · rintro ⟨hp, hValue⟩
        exact ⟨⟨p.val, hp⟩, mem_singleton_iff.mpr hValue, rfl⟩
      · rintro ⟨q, hq, hqp⟩
        have hp : p.val ∈ Hᶜ := hqp ▸ q.property
        have hSubtype : (⟨p.val, hp⟩ : (Hᶜ : Set (Quotient P.relation))) = q :=
          Subtype.ext hqp.symm
        exact ⟨hp, (congrArg c hSubtype).trans (mem_singleton_iff.mp hq)⟩
    rw [hEq]
    exact measurable_subtype_coe hD
  have hf : Measurable (fun a : ℕ → Bool => pieceQuotientMap P K (κ (t, a))) :=
    (measurable_pieceQuotientMap P K).comp (hκ.comp (measurable_const.prodMk measurable_id))
  unfold coreCantorLaw cantorFiberLaw
  simp only [Function.comp_apply]
  rw [ae_map_iff hf.aemeasurable hGood]
  exact ae_of_all _ (hSamples t)

namespace ClasswiseBorelPieceEquivalence

variable {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    {H : Set (Quotient P.relation)} {K : Set (Quotient R.relation)}
    (e : ClasswiseBorelPieceEquivalence P R H K)
    (κ : T × (ℕ → Bool) → (P.quotientMap ⁻¹' H : Set X))

/-- The Borel forward lift preserves the eventual-equality reduction on
each parameter's fiber. -/
theorem transfer_cantorFiber_reduces
    (hReduce : ∀ t a b, pieceQuotientMap P H (κ (t, a)) = pieceQuotientMap P H (κ (t, b)) ↔
      beckerKechrisE0 a b) (t : T) (a b : ℕ → Bool) :
    pieceQuotientMap R K ((e.forwardLift ∘ κ) (t, a)) =
      pieceQuotientMap R K ((e.forwardLift ∘ κ) (t, b)) ↔ beckerKechrisE0 a b := by
  simp only [Function.comp_apply, e.forward_commutes]
  exact e.quotientEquiv.injective.eq_iff.trans (hReduce t a b)

/-- The quotient law of the transported representative family is the
pushforward of the active law by the core equivalence. -/
theorem map_coreCantorLaw (hκ : Measurable κ) (t : T) :
    (coreCantorLaw P H κ t).map e.quotientEquiv =
      coreCantorLaw R K (e.forwardLift ∘ κ) t := by
  have hf : Measurable (fun a : ℕ → Bool => pieceQuotientMap P H (κ (t, a))) :=
    (measurable_pieceQuotientMap P H).comp (hκ.comp (measurable_const.prodMk measurable_id))
  unfold coreCantorLaw cantorFiberLaw
  simp only [Function.comp_apply]
  rw [Measure.map_map e.quotientEquiv.measurable hf]
  exact congrArg (fun g : (ℕ → Bool) → K => fairCantorProbability.map g)
    (funext fun a => (e.forward_commutes (κ (t, a))).symm)

/-- The two core laws agree on corresponding measurable events. -/
theorem coreCantorLaw_image (hκ : Measurable κ) (t : T) {B : Set H} (hB : MeasurableSet B) :
    coreCantorLaw R K (e.forwardLift ∘ κ) t (e.quotientEquiv '' B) =
      coreCantorLaw P H κ t B := by
  have hImage := e.quotientEquiv.measurableEmbedding.measurableSet_image.mpr hB
  rw [← map_coreCantorLaw e κ hκ t, Measure.map_apply e.quotientEquiv.measurable hImage,
    e.quotientEquiv.injective.preimage_image]

end ClasswiseBorelPieceEquivalence
end Papers.DixmierSpectra260926319v2.Certificate
