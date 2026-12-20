module

public import Papers.DixmierSpectra260926319v2.Certificate.AmbientSuccessorTransport
public import Papers.DixmierSpectra260926319v2.Certificate.PastedSuccessorCoreKernels
public import Papers.DixmierSpectra260926319v2.Certificate.ReservoirComparison

/-!
# Transport of the active label and fixed test

The active label and untouched reservoir move along the new residual
equivalence. On every test, the two Bernoulli laws evaluate exactly the
same event of the Cantor sampler.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set

variable {X D : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace D]
    (P : BorelQuotientPresentation X) (H : Set (Quotient P.relation)) (hH : MeasurableSet H)

local notation "Pᵣ" => P.restrict (P.measurable_quotientMap hH.compl)
local notation "i" => residualInclusion P H hH
local notation "P₀" => parametrizedEventualEqualityPresentation

/-- Transport the local new label, its reservoir, and the section through
the exact residual equivalence. -/
theorem liftActiveResidualLabel [StandardBorelSpace D]
    {T : Type*} (oldLabel : (Hᶜ : Set (Quotient P.relation)) → T) :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) :=
      (P.measurable_quotientMap hH.compl).standardBorel
    ∀ {M : Set (Quotient (Pᵣ).relation)} {L : Set (Quotient P.relation)}
      (e : (Mᶜ : Set (Quotient (Pᵣ).relation)) ≃ᵐ ((H ∪ L)ᶜ : Set (Quotient P.relation)))
      (he : ∀ q, (e q).val = (i).map q.val)
      (c : (Mᶜ : Set (Quotient (Pᵣ).relation)) → D) (hc : Measurable c) (r : D → T)
      (hFactor : ∀ q, r (c q) = oldLabel
        ⟨(i).map q.val, (le_of_eq (residualInclusion_range P H hH)) (mem_range_self q.val)⟩)
      (W : ClasswiseBorelEmbedding (P₀ D) Pᵣ) (hOut : ∀ q, W.map q ∉ M)
      (hOn : ∀ q, c ⟨W.map q, hOut q⟩ = parametrizedE0Label D q)
      (j : D → (Mᶜ : Set (Quotient (Pᵣ).relation))) (hj : Measurable j)
      (hjRight : Function.RightInverse j c) (hjRange : ∀ t, (j t).val ∈ range W.map),
    let c' := c ∘ e.symm
    let W' := (i).comp W
    Measurable c' ∧
      (∀ q, r (c' q) = oldLabel ⟨q.val, fun h => q.property (Or.inl h)⟩) ∧
      (∃ hOut' : ∀ q, W'.map q ∉ H ∪ L,
        ∀ q, c' ⟨W'.map q, hOut' q⟩ = parametrizedE0Label D q) ∧
      ∃ j' : D → ((H ∪ L)ᶜ : Set (Quotient P.relation)),
        Measurable j' ∧ Function.RightInverse j' c' ∧ ∀ t, (j' t).val ∈ range W'.map := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) :=
    (P.measurable_quotientMap hH.compl).standardBorel
  intro M L e he c hc r hFactor W hOut hOn j hj hjRight hjRange
  let c' := c ∘ e.symm
  let W' := (i).comp W
  have hFactor' (q : ((H ∪ L)ᶜ : Set (Quotient P.relation))) :
      r (c' q) = oldLabel ⟨q.val, fun h => q.property (Or.inl h)⟩ := by
    have hq : (i).map (e.symm q).val = q.val :=
      (he (e.symm q)).symm.trans (congrArg Subtype.val (e.apply_symm_apply q))
    exact (hFactor (e.symm q)).trans (congrArg oldLabel (Subtype.ext hq))
  have hOut' (q : Quotient (P₀ D).relation) : W'.map q ∉ H ∪ L := by
    change (i).map (W.map q) ∉ H ∪ L
    rw [← he ⟨W.map q, hOut q⟩]
    exact (e ⟨W.map q, hOut q⟩).property
  have hOn' (q : Quotient (P₀ D).relation) :
      c' ⟨W'.map q, hOut' q⟩ = parametrizedE0Label D q := by
    have heq : e ⟨W.map q, hOut q⟩ = ⟨W'.map q, hOut' q⟩ :=
      Subtype.ext (he ⟨W.map q, hOut q⟩)
    change c (e.symm ⟨W'.map q, hOut' q⟩) = _
    rw [← heq, MeasurableEquiv.symm_apply_apply]
    exact hOn q
  refine ⟨hc.comp e.symm.measurable, hFactor', ⟨hOut', hOn'⟩, e ∘ j, e.measurable.comp hj, ?_, ?_⟩
  · intro t
    change c (e.symm (e (j t))) = t
    rw [MeasurableEquiv.symm_apply_apply]
    exact hjRight t
  · intro t
    obtain ⟨q, hq⟩ := hjRange t
    exact ⟨q, (congrArg (i).map hq).trans (he (j t)).symm⟩

/-- A test fixed in the old residual quotient is also fixed in the whole
quotient by the transported sampler and new residual label. -/
theorem liftFixedSuccessorTest :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) :=
      (P.measurable_quotientMap hH.compl).standardBorel
    ∀ {M : Set (Quotient (Pᵣ).relation)} {L A : Set (Quotient P.relation)}
      (hA : MeasurableSet A)
      (e : (Mᶜ : Set (Quotient (Pᵣ).relation)) ≃ᵐ ((H ∪ L)ᶜ : Set (Quotient P.relation)))
      (he : ∀ q, (e q).val = (i).map q.val)
      (c : (Mᶜ : Set (Quotient (Pᵣ).relation)) → D)
      (κ : D × (ℕ → Bool) → ((Pᵣ).quotientMap ⁻¹' M : Set (P.quotientMap ⁻¹' Hᶜ : Set X)))
      (hκ : Measurable κ)
      (κ' : D × (ℕ → Bool) → (P.quotientMap ⁻¹' L : Set X)) (hκ' : Measurable κ')
      (hVals : ∀ z, (κ' z).val = (κ z).val.val)
      (hFixed : QuotientRetraction.extend (coreCantorLaw Pᵣ M κ) c
        ((Subtype.val : M → Quotient (Pᵣ).relation) ⁻¹' ((i).map ⁻¹' A)) = (i).map ⁻¹' A),
    QuotientRetraction.extend (coreCantorLaw P (H ∪ L) (includeIncrementSampler P H κ'))
      (c ∘ e.symm) ((Subtype.val : (H ∪ L : Set (Quotient P.relation)) → _) ⁻¹' A) = A := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) :=
    (P.measurable_quotientMap hH.compl).standardBorel
  intro M L A hA e he c κ hκ κ' hκ' hVals hFixed
  let B := (Subtype.val : M → Quotient (Pᵣ).relation) ⁻¹' ((i).map ⁻¹' A)
  let B' := (Subtype.val : (H ∪ L : Set (Quotient P.relation)) → _) ⁻¹' A
  have hB : MeasurableSet B := measurable_subtype_coe ((i).map_embedding.measurable hA)
  have hB' : MeasurableSet B' := measurable_subtype_coe hA
  let κ'' := includeIncrementSampler P H κ'
  have hSame (t : D) :
      coreCantorLaw P (H ∪ L) κ'' t B' = coreCantorLaw Pᵣ M κ t B := by
    let u := fun a : ℕ → Bool => pieceQuotientMap Pᵣ M (κ (t, a))
    let v := fun a : ℕ → Bool => pieceQuotientMap P (H ∪ L) (κ'' (t, a))
    have hu : Measurable u := (measurable_pieceQuotientMap Pᵣ M).comp
      (hκ.comp (measurable_const.prodMk measurable_id))
    have hv : Measurable v := (measurable_pieceQuotientMap P (H ∪ L)).comp
      ((measurable_includeIncrementSampler P H κ' hκ').comp (measurable_const.prodMk measurable_id))
    change fairCantorProbability.map v B' = fairCantorProbability.map u B
    rw [Measure.map_apply hv hB', Measure.map_apply hu hB]
    have hPreimage : v ⁻¹' B' = u ⁻¹' B := by
      ext a
      change P.quotientMap (κ' (t, a)).val ∈ A ↔
        (i).map ((Pᵣ).quotientMap (κ (t, a)).val) ∈ A
      rw [hVals, residualInclusion_map_quotientMap P H hH]
    rw [hPreimage]
  apply QuotientRetraction.extend_preimage_eq_of_law
  intro q
  let x := e.symm q
  have hQ : (i).map x.val = q.val :=
    (he x).symm.trans (congrArg Subtype.val (e.apply_symm_apply q))
  change coreCantorLaw P (H ∪ L) κ'' (c x) B' = 1 ↔ q.val ∈ A
  calc
    _ ↔ coreCantorLaw Pᵣ M κ (c x) B = 1 := by rw [hSame]
    _ ↔ x.val ∈ QuotientRetraction.extend (coreCantorLaw Pᵣ M κ) c B :=
      (QuotientRetraction.mem_extend_outside (coreCantorLaw Pᵣ M κ) c B x).symm
    _ ↔ q.val ∈ A := by
      rw [show QuotientRetraction.extend (coreCantorLaw Pᵣ M κ) c B = (i).map ⁻¹' A from hFixed]
      change (i).map x.val ∈ A ↔ q.val ∈ A
      rw [hQ]

end Papers.DixmierSpectra260926319v2.Certificate
