module

public import Papers.DixmierSpectra260926319v2.Certificate.ActiveSuccessorIncrement
public import Papers.DixmierSpectra260926319v2.Certificate.AmbientSuccessorLabelsAndTests
public import Papers.DixmierSpectra260926319v2.Certificate.RestrictClasswiseReservoir
public import Papers.DixmierSpectra260926319v2.Certificate.SuccessorTestFixing

/-!
# The active successor on the whole presenting space

Use the already refined topology to construct the increment on the old
residual. Transport the increment, sampler, label, and untouched
reservoir to the whole quotient. The labeled increment embedding is
then available for the receiving construction.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

local notation "P₀" => parametrizedEventualEqualityPresentation
local notation "Cantor" => (ℕ → Bool)

/-- The active data in the original quotient after adjoining one increment. -/
structure ActiveAmbientSuccessorData
    {X T D : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace D] [StandardBorelSpace D]
    (P : BorelQuotientPresentation X) (H A : Set (Quotient P.relation))
    (oldLabel : (Hᶜ : Set (Quotient P.relation)) → T) where
  increment : Set (Quotient P.relation)
  measurable_increment : MeasurableSet increment
  disjoint_old : Disjoint H increment
  incrementQuotient :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' increment : Set X) :=
      (P.measurable_quotientMap measurable_increment).standardBorel
    Quotient (P.restrict (P.measurable_quotientMap measurable_increment)).relation ≃ᵐ increment
  incrementQuotient_apply :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' increment : Set X) :=
      (P.measurable_quotientMap measurable_increment).standardBorel
    ∀ x, incrementQuotient
      ((P.restrict (P.measurable_quotientMap measurable_increment)).quotientMap x) =
      pieceQuotientMap P increment x
  incrementEmbedding :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' increment : Set X) :=
      (P.measurable_quotientMap measurable_increment).standardBorel
    ClasswiseBorelEmbedding (P.restrict (P.measurable_quotientMap measurable_increment)) (P₀ T)
  incrementEmbedding_label :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' increment : Set X) :=
      (P.measurable_quotientMap measurable_increment).standardBorel
    ∀ q, parametrizedE0Label T (incrementEmbedding.map q) =
      oldLabel ⟨(incrementQuotient q).val, fun h =>
        Set.disjoint_left.mp disjoint_old h (incrementQuotient q).property⟩
  r : D → T
  measurable_r : Measurable r
  s : T → D
  measurable_s : Measurable s
  section_r : Function.RightInverse s r
  label : ((H ∪ increment)ᶜ : Set (Quotient P.relation)) → D
  measurable_label : Measurable label
  factor_label : ∀ q, r (label q) = oldLabel ⟨q.val, fun h => q.property (Or.inl h)⟩
  reservoir : ClasswiseBorelEmbedding (P₀ D) P
  reservoir_outside : ∀ q, reservoir.map q ∉ H ∪ increment
  reservoir_label : ∀ q, label ⟨reservoir.map q, reservoir_outside q⟩ = parametrizedE0Label D q
  labelSection : D → ((H ∪ increment)ᶜ : Set (Quotient P.relation))
  measurable_labelSection : Measurable labelSection
  section_label : Function.RightInverse labelSection label
  section_in_reservoir : ∀ t, (labelSection t).val ∈ range reservoir.map
  sampler : D × Cantor → (P.quotientMap ⁻¹' increment : Set X)
  measurable_sampler : Measurable sampler
  sampler_old_label : ∀ t a, ∃ hp : P.quotientMap (sampler (t, a)).val ∈ Hᶜ,
    oldLabel ⟨P.quotientMap (sampler (t, a)).val, hp⟩ = r t
  sampler_reduces : ∀ t a b, pieceQuotientMap P increment (sampler (t, a)) =
    pieceQuotientMap P increment (sampler (t, b)) ↔ beckerKechrisE0 a b
  fixes_test : QuotientRetraction.extend
    (coreCantorLaw P (H ∪ increment) (includeIncrementSampler P H sampler)) label
    ((Subtype.val : (H ∪ increment : Set (Quotient P.relation)) → _) ⁻¹' A) = A

variable {G X T : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] [SeparableSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
  [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [MeasurableSpace T] [StandardBorelSpace T] [TopologicalSpace T] [T1Space T] [BorelSpace T]

/-- Assemble the entire active side in the whole quotient once the
retained topology makes the old residual, old label and new test
compatible with the closure construction. -/
theorem activeAmbientSuccessor_of_clopenResidual_with_closure_and_capture
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hSmul : ∀ (g : G) (x : X), P.relation.r x (g • x))
    {H A : Set (Quotient P.relation)} (hH : MeasurableSet H) (hA : MeasurableSet A)
    (hClopenRes : IsClopen (P.quotientMap ⁻¹' Hᶜ)) (hClopenTest : IsClopen (P.quotientMap ⁻¹' A))
    (oldLabel : (Hᶜ : Set (Quotient P.relation)) → T) (hOldLabel : Measurable oldLabel)
    (hContinuous : Continuous (fun x : (P.quotientMap ⁻¹' Hᶜ : Set X) =>
      oldLabel ⟨P.quotientMap x.val, x.property⟩))
    (V : ClasswiseBorelEmbedding (P₀ T) P) (hVOut : ∀ q, V.map q ∉ H)
    (hVLabel : ∀ q, oldLabel ⟨V.map q, hVOut q⟩ = parametrizedE0Label T q) :
    let U := activeResidualSubMulAction P H hSmul
    letI : PolishSpace U := activeResidual_polish P H hSmul hClopenRes
    letI : ContinuousSMul G U := continuousSMul_subMulAction U
    let K' := K.restrictToSubMulAction U
    let D := GoodOrbitClosure G (inferInstance : TopologicalSpace U)
    letI : StandardBorelSpace D := standardBorelSpace_goodOrbitClosure K'
    ∃ data : ActiveAmbientSuccessorData (D := D) P H A oldLabel,
      (∀ (x : U) (hx : P.quotientMap x.val ∈ (H ∪ data.increment)ᶜ),
        (data.label ⟨P.quotientMap x.val, hx⟩).val = closure (MulAction.orbit G x)) ∧
      ∀ x : X, x ∈ locallyClosedOrbitLocus G → P.quotientMap x ∈ H ∪ data.increment := by
  let U := activeResidualSubMulAction P H hSmul
  letI : PolishSpace U := activeResidual_polish P H hSmul hClopenRes
  letI : ContinuousSMul G U := continuousSMul_subMulAction U
  let Umeas := P.measurable_quotientMap hH.compl
  letI : StandardBorelSpace U := Umeas.standardBorel
  letI : BorelSpace U := Subtype.borelSpace (fun x : X => x ∈ P.quotientMap ⁻¹' Hᶜ)
  let K' := K.restrictToSubMulAction U
  let D := GoodOrbitClosure G (inferInstance : TopologicalSpace U)
  letI : StandardBorelSpace D := standardBorelSpace_goodOrbitClosure K'
  letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) := Umeas.standardBorel
  let R : BorelQuotientPresentation U := P.restrict Umeas
  let i : ClasswiseBorelEmbedding R P := residualInclusion P H hH
  have hiRange : range i.map = Hᶜ := residualInclusion_range P H hH
  let toOld (q : Quotient R.relation) : (Hᶜ : Set (Quotient P.relation)) :=
    ⟨i.map q, by
      rw [← hiRange]
      exact mem_range_self q⟩
  have hToOld : Measurable toOld := i.map_embedding.measurable.subtype_mk
  let cOld := oldLabel ∘ toOld
  have hcOld : Measurable cOld := hOldLabel.comp hToOld
  have hSameOld : cOld ∘ R.quotientMap = fun x : U =>
      oldLabel ⟨P.quotientMap x.val, x.property⟩ :=
    funext fun x => congrArg oldLabel (Subtype.ext (residualInclusion_map_quotientMap P H hH x))
  have hContinuous' : Continuous (cOld ∘ R.quotientMap) := hSameOld.symm ▸ hContinuous
  have hRangeV : range V.map ⊆ Hᶜ := by
    rintro _ ⟨q, rfl⟩
    exact hVOut q
  let V' : ClasswiseBorelEmbedding (P₀ T) R := V.restrictTarget hH.compl hRangeV
  have hVLabel' (q : Quotient (P₀ T).relation) : cOld (V'.map q) = parametrizedE0Label T q :=
    (congrArg oldLabel (Subtype.ext (V.restrictTarget_map hH.compl hRangeV q))).trans (hVLabel q)
  have hOrbit' (x y : U) : R.relation.r x y ↔ y ∈ MulAction.orbit G x :=
    activeResidual_quotientOrbit P H hSmul hH hOrbit x y
  obtain ⟨_, W, M, hIncrement, hM, ⟨f, hf, hReduce⟩, r, s, c, hr, hs, hSection, hc, hFactor, hClosure,
      ⟨hOutW, hOnW⟩, ⟨j, hj, hjRight, hjRange⟩, κ, hκ, _, hκClosure, hκOld, hκReduce⟩ :=
    exists_activeSuccessorIncrement (X := U) R K' hOrbit' cOld hcOld hContinuous' V' hVLabel'
  let L := i.map '' M
  obtain ⟨hL, hDisjoint, ⟨f', hf', hReduce'⟩, ⟨e, he⟩, κ', hκ', hVals⟩ :=
    liftActiveIncrementToAmbient P H hH M hM f hf hReduce κ hκ
  obtain ⟨hc', hFactor', ⟨hOutW', hOnW'⟩, j', hj', hjRight', hjRange'⟩ :=
    liftActiveResidualLabel P H hH oldLabel e he c hc r hFactor W hOutW hOnW j hj hjRight hjRange
  let A' := i.map ⁻¹' A
  have hClopenTest' : IsClopen (R.quotientMap ⁻¹' A') := by
    have hPre : R.quotientMap ⁻¹' A' = (Subtype.val : U → X) ⁻¹' (P.quotientMap ⁻¹' A) := by
      ext x
      change i.map (R.quotientMap x) ∈ A ↔ P.quotientMap x.val ∈ A
      have hx : i.map (R.quotientMap x) = P.quotientMap x.val :=
        residualInclusion_map_quotientMap P H hH x
      rw [hx]
    rw [hPre]
    exact hClopenTest.preimage continuous_subtype_val
  have hFixed := extend_preimage_eq_of_clopenTest_and_closureSampler R hOrbit'
    (i.map_embedding.measurable hA) hClopenTest' c Subtype.val hClosure κ hκ hκClosure
  let labelL (q : L) : T :=
    oldLabel ⟨q.val, fun h => Set.disjoint_left.mp hDisjoint h q.property⟩
  have hLabelL : Measurable labelL := hOldLabel.comp measurable_subtype_coe.subtype_mk
  have hAction : Measurable (fun p : G × X => p.1 • p.2) :=
    (continuous_smul : Continuous fun p : G × X => p.1 • p.2).measurable
  obtain ⟨equivL, hEquivL, I, _, hI⟩ :=
    labeledOrbitPieceEssentiallyHyperfinite_reservoir hAction P hOrbit L hL labelL hLabelL f' hf' hReduce'
  refine ⟨{ increment := L
            measurable_increment := hL
            disjoint_old := hDisjoint
            incrementQuotient := equivL
            incrementQuotient_apply := hEquivL
            incrementEmbedding := I
            incrementEmbedding_label := hI
            r := r
            measurable_r := hr
            s := s
            measurable_s := hs
            section_r := hSection
            label := c ∘ e.symm
            measurable_label := hc'
            factor_label := hFactor'
            reservoir := i.comp W
            reservoir_outside := hOutW'
            reservoir_label := hOnW'
            labelSection := j'
            measurable_labelSection := hj'
            section_label := hjRight'
            section_in_reservoir := hjRange'
            sampler := κ'
            measurable_sampler := hκ'
            sampler_old_label := ?_
            sampler_reduces := ?_
            fixes_test := liftFixedSuccessorTest P H hH hA e he c κ hκ κ' hκ' hVals hFixed }, ?_, ?_⟩
  · intro t a
    have heq : i.map (R.quotientMap (κ (t, a)).val) = P.quotientMap (κ' (t, a)).val :=
      (residualInclusion_map_quotientMap P H hH (κ (t, a)).val).trans
        (congrArg P.quotientMap (hVals (t, a))).symm
    have hp : P.quotientMap (κ' (t, a)).val ∈ Hᶜ :=
      heq ▸ (toOld (R.quotientMap (κ (t, a)).val)).property
    exact ⟨hp, (congrArg oldLabel (Subtype.ext heq)).symm.trans (hκOld t a)⟩
  · intro t a b
    have heq (u : Cantor) : i.map (R.quotientMap (κ (t, u)).val) = P.quotientMap (κ' (t, u)).val :=
      (residualInclusion_map_quotientMap P H hH (κ (t, u)).val).trans
        (congrArg P.quotientMap (hVals (t, u))).symm
    calc
      _ ↔ P.quotientMap (κ' (t, a)).val = P.quotientMap (κ' (t, b)).val := by
        constructor
        · exact congrArg Subtype.val
        · intro h
          apply Subtype.ext
          exact h
      _ ↔ beckerKechrisE0 a b := by
        rw [← heq a, ← heq b, i.map_embedding.injective.eq_iff]
        exact hκReduce t a b
  · intro x hx
    change (c (e.symm ⟨P.quotientMap x.val, hx⟩)).val = closure (MulAction.orbit G x)
    have hxLocal : R.quotientMap x ∈ Mᶜ := by
      intro hxM
      exact hx (Or.inr ⟨R.quotientMap x, hxM,
        residualInclusion_map_quotientMap P H hH x⟩)
    have hE : e ⟨R.quotientMap x, hxLocal⟩ = ⟨P.quotientMap x.val, hx⟩ :=
      Subtype.ext ((he _).trans (residualInclusion_map_quotientMap P H hH x))
    rw [← hE, e.symm_apply_apply]
    exact hClosure x hxLocal
  · intro x hx
    by_cases hxH : P.quotientMap x ∈ H
    · exact Or.inl hxH
    · let xU : U := ⟨x, hxH⟩
      have hOrbitPreimage :
          (Subtype.val : U → X) ⁻¹' MulAction.orbit G x = MulAction.orbit G xU := by
        ext y
        exact (mem_orbit_subMulAction_iff U xU y).symm
      have hxLocal : xU ∈ locallyClosedOrbitLocus G := by
        change IsLocallyClosed (MulAction.orbit G xU)
        rw [← hOrbitPreimage]
        exact (show IsLocallyClosed (MulAction.orbit G x) from hx).preimage continuous_subtype_val
      have hxM : R.quotientMap xU ∈ M := by
        rw [hIncrement]
        exact Or.inl ⟨xU, hxLocal, rfl⟩
      exact Or.inr ⟨R.quotientMap xU, hxM, residualInclusion_map_quotientMap P H hH xU⟩

/-- The active successor with the original residual closure identity interface. -/
theorem activeAmbientSuccessor_of_clopenResidual_with_closure
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hSmul : ∀ (g : G) (x : X), P.relation.r x (g • x))
    {H A : Set (Quotient P.relation)} (hH : MeasurableSet H) (hA : MeasurableSet A)
    (hClopenRes : IsClopen (P.quotientMap ⁻¹' Hᶜ)) (hClopenTest : IsClopen (P.quotientMap ⁻¹' A))
    (oldLabel : (Hᶜ : Set (Quotient P.relation)) → T) (hOldLabel : Measurable oldLabel)
    (hContinuous : Continuous (fun x : (P.quotientMap ⁻¹' Hᶜ : Set X) =>
      oldLabel ⟨P.quotientMap x.val, x.property⟩))
    (V : ClasswiseBorelEmbedding (P₀ T) P) (hVOut : ∀ q, V.map q ∉ H)
    (hVLabel : ∀ q, oldLabel ⟨V.map q, hVOut q⟩ = parametrizedE0Label T q) :
    let U := activeResidualSubMulAction P H hSmul
    letI : PolishSpace U := activeResidual_polish P H hSmul hClopenRes
    letI : ContinuousSMul G U := continuousSMul_subMulAction U
    let K' := K.restrictToSubMulAction U
    let D := GoodOrbitClosure G (inferInstance : TopologicalSpace U)
    letI : StandardBorelSpace D := standardBorelSpace_goodOrbitClosure K'
    ∃ data : ActiveAmbientSuccessorData (D := D) P H A oldLabel,
      ∀ (x : U) (hx : P.quotientMap x.val ∈ (H ∪ data.increment)ᶜ),
        (data.label ⟨P.quotientMap x.val, hx⟩).val = closure (MulAction.orbit G x) := by
  obtain ⟨data, hClosure, _⟩ :=
    activeAmbientSuccessor_of_clopenResidual_with_closure_and_capture P K hOrbit hSmul hH hA hClopenRes
      hClopenTest oldLabel hOldLabel hContinuous V hVOut hVLabel
  exact ⟨data, hClosure⟩


/-- The active successor data, with the same public interface for callers that only need existence. -/
theorem activeAmbientSuccessor_of_clopenResidual
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hSmul : ∀ (g : G) (x : X), P.relation.r x (g • x))
    {H A : Set (Quotient P.relation)} (hH : MeasurableSet H) (hA : MeasurableSet A)
    (hClopenRes : IsClopen (P.quotientMap ⁻¹' Hᶜ)) (hClopenTest : IsClopen (P.quotientMap ⁻¹' A))
    (oldLabel : (Hᶜ : Set (Quotient P.relation)) → T) (hOldLabel : Measurable oldLabel)
    (hContinuous : Continuous (fun x : (P.quotientMap ⁻¹' Hᶜ : Set X) =>
      oldLabel ⟨P.quotientMap x.val, x.property⟩))
    (V : ClasswiseBorelEmbedding (P₀ T) P) (hVOut : ∀ q, V.map q ∉ H)
    (hVLabel : ∀ q, oldLabel ⟨V.map q, hVOut q⟩ = parametrizedE0Label T q) :
    let U := activeResidualSubMulAction P H hSmul
    letI : PolishSpace U := activeResidual_polish P H hSmul hClopenRes
    letI : ContinuousSMul G U := continuousSMul_subMulAction U
    let K' := K.restrictToSubMulAction U
    let D := GoodOrbitClosure G (inferInstance : TopologicalSpace U)
    letI : StandardBorelSpace D := standardBorelSpace_goodOrbitClosure K'
    Nonempty (ActiveAmbientSuccessorData (D := D) P H A oldLabel) := by
  obtain ⟨data, _⟩ :=
    activeAmbientSuccessor_of_clopenResidual_with_closure P K hOrbit hSmul hH hA hClopenRes
      hClopenTest oldLabel hOldLabel hContinuous V hVOut hVLabel
  exact ⟨data⟩

end Papers.DixmierSpectra260926319v2.Certificate
