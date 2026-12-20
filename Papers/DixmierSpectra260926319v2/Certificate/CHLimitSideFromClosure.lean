module

public import Papers.DixmierSpectra260926319v2.Certificate.AmbientSuccessorTransport
public import Papers.DixmierSpectra260926319v2.Certificate.CHLimitAdjoinCopies
public import Papers.DixmierSpectra260926319v2.Certificate.CHLimitLabelReservoirs
public import Papers.DixmierSpectra260926319v2.Certificate.ClopenResidualClosure
public import Papers.DixmierSpectra260926319v2.Certificate.OrbitRetractionFromCore

/-!
# A limit side from its residual closure identification

The label on the actual union complement is the inverse of the path-to-closure
equivalence applied to the closure of a residual orbit. Both fresh copies
are transported into the ambient quotient by the same residual inclusion.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

local notation "P₀" => parametrizedEventualEqualityPresentation

/-- The two copies over the actual joined residual give ambient limit-side
data with the path label determined by every representative's orbit closure. -/
theorem exists_CHLimitSideData_of_closureEquiv
    {G X T : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace.SeparableSpace G]
    [tX : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
    [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
    [MeasurableSpace T] [StandardBorelSpace T]
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hSmul : ∀ (g : G) (x : X), P.relation.r x (g • x))
    (H : Set (Quotient P.relation)) (hH : MeasurableSet H)
    (hClosed : IsClosed (P.quotientMap ⁻¹' Hᶜ)) :
    let U := activeResidualSubMulAction P H hSmul
    let tU := TopologicalSpace.induced (Subtype.val : U → X) tX
    ∀ (hNoLocal : @locallyClosedOrbitLocus G U _ _ tU = ∅)
      (e : T ≃ᵐ GoodOrbitClosure G tU),
      ∃ data : CHLimitSideData (T := T) P H,
        ∀ (x : U) (C : GoodOrbitClosure G tU),
          C.val = @closure U tU (MulAction.orbit G x) →
          data.label ⟨P.quotientMap x.val, x.property⟩ = e.symm C := by
  dsimp only
  intro hNoLocal e
  let U := activeResidualSubMulAction P H hSmul
  let tU := TopologicalSpace.induced (Subtype.val : U → X) tX
  letI : PolishSpace U := hClosed.polishSpace
  letI : ContinuousSMul G U := continuousSMul_subMulAction U
  letI : StandardBorelSpace U := (P.measurable_quotientMap hH.compl).standardBorel
  letI : BorelSpace U := Subtype.borelSpace (fun x : X => x ∈ P.quotientMap ⁻¹' Hᶜ)
  let R : BorelQuotientPresentation U := P.restrict (P.measurable_quotientMap hH.compl)
  let KU := K.restrictToSubMulAction U
  have hOrbitU (x y : U) : R.relation.r x y ↔ y ∈ MulAction.orbit G x :=
    activeResidual_quotientOrbit P H hSmul hH hOrbit x y
  have hGood (x : U) : x ∉ locallyClosedOrbitLocus G :=
    Set.eq_empty_iff_forall_notMem.mp hNoLocal x
  obtain ⟨c, hc, hcClosure⟩ := exists_measurable_goodOrbitClosureLabel (X := U)
    R ∅ MeasurableSet.empty hOrbitU (fun x _ => hGood x)
  let enter (q : Quotient R.relation) : ((∅ : Set (Quotient R.relation))ᶜ : Set _) :=
    ⟨q, notMem_empty q⟩
  have hEnter : Measurable enter := measurable_id.subtype_mk
  let localClosure : Quotient R.relation → GoodOrbitClosure G tU := c ∘ enter
  have hLocalClosure : Measurable localClosure := hc.comp hEnter
  have hClosure (x : U) :
      (localClosure (R.quotientMap x)).val = closure (MulAction.orbit G x) :=
    hcClosure x (notMem_empty _)
  let i : ClasswiseBorelEmbedding R P := residualInclusion P H hH
  have hiRange : range i.map = Hᶜ := residualInclusion_range P H hH
  let castRange : range i.map ≃ᵐ (Hᶜ : Set (Quotient P.relation)) :=
    { toEquiv := Equiv.setCongr hiRange
      measurable_toFun := measurable_subtype_coe.subtype_mk
      measurable_invFun := measurable_subtype_coe.subtype_mk }
  let qEquiv := i.map_embedding.equivRange.trans castRange
  have hQuotient (x : U) :
      qEquiv (R.quotientMap x) = ⟨P.quotientMap x.val, x.property⟩ := by
    apply Subtype.ext
    change (i.map_embedding.equivRange (R.quotientMap x)).val = P.quotientMap x.val
    exact (congrArg Subtype.val (i.map_embedding.equivRange_apply (R.quotientMap x))).trans
      (residualInclusion_map_quotientMap P H hH x)
  let label : (Hᶜ : Set (Quotient P.relation)) → T :=
    e.symm ∘ localClosure ∘ qEquiv.symm
  have hLabel : Measurable label :=
    e.symm.measurable.comp (hLocalClosure.comp qEquiv.symm.measurable)
  have hLabelClosure (x : U) (C : GoodOrbitClosure G tU)
      (hC : C.val = closure (MulAction.orbit G x)) :
      label ⟨P.quotientMap x.val, x.property⟩ = e.symm C := by
    change e.symm (localClosure (qEquiv.symm ⟨P.quotientMap x.val, x.property⟩)) = _
    rw [← hQuotient x, qEquiv.symm_apply_apply]
    exact congrArg (fun D : GoodOrbitClosure G tU => e.symm D)
      (Subtype.ext ((hClosure x).trans hC.symm))
  obtain ⟨J₀, J₁, hDisjoint, hJ₀, hJ₁⟩ := exists_limitLabelReservoirs (X := U) R KU hOrbitU e
  have hOutside (J : ClasswiseBorelEmbedding (P₀ T) R) (q : Quotient (P₀ T).relation) :
      (i.comp J).map q ∉ H := by
    change i.map (J.map q) ∈ Hᶜ
    rw [← hiRange]
    exact mem_range_self _
  have hCopiesDisjoint : Disjoint (range (i.comp J₀).map) (range (i.comp J₁).map) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨q, hq⟩ ⟨p, hp⟩
    have h : J₀.map q = J₁.map p := i.map_embedding.injective (hq.trans hp.symm)
    exact Set.disjoint_left.mp hDisjoint ⟨q, rfl⟩ ⟨p, h.symm⟩
  have hCopyLabel (J : ClasswiseBorelEmbedding (P₀ T) R)
      (hJ : ∀ t a, closure (MulAction.orbit G (J.forwardLift (t, a))) = (e t).val)
      (q : Quotient (P₀ T).relation) :
      label ⟨(i.comp J).map q, hOutside J q⟩ = parametrizedE0Label T q := by
    obtain ⟨⟨t, a⟩, rfl⟩ := (P₀ T).quotientMap_surjective q
    let x := J.forwardLift (t, a)
    have hRep : P.quotientMap x.val = (i.comp J).map ((P₀ T).quotientMap (t, a)) :=
      (residualInclusion_map_quotientMap P H hH x).symm.trans
        (congrArg i.map (J.forwardLift_quotient (t, a)))
    have hx : (⟨P.quotientMap x.val, x.property⟩ : (Hᶜ : Set (Quotient P.relation))) =
        ⟨(i.comp J).map ((P₀ T).quotientMap (t, a)), hOutside J _⟩ :=
      Subtype.ext hRep
    rw [← hx, parametrizedE0Label_quotientMap]
    exact (hLabelClosure x (e t) (hJ t a).symm).trans (e.symm_apply_apply t)
  exact ⟨{
    first := i.comp J₀
    reservoir := i.comp J₁
    first_outside := hOutside J₀
    reservoir_outside := hOutside J₁
    disjoint_copies := hCopiesDisjoint
    label := label
    measurable_label := hLabel
    first_label := hCopyLabel J₀ hJ₀
    reservoir_label := hCopyLabel J₁ hJ₁
  }, hLabelClosure⟩

end Papers.DixmierSpectra260926319v2.Certificate
