module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientSum
public import Papers.DixmierSpectra260926319v2.Certificate.UniformOrbitClosure

/-!
# The measurable core of the local retraction

The two summands are the smooth locally closed quotient and the Cantor-fiber
image. We keep the representatives and both inverse lifts in the classwise
comparison with eventual equality.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- Smoothness, expressed by a Borel classifier into Cantor space. -/
def QuotientHasBorelClassifier (P : BorelQuotientPresentation X) : Prop :=
  ∃ c : X → ℕ → Bool, Measurable c ∧ ∀ x y, P.relation.r x y ↔ c x = c y

/-- The smooth-selector conclusion for each invariant Borel restriction of
the presenting relation. This is the conclusion used from the paper's
smooth strong-idealistic selector lemma. -/
def HasSmoothQuotientSelectors (P : BorelQuotientPresentation X) : Prop :=
  ∀ (L : Set X), MeasurableSet L →
    (∀ ⦃x y⦄, P.relation.r x y → x ∈ L → y ∈ L) →
    ∀ c : L → ℕ → Bool, Measurable c →
      (∀ x y : L, P.relation.r x.val y.val ↔ c x = c y) →
      MeasurableSet (range c) ∧
        ∃ s : range c → L, Measurable s ∧ ∀ t, c (s t) = t.val

/-- A measurable equivalence from a quotient core to `2^ℕ/E₀`, with
Borel lifts on its saturated representative space. -/
structure OrbitCoreClasswiseE0
    (P : BorelQuotientPresentation X) (H : Set (Quotient P.relation)) where
  quotientEquiv : H ≃ᵐ Quotient eventualEqualityPresentation.relation
  forwardLift : (P.quotientMap ⁻¹' H : Set X) → (ℕ → Bool)
  measurable_forwardLift : Measurable forwardLift
  forward_commutes : ∀ x,
    eventualEqualityPresentation.quotientMap (forwardLift x) =
      quotientEquiv ⟨P.quotientMap x.val, x.property⟩
  inverseLift : (ℕ → Bool) → (P.quotientMap ⁻¹' H : Set X)
  measurable_inverseLift : Measurable inverseLift
  inverse_commutes : ∀ a,
    (⟨P.quotientMap (inverseLift a).val, (inverseLift a).property⟩ : H) =
      quotientEquiv.symm (eventualEqualityPresentation.quotientMap a)

section Orbits

variable {G : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [SeparableSpace G]
  [tX : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X] [BorelSpace X]
  (P : BorelQuotientPresentation X)

local notation "𝒟" => GoodOrbitClosure G tX
local notation "𝒬" => Quotient P.relation

/-- A nonsmooth orbit quotient has a good orbit closure. -/
theorem nonempty_goodOrbitClosure_of_nonsmooth
    (K : ClosedOrbitCover G X) (hNS : ¬ QuotientHasBorelClassifier P)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x) :
    Nonempty 𝒟 := by
  classical
  by_contra hD
  let L : Set X := locallyClosedOrbitLocus G
  have hAll (x : X) : x ∈ L := by
    by_contra hx
    exact hD ⟨⟨closure (MulAction.orbit G x), x, hx, rfl⟩⟩
  obtain ⟨_, hBorel, c, hc, hClass⟩ := locallyClosedOrbitLocus_has_borel_classifier K
  letI := hBorel
  obtain ⟨code, hCode, hCodeInj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (countableBasis X → Bool)
  let b (x : X) : L := ⟨x, hAll x⟩
  have hb : Measurable b := measurable_id.subtype_mk
  apply hNS
  refine ⟨code ∘ c ∘ b, hCode.comp (hc.comp hb), fun x y ↦ ?_⟩
  exact (hOrbit x y).trans ((hClass (b x) (b y)).trans hCodeInj.eq_iff.symm)

/-- The two pieces in the retraction proof form a measurable core. The
Cantor family takes values in that core and retains the exact orbit closures. -/
theorem exists_orbitRetractionCore
    (K : ClosedOrbitCover G X) (hNS : ¬ QuotientHasBorelClassifier P)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hSelectors : HasSmoothQuotientSelectors P) :
    ∃ H : Set 𝒬, MeasurableSet H ∧
      Nonempty (OrbitCoreClasswiseE0 P H) ∧
      (∀ x, P.quotientMap x ∉ H → x ∉ locallyClosedOrbitLocus G) ∧
      ∃ f : 𝒟 × (ℕ → Bool) → H, Measurable f ∧
        (∀ C a b, f (C, a) = f (C, b) ↔ beckerKechrisE0 a b) ∧
        (∀ C a, ∃ x, P.quotientMap x = (f (C, a)).val ∧
          closure (MulAction.orbit G x) = C.val) ∧
        H = P.quotientMap '' locallyClosedOrbitLocus G ∪ range (fun p ↦ (f p).val) := by
  let L : Set X := locallyClosedOrbitLocus G
  let Y : Set X := Lᶜ
  letI := standardBorelSpace_goodOrbitClosure K
  letI : StandardBorelSpace Y := (measurableSet_locallyClosedOrbitLocus K).compl.standardBorel
  obtain ⟨d⟩ := nonempty_goodOrbitClosure_of_nonsmooth P K hNS hOrbit
  obtain ⟨_, F, hF, _, _, hClosure, hReduce, _⟩ := uniformOrbitClosure K
  obtain ⟨_, hStdCode, c, hc, hClass⟩ := locallyClosedOrbitLocus_has_borel_classifier K
  letI := hStdCode
  obtain ⟨code, hCode, hCodeInj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (countableBasis X → Bool)
  let b : L → ℕ → Bool := code ∘ c
  have hb : Measurable b := hCode.comp hc
  have hbClass (x y : L) : P.relation.r x.val y.val ↔ b x = b y :=
    (hOrbit _ _).trans ((hClass x y).trans hCodeInj.eq_iff.symm)
  have hInv ⦃x y : X⦄ (hxy : P.relation.r x y) (hx : x ∈ L) : y ∈ L := by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 ((hOrbit x y).1 hxy)
    exact (smul_mem_locallyClosedOrbitLocus_iff g x).2 hx
  obtain ⟨hT, s, hs, hs_right⟩ := hSelectors L (measurableSet_locallyClosedOrbitLocus K)
    hInv b hb hbClass
  let T := range b
  letI : StandardBorelSpace T := hT.standardBorel
  letI := standardBorelSpace_sum T (𝒟 × (ℕ → Bool))
  let A := equalityQuotientPresentation T
  let B := parametrizedEventualEqualityPresentation 𝒟
  let S := sumQuotientPresentation A B
  let repL (q : T) : X := (s q).val
  let repF (p : 𝒟 × (ℕ → Bool)) : X := (F p).val
  let rep := Sum.elim repL repF
  have hRep : Measurable rep :=
    (measurable_subtype_coe.comp hs).sumElim (measurable_subtype_coe.comp hF)
  have hRepReduce (a b : T ⊕ (𝒟 × (ℕ → Bool))) :
      S.relation.r a b ↔ P.relation.r (rep a) (rep b) := by
    rcases a with (x | x) <;> rcases b with (y | y)
    · change x = y ↔ P.relation.r (repL x) (repL y)
      refine Iff.trans ?_ (hbClass (s x) (s y)).symm
      rw [hs_right x, hs_right y]
      exact Subtype.coe_injective.eq_iff.symm
    · change False ↔ P.relation.r (repL x) (repF y)
      exact ⟨False.elim, fun h ↦ (F y).property (hInv h (s x).property)⟩
    · change False ↔ P.relation.r (repF x) (repL y)
      exact ⟨False.elim, fun h ↦ (F x).property (hInv (P.relation.iseqv.symm h) (s y).property)⟩
    · exact (hReduce x y).trans (hOrbit _ _).symm
  have hCountL (x : T) : Set.Countable {y | A.relation.r x y} := by
    have hEq : {y | A.relation.r x y} = {x} := by ext y; exact eq_comm
    rw [hEq]
    exact Set.countable_singleton x
  obtain ⟨e, he⟩ := classwiseBorelEmbedding_with_forwardLift_of_countable_reduction S P rep
    hRep hRepReduce
    (countable_sumQuotient_class A B hCountL (countable_parametrizedEventualEquality_class 𝒟))
  have hForwardL (u : T) : P.quotientMap (repL u) = e.map (S.quotientMap (.inl u)) := by
    simpa only [he, rep, Sum.elim_inl] using e.forwardLift_quotient (.inl u)
  have hForwardF (p : 𝒟 × (ℕ → Bool)) :
      P.quotientMap (repF p) = e.map (S.quotientMap (.inr p)) := by
    simpa only [he, rep, Sum.elim_inr] using e.forwardLift_quotient (.inr p)
  obtain ⟨e0⟩ := smoothSumParametrizedE0_classwise_equiv T 𝒟 d
  let H := range e.map
  let E := e.map_embedding.equivRange
  have hSmooth {x : X} (hx : x ∈ L) : P.quotientMap x ∈ H := by
    let u : T := ⟨b ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩
    have hEq : P.relation.r (repL u) x := (hbClass (s u) ⟨x, hx⟩).2 (hs_right u)
    exact ⟨S.quotientMap (.inl u), (hForwardL u).symm.trans (Quotient.sound hEq)⟩
  have hFMem (p : 𝒟 × (ℕ → Bool)) : P.quotientMap (repF p) ∈ H := by
    exact ⟨S.quotientMap (.inr p), (hForwardF p).symm⟩
  let f (p : 𝒟 × (ℕ → Bool)) : H := ⟨P.quotientMap (repF p), hFMem p⟩
  have hf : Measurable f :=
    (P.measurable_quotientMap.comp (measurable_subtype_coe.comp hF)).subtype_mk
  let invRep (a : ℕ → Bool) : (P.quotientMap ⁻¹' H : Set X) :=
    ⟨e.forwardLift (e0.inverseLift a),
      ⟨S.quotientMap (e0.inverseLift a), (e.forwardLift_quotient _).symm⟩⟩
  have hClasswise : OrbitCoreClasswiseE0 P H :=
    { quotientEquiv := E.symm.trans e0.quotientEquiv
      forwardLift := e0.forwardLift ∘ e.inverseLift
      measurable_forwardLift := e0.measurable_forwardLift.comp e.measurable_inverseLift
      forward_commutes := fun x ↦ (e0.forward_commutes _).trans
        (congrArg e0.quotientEquiv (e.inverseLift_quotient x))
      inverseLift := invRep
      measurable_inverseLift := (e.measurable_forwardLift.comp e0.measurable_inverseLift).subtype_mk
      inverse_commutes := by
        intro a
        apply Subtype.ext
        change P.quotientMap (e.forwardLift (e0.inverseLift a)) =
          (E (e0.quotientEquiv.symm (eventualEqualityPresentation.quotientMap a))).val
        rw [e.forwardLift_quotient, e0.inverse_commutes, MeasurableEmbedding.equivRange_apply] }
  refine ⟨H, e.map_embedding.measurableSet_range, ⟨hClasswise⟩,
    fun _ hOut hLocal ↦ hOut (hSmooth hLocal), f, hf, ?_, ?_, ?_⟩
  · intro C a b
    have hEq : (C = C ∧ beckerKechrisE0 a b) ↔ f (C, a) = f (C, b) := by
      refine (hReduce (C, a) (C, b)).trans ?_
      change (repF (C, b) ∈ MulAction.orbit G (repF (C, a))) ↔ f (C, a) = f (C, b)
      exact (hOrbit _ _).symm.trans
        ⟨fun h ↦ Subtype.ext (Quotient.sound h), fun h ↦ Quotient.exact (congrArg Subtype.val h)⟩
    exact hEq.symm.trans ⟨And.right, fun h ↦ ⟨rfl, h⟩⟩
  · intro C a
    exact ⟨repF (C, a), rfl, hClosure C a⟩
  · ext q
    constructor
    · rintro ⟨a, rfl⟩
      refine Quotient.inductionOn a (fun w ↦ ?_)
      cases w with
      | inl u =>
        exact Or.inl ⟨repL u, (s u).property, hForwardL u⟩
      | inr p =>
        refine Or.inr ⟨p, ?_⟩
        change P.quotientMap (repF p) = e.map (S.quotientMap (.inr p))
        exact hForwardF p
    · rintro (⟨x, hx, rfl⟩ | ⟨p, rfl⟩)
      · exact hSmooth hx
      · exact hFMem p

end Orbits

end Papers.DixmierSpectra260926319v2.Certificate

end
