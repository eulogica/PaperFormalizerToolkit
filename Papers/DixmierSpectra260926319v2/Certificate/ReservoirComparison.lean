module

public import Papers.DixmierSpectra260926319v2.Certificate.IdealisticReductionEmbedding
public import Papers.DixmierSpectra260926319v2.Certificate.OrbitIdealisticWitness
public import Papers.DixmierSpectra260926319v2.Certificate.ParametrizedE0Coding

/-!
# Classwise comparison of the parameterized eventual-equality quotients

The parameter changes on the two embeddings honor the original common
label. Pasting those embeddings therefore yields a classwise equivalence
over that label. Fixing even bits gives two disjoint copies at the same
parameter.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

universe u v

local notation "Cantor" => (ℕ → Bool)
local notation "P₀" => parametrizedEventualEqualityPresentation

/-- The unchanged parameter, viewed as a function on the quotient. -/
def parametrizedE0Label (T : Type*) [MeasurableSpace T] [StandardBorelSpace T] :
    Quotient (P₀ T).relation → T :=
  Quotient.lift (fun p : T × Cantor ↦ p.1) (fun _ _ h ↦ h.1)

@[simp] theorem parametrizedE0Label_quotientMap (T : Type*) [MeasurableSpace T]
    [StandardBorelSpace T] (p : T × Cantor) :
    parametrizedE0Label T ((P₀ T).quotientMap p) = p.1 := rfl

theorem measurable_parametrizedE0Label (T : Type*) [MeasurableSpace T] [StandardBorelSpace T] :
    Measurable (parametrizedE0Label T) := by
  intro A hA
  apply (P₀ T).measurableSet_quotient_iff.2
  exact measurable_fst hA

private theorem parametrizedE0Label_map
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] [StandardBorelSpace T]
    (e : ClasswiseBorelEmbedding (P₀ S) (P₀ T)) (r : S → T)
    (h : ∀ p, (e.forwardLift p).1 = r p.1) (q : Quotient (P₀ S).relation) :
    parametrizedE0Label T (e.map q) = r (parametrizedE0Label S q) := by
  obtain ⟨p, rfl⟩ := (P₀ S).quotientMap_surjective q
  rw [← e.forwardLift_quotient]
  simpa only [parametrizedE0Label_quotientMap] using h p

/-- Change the parameter along a Borel map with a Borel section. The quotient
equivalence and its inverse both preserve the common label. -/
theorem parametrizedEventualEquality_change_parameter
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] [StandardBorelSpace T]
    (r : S → T) (s : T → S) (hr : Measurable r) (hs : Measurable s)
    (hSection : Function.RightInverse s r) :
    ∃ e : MeasurableCantorBernstein.ClasswiseBorelEquivalence (P₀ S) (P₀ T),
      (∀ q, parametrizedE0Label T (e.quotientEquiv q) = r (parametrizedE0Label S q)) ∧
      (∀ q, r (parametrizedE0Label S (e.quotientEquiv.symm q)) = parametrizedE0Label T q) := by
  obtain ⟨code, hCode, hCodeInj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated S
  let f (p : S × Cantor) : T × Cantor := (r p.1, encodeParametrizedE0 code p)
  have hf : Measurable f :=
    (hr.comp measurable_fst).prodMk (measurable_encodeParametrizedE0 hCode)
  have hfReduce (p q : S × Cantor) :
      (P₀ S).relation.r p q ↔ (P₀ T).relation.r (f p) (f q) := by
    change (p.1 = q.1 ∧ beckerKechrisE0 p.2 q.2) ↔
      (r p.1 = r q.1 ∧ beckerKechrisE0 (encodeParametrizedE0 code p)
        (encodeParametrizedE0 code q))
    have he := encodeParametrizedE0_reduces hCodeInj p q
    exact ⟨fun h ↦ ⟨congrArg r h.1, he.1 h⟩, fun h ↦ he.2 h.2⟩
  let g (p : T × Cantor) : S × Cantor := (s p.1, p.2)
  have hg : Measurable g := (hs.comp measurable_fst).prodMk measurable_snd
  have hgReduce (p q : T × Cantor) :
      (P₀ T).relation.r p q ↔ (P₀ S).relation.r (g p) (g q) := by
    change (p.1 = q.1 ∧ beckerKechrisE0 p.2 q.2) ↔
      (s p.1 = s q.1 ∧ beckerKechrisE0 p.2 q.2)
    exact and_congr ⟨congrArg s, fun hEq => hSection.injective hEq⟩ Iff.rfl
  obtain ⟨F, hF⟩ := classwiseBorelEmbedding_with_forwardLift_of_countable_reduction
    (P₀ S) (P₀ T) f hf hfReduce (countable_parametrizedEventualEquality_class S)
  obtain ⟨G, hG⟩ := classwiseBorelEmbedding_with_forwardLift_of_countable_reduction
    (P₀ T) (P₀ S) g hg hgReduce (countable_parametrizedEventualEquality_class T)
  have hFLabel : ∀ q, parametrizedE0Label T (F.map q) = r (parametrizedE0Label S q) :=
    parametrizedE0Label_map F r (fun p ↦ congrArg Prod.fst (congrFun hF p))
  have hGLabel : ∀ q, parametrizedE0Label S (G.map q) = s (parametrizedE0Label T q) :=
    parametrizedE0Label_map G s (fun p ↦ congrArg Prod.fst (congrFun hG p))
  exact MeasurableCantorBernstein.classwiseBorelEquivalence_over_label F G
    (r ∘ parametrizedE0Label S) (parametrizedE0Label T) hFLabel
    (fun q ↦ (congrArg r (hGLabel q)).trans (hSection (parametrizedE0Label T q)))

/-- Combine an essentially hyperfinite strongly idealistic presentation's Borel
reduction with its quotient-measurable label. -/
theorem labeledEssentiallyHyperfinite_reservoir
    {X : Type u} {T : Type v} [MeasurableSpace X] [MeasurableSpace T]
    [StandardBorelSpace X] [StandardBorelSpace T]
    (P : BorelQuotientPresentation X) (hI : StronglyIdealistic.{u, v} P.relation)
    (label : Quotient P.relation → T) (hLabel : Measurable label)
    (f : X → Cantor) (hf : Measurable f)
    (hReduce : ∀ x y, P.relation.r x y ↔ beckerKechrisE0 (f x) (f y)) :
    ∃ e : ClasswiseBorelEmbedding P (P₀ T),
      e.forwardLift = (fun x ↦ (label (P.quotientMap x), f x)) ∧
      ∀ q, parametrizedE0Label T (e.map q) = label q := by
  obtain ⟨e, he⟩ := classwiseBorelEmbedding_labeled_essentiallyHyperfinite
    P hI T (label ∘ P.quotientMap) (hLabel.comp P.measurable_quotientMap)
    (fun _ _ h ↦ congrArg label (P.quotientMap_eq_iff.2 h)) f hf hReduce
  refine ⟨e, he, fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := P.quotientMap_surjective q
  simp only [← e.forwardLift_quotient, he, parametrizedE0Label_quotientMap, Function.comp_apply]

/-- Apply the labeled embedding to a measurable essentially hyperfinite
part of a Borel orbit quotient. The quotient of the saturated representative
space is identified measurably with the actual subset of quotient points. -/
theorem labeledOrbitPieceEssentiallyHyperfinite_reservoir
    {G : Type*} {X : Type u} {T : Type v} [Group G] [MulAction G X] [TopologicalSpace G]
    [PolishSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace T] [StandardBorelSpace T]
    (hAction : Measurable (fun p : G × X ↦ p.1 • p.2))
    (P : BorelQuotientPresentation X)
    (hOrbit : ∀ x y, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (H : Set (Quotient P.relation)) (hH : MeasurableSet H)
    (label : H → T) (hLabel : Measurable label)
    (f : (P.quotientMap ⁻¹' H : Set X) → Cantor) (hf : Measurable f)
    (hReduce : ∀ x y : (P.quotientMap ⁻¹' H : Set X),
      P.relation.r x.val y.val ↔ beckerKechrisE0 (f x) (f y)) :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' H : Set X) :=
      (P.measurable_quotientMap hH).standardBorel
    let R := P.restrict (P.measurable_quotientMap hH)
    ∃ c : Quotient R.relation ≃ᵐ H,
      (∀ x, c (R.quotientMap x) = ⟨P.quotientMap x.val, x.property⟩) ∧
      ∃ e : ClasswiseBorelEmbedding R (P₀ T),
        (∀ x, e.forwardLift x = (label ⟨P.quotientMap x.val, x.property⟩, f x)) ∧
        ∀ q, parametrizedE0Label T (e.map q) = label (c q) := by
  let L := P.quotientMap ⁻¹' H
  have hL : MeasurableSet L := P.measurable_quotientMap hH
  letI : StandardBorelSpace L := hL.standardBorel
  let R := P.restrict hL
  have hSat ⦃x y : X⦄ (hxy : P.relation.r x y) (hx : x ∈ L) : y ∈ L := by
    change P.quotientMap y ∈ H
    exact P.quotientMap_eq_iff.2 hxy ▸ hx
  have hRange : P.quotientMap '' L = H := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hq
      obtain ⟨x, rfl⟩ := P.quotientMap_surjective q
      exact ⟨x, hq, rfl⟩
  let eH : (P.quotientMap '' L : Set (Quotient P.relation)) ≃ᵐ H :=
    { toEquiv := Equiv.setCongr hRange
      measurable_toFun := measurable_subtype_coe.subtype_mk
      measurable_invFun := measurable_subtype_coe.subtype_mk }
  let c := (P.restrictQuotientEquiv hL hSat).trans eH
  have hc (x : L) : c (R.quotientMap x) = (⟨P.quotientMap x.val, x.property⟩ : H) :=
    Subtype.ext (P.restrictQuotientEquiv_apply_quotientMap hL hSat x)
  have hI : StronglyIdealistic.{u, v} P.relation :=
    stronglyIdealistic_of_measurable_orbit_action hAction P.relation
      (fun x y ↦ (hOrbit x y).trans MulAction.mem_orbit_iff)
  have hIR : StronglyIdealistic.{u, v} R.relation := hI.restrict hL hSat
  obtain ⟨e, he, hLabelEq⟩ := labeledEssentiallyHyperfinite_reservoir R hIR
    (label ∘ c) (hLabel.comp c.measurable_toFun) f hf hReduce
  refine ⟨c, hc, e, fun x ↦ ?_, hLabelEq⟩
  simp only [he, hc, Function.comp_apply]

/-- Fill the even positions with a fixed bit and preserve the input
sequence in the odd positions. -/
def fixedEvenBits (tag : Bool) (a : Cantor) (n : ℕ) : Bool :=
  if n % 2 = 0 then tag else a (n / 2)

@[simp] theorem fixedEvenBits_even (tag : Bool) (a : Cantor) (n : ℕ) :
    fixedEvenBits tag a (2 * n) = tag := by
  have h : (2 * n) % 2 = 0 := by omega
  simp [fixedEvenBits, h]

@[simp] theorem fixedEvenBits_odd (tag : Bool) (a : Cantor) (n : ℕ) :
    fixedEvenBits tag a (2 * n + 1) = a n := by
  have hMod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hDiv : (2 * n + 1) / 2 = n := by omega
  simp [fixedEvenBits, hMod, hDiv]

theorem measurable_fixedEvenBits (tag : Bool) : Measurable (fixedEvenBits tag) := by
  apply measurable_pi_lambda
  intro n
  by_cases h : n % 2 = 0
  · simpa only [fixedEvenBits, if_pos h] using
      (measurable_const : Measurable (fun _ : Cantor ↦ tag))
  · simpa only [fixedEvenBits, if_neg h] using
      (measurable_pi_apply (n / 2) : Measurable (fun a : Cantor ↦ a (n / 2)))

/-- Eventual equality of the tagged codes detects the tag and eventual
equality on the odd positions. -/
theorem fixedEvenBits_eventualEquality (tag tag' : Bool) (a b : Cantor) :
    beckerKechrisE0 (fixedEvenBits tag a) (fixedEvenBits tag' b) ↔
      tag = tag' ∧ beckerKechrisE0 a b := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨?_, ⟨N, fun n hn ↦ ?_⟩⟩
    · simpa only [fixedEvenBits_even] using hN (2 * N) (by omega)
    · simpa only [fixedEvenBits_odd] using hN (2 * n + 1) (by omega)
  · rintro ⟨rfl, N, hN⟩
    refine ⟨2 * N, fun n hn ↦ ?_⟩
    by_cases h : n % 2 = 0
    · simp only [fixedEvenBits, if_pos h]
    · simpa only [fixedEvenBits, if_neg h] using hN (n / 2) (by omega)

/-- There are two disjoint classwise Borel copies of the parameterized
eventual-equality quotient. Both copies keep the parameter. -/
theorem parametrizedEventualEquality_two_reservoirs (T : Type*) [MeasurableSpace T]
    [StandardBorelSpace T] :
    ∃ F G : ClasswiseBorelEmbedding (P₀ T) (P₀ T),
      Disjoint (range F.map) (range G.map) ∧
      (∀ q, parametrizedE0Label T (F.map q) = parametrizedE0Label T q) ∧
      (∀ q, parametrizedE0Label T (G.map q) = parametrizedE0Label T q) := by
  let f (tag : Bool) (p : T × Cantor) : T × Cantor := (p.1, fixedEvenBits tag p.2)
  have hf (tag : Bool) : Measurable (f tag) :=
    measurable_fst.prodMk ((measurable_fixedEvenBits tag).comp measurable_snd)
  have hReduce (tag : Bool) (p q : T × Cantor) :
      (P₀ T).relation.r p q ↔ (P₀ T).relation.r (f tag p) (f tag q) := by
    change (p.1 = q.1 ∧ beckerKechrisE0 p.2 q.2) ↔
      (p.1 = q.1 ∧ beckerKechrisE0 (fixedEvenBits tag p.2) (fixedEvenBits tag q.2))
    simp only [fixedEvenBits_eventualEquality, eq_self, true_and]
  obtain ⟨F, hF⟩ := classwiseBorelEmbedding_with_forwardLift_of_countable_reduction
    (P₀ T) (P₀ T) (f false) (hf false) (hReduce false)
    (countable_parametrizedEventualEquality_class T)
  obtain ⟨G, hG⟩ := classwiseBorelEmbedding_with_forwardLift_of_countable_reduction
    (P₀ T) (P₀ T) (f true) (hf true) (hReduce true)
    (countable_parametrizedEventualEquality_class T)
  have hFLabel (p : T × Cantor) : (F.forwardLift p).1 = p.1 := by
    change (F.forwardLift p).1 = (f false p).1
    exact congrArg Prod.fst (congrFun hF p)
  have hGLabel (p : T × Cantor) : (G.forwardLift p).1 = p.1 := by
    change (G.forwardLift p).1 = (f true p).1
    exact congrArg Prod.fst (congrFun hG p)
  refine ⟨F, G, ?_, parametrizedE0Label_map F id hFLabel, parametrizedE0Label_map G id hGLabel⟩
  apply Set.disjoint_left.2
  rintro q ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨p, rfl⟩ := (P₀ T).quotientMap_surjective u
  obtain ⟨p', rfl⟩ := (P₀ T).quotientMap_surjective v
  have hEq : (P₀ T).quotientMap (f false p) = (P₀ T).quotientMap (f true p') := by
    rw [← hF, ← hG, F.forwardLift_quotient, G.forwardLift_quotient, hu, hv]
  have hRel : (P₀ T).relation.r (f false p) (f true p') :=
    (P₀ T).quotientMap_eq_iff.1 hEq
  have hTail : beckerKechrisE0 (fixedEvenBits false p.2) (fixedEvenBits true p'.2) :=
    hRel.2
  exact Bool.false_ne_true ((fixedEvenBits_eventualEquality _ _ _ _).1 hTail).1

end Papers.DixmierSpectra260926319v2.Certificate

end
