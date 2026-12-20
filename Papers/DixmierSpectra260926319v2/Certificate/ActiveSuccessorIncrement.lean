module

public import Papers.DixmierSpectra260926319v2.Certificate.ActiveClosureReservoirs
public import Papers.DixmierSpectra260926319v2.Certificate.ActiveReservoirSection
public import Papers.DixmierSpectra260926319v2.Certificate.ClopenResidualClosure
public import Papers.DixmierSpectra260926319v2.Certificate.OrbitRetractionFromCore
public import Papers.DixmierSpectra260926319v2.Certificate.SmoothActiveQuotientPiece
public import Papers.DixmierSpectra260926319v2.Certificate.SmoothReservoirUnion

/-!
# The active increment in the retained residual quotient

The increment is the smooth quotient piece together with the first
tagged good-closure copy. The other copy remains in the residual with
one full fiber at every good closure. The old outside reservoir provides
the section of the bonding map before this removal.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

variable {G X T : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [SeparableSpace G]
  [tX : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
  [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [MeasurableSpace T] [StandardBorelSpace T] [TopologicalSpace T] [T1Space T] [BorelSpace T]

local notation "D" => GoodOrbitClosure G tX
local notation "P₀" => parametrizedEventualEqualityPresentation
local notation "Cantor" => (ℕ → Bool)

/-- Construct the essentially hyperfinite active increment in the old
residual quotient, with its sampler and the untouched new reservoir. -/
theorem exists_activeSuccessorIncrement
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (oldLabel : Quotient P.relation → T) (hOldLabel : Measurable oldLabel)
    (hContinuous : Continuous (oldLabel ∘ P.quotientMap))
    (V : ClasswiseBorelEmbedding (P₀ T) P)
    (hVLabel : ∀ q, oldLabel (V.map q) = parametrizedE0Label T q) :
    letI : StandardBorelSpace D := standardBorelSpace_goodOrbitClosure K
    ∃ J₀ J₁ : ClasswiseBorelEmbedding (P₀ D) P,
      ∃ M : Set (Quotient P.relation),
        M = P.quotientMap '' locallyClosedOrbitLocus G ∪ range J₀.map ∧
        MeasurableSet M ∧
        (∃ f : (P.quotientMap ⁻¹' M : Set X) → Cantor, Measurable f ∧
          ∀ x y, P.relation.r x.val y.val ↔ beckerKechrisE0 (f x) (f y)) ∧
        ∃ (r : D → T) (s : T → D) (newLabel : (Mᶜ : Set (Quotient P.relation)) → D),
          Measurable r ∧ Measurable s ∧ Function.RightInverse s r ∧ Measurable newLabel ∧
          (∀ q, r (newLabel q) = oldLabel q.val) ∧
          (∀ (x : X) (hx : P.quotientMap x ∉ M),
            (newLabel ⟨P.quotientMap x, hx⟩).val = closure (MulAction.orbit G x)) ∧
          (∃ hOutside : ∀ q, J₁.map q ∉ M,
            ∀ q, newLabel ⟨J₁.map q, hOutside q⟩ = parametrizedE0Label D q) ∧
          (∃ j : D → (Mᶜ : Set (Quotient P.relation)),
            Measurable j ∧ Function.RightInverse j newLabel ∧
              ∀ C, (j C).val ∈ range J₁.map) ∧
          ∃ κ : D × Cantor → (P.quotientMap ⁻¹' M : Set X),
            Measurable κ ∧ (∀ p, (κ p).val = J₀.forwardLift p) ∧
            (∀ C a, closure (MulAction.orbit G (κ (C, a)).val) = C.val) ∧
            (∀ C a, oldLabel (P.quotientMap (κ (C, a)).val) = r C) ∧
            ∀ C a b, P.quotientMap (κ (C, a)).val = P.quotientMap (κ (C, b)).val ↔
              beckerKechrisE0 a b := by
  letI : StandardBorelSpace D := standardBorelSpace_goodOrbitClosure K
  letI := measurableSingletonClass_quotient P
  obtain ⟨hL, hCode, classifier, hClassifier, hClassifierInj⟩ :=
    locallyClosedOrbitLocus_quotientImage_has_borel_classifier P K hOrbit
  letI := hCode
  let L := P.quotientMap '' locallyClosedOrbitLocus G
  obtain ⟨C, hC, hClosure⟩ :=
    exists_measurable_goodOrbitClosureLabel P L hL hOrbit
      (fun x hx hxLocal => hx ⟨x, hxLocal, rfl⟩)
  have hInvariant (g : G) (x : X) : (oldLabel ∘ P.quotientMap) (g • x) =
      (oldLabel ∘ P.quotientMap) x :=
    (congrArg oldLabel (P.quotientMap_eq_iff.mpr
      ((hOrbit x (g • x)).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)))).symm
  obtain ⟨r, hr, hValue⟩ :=
    exists_measurable_goodClosureLabelFactor (oldLabel ∘ P.quotientMap) hContinuous hInvariant
  have hFactor (q : (Lᶜ : Set (Quotient P.relation))) : r (C q) = oldLabel q.val := by
    obtain ⟨q, hq⟩ := q
    obtain ⟨x, rfl⟩ := P.quotientMap_surjective q
    refine hValue (C ⟨P.quotientMap x, hq⟩) x ?_
    rw [hClosure x hq]
    exact subset_closure (MulAction.mem_orbit_self x)
  obtain ⟨s, hs, hSection⟩ :=
    exists_borel_bonding_section_of_outside_reservoir oldLabel hOldLabel V.map V.map_embedding
      hVLabel hL classifier hClassifier hClassifierInj C hC r hr hFactor
  obtain ⟨J₀, J₁, hSplit, hFirst, hSecond, _, hSmoothSecond⟩ :=
    exists_activeClosureReservoirs P K hOrbit
  let M := L ∪ range J₀.map
  have hM : MeasurableSet M := hL.union J₀.map_embedding.measurableSet_range
  obtain ⟨f, hf, hReduce⟩ := exists_reduction_smoothReservoirUnion P hL classifier
    hClassifier hClassifierInj J₀
  let d (q : (Mᶜ : Set (Quotient P.relation))) : (Lᶜ : Set (Quotient P.relation)) :=
    ⟨q.val, fun h => q.property (Or.inl h)⟩
  let newLabel := C ∘ d
  have hNewLabel : Measurable newLabel := hC.comp measurable_subtype_coe.subtype_mk
  have hOutside (q : Quotient (P₀ D).relation) : J₁.map q ∉ M := by
    rintro (h | h)
    · exact Set.disjoint_left.mp hSmoothSecond h (mem_range_self q)
    · exact Set.disjoint_left.mp hSplit h (mem_range_self q)
  have hOn (q : Quotient (P₀ D).relation) :
      newLabel ⟨J₁.map q, hOutside q⟩ = parametrizedE0Label D q := by
    obtain ⟨⟨C', a⟩, rfl⟩ := (P₀ D).quotientMap_surjective q
    have hq := J₁.forwardLift_quotient (C', a)
    have hNotL : P.quotientMap (J₁.forwardLift (C', a)) ∉ L :=
      fun h => hOutside _ (Or.inl (hq ▸ h))
    have he : (⟨P.quotientMap (J₁.forwardLift (C', a)), hNotL⟩ : (Lᶜ : Set (Quotient P.relation))) =
        d ⟨J₁.map ((P₀ D).quotientMap (C', a)), hOutside _⟩ := Subtype.ext hq
    change C (d ⟨J₁.map ((P₀ D).quotientMap (C', a)), hOutside _⟩) = C'
    apply Subtype.ext
    rw [← he, hClosure, hSecond]
  let j (C' : D) : (Mᶜ : Set (Quotient P.relation)) :=
    ⟨J₁.map ((P₀ D).quotientMap (C', fun _ => false)), hOutside _⟩
  have hj : Measurable j :=
    (J₁.map_embedding.measurable.comp ((P₀ D).measurable_quotientMap.comp
      (measurable_id.prodMk measurable_const))).subtype_mk
  let κ (p : D × Cantor) : (P.quotientMap ⁻¹' M : Set X) :=
    ⟨J₀.forwardLift p, Or.inr ⟨(P₀ D).quotientMap p, (J₀.forwardLift_quotient p).symm⟩⟩
  refine ⟨J₀, J₁, M, rfl, hM, ⟨f, hf, hReduce⟩, r, s, newLabel, hr, hs, hSection, hNewLabel,
    fun q => hFactor (d q), fun x hx => hClosure x (fun h => hx (Or.inl h)), ⟨hOutside, hOn⟩,
    ⟨j, hj, fun C' => hOn ((P₀ D).quotientMap (C', fun _ => false)),
      fun _ => mem_range_self _⟩,
    κ, J₀.measurable_forwardLift.subtype_mk, fun _ => rfl, hFirst, ?_, ?_⟩
  · intro C' a
    apply Eq.symm
    apply hValue
    change (J₀.forwardLift (C', a)) ∈ C'.val
    rw [← hFirst C' a]
    exact subset_closure (MulAction.mem_orbit_self _)
  · intro C' a b
    change P.quotientMap (J₀.forwardLift (C', a)) = P.quotientMap (J₀.forwardLift (C', b)) ↔ _
    simp only [J₀.forwardLift_quotient, J₀.map_embedding.injective.eq_iff, (P₀ D).quotientMap_eq_iff]
    exact ⟨And.right, fun h => ⟨rfl, h⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate
