module

public import Papers.DixmierSpectra260926319v2.Certificate.IdealisticQuotient
public import Papers.DixmierSpectra260926319v2.Certificate.OrbitIdealisticWitness
public import Papers.DixmierSpectra260926319v2.Certificate.OrbitRetractionCore
public import Papers.DixmierSpectra260926319v2.Certificate.OrbitRetractionFromCore

/-!
# Retractions fixing countably many quotient tests

The selector for strongly idealistic relations supplies the smooth summand of the core. The
compatible topology makes the test profile continuous, and the resulting
core and Cantor family supply the measure-one extension.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

/-- The Borel right inverse of a smooth classifier on a saturated carrier. -/
theorem hasSmoothQuotientSelectors_of_idealistic
    (P : BorelQuotientPresentation X) (hI : StronglyIdealistic.{u, 0} P.relation) :
    HasSmoothQuotientSelectors P := by
  intro L hL hInv c hc hReduce
  letI : StandardBorelSpace L := hL.standardBorel
  let R := P.restrict hL
  let B := equalityQuotientPresentation (ℕ → Bool)
  have hRI : StronglyIdealistic.{u, 0} R.relation := hI.restrict hL hInv
  have hEq : saturatedReductionImage B.relation c (univ : Set L) = range c := by
    ext t
    change (∃ x ∈ (univ : Set L), c x = t) ↔ ∃ x, c x = t
    simp
  have hUniv : ∀ ⦃x y : L⦄, R.relation.r x y → x ∈ (univ : Set L) → y ∈ (univ : Set L) :=
    by intro x y _ _; exact mem_univ y
  obtain ⟨hImage, g, hg, hRight, _⟩ :=
    idealistic_images_and_inverse_lifts R B hRI c hc hReduce univ MeasurableSet.univ hUniv
  let enter (t : range c) : saturatedReductionImage B.relation c (univ : Set L) :=
    ⟨t.val, hEq.symm ▸ t.property⟩
  let select (t : range c) : L := (g (enter t)).val
  have hEnter : Measurable enter := measurable_subtype_coe.subtype_mk
  exact ⟨hEq ▸ hImage, select, measurable_subtype_coe.comp (hg.comp hEnter),
    fun t ↦ hRight (enter t)⟩

/-- A restriction and a unital Boolean sigma-homomorphic extension for a
measurable core classwise isomorphic to eventual equality. Restriction is
inverse image under the inclusion of the core. -/
structure LocalHyperfiniteRetraction
    (P : BorelQuotientPresentation X) (A : Set (Set (Quotient P.relation))) where
  core : Set (Quotient P.relation)
  measurable_core : MeasurableSet core
  coreEquivalence : OrbitCoreClasswiseE0 P core
  extend : Set core → Set (Quotient P.relation)
  measurable_extend : ∀ B, MeasurableSet B → MeasurableSet (extend B)
  restrict_extend : ∀ B, (Subtype.val : core → Quotient P.relation) ⁻¹' extend B = B
  extend_univ : extend univ = univ
  extend_compl : ∀ B, MeasurableSet B → extend Bᶜ = (extend B)ᶜ
  extend_iUnion : ∀ B : ℕ → Set core, extend (⋃ n, B n) = ⋃ n, extend (B n)
  fixes_generated : ∀ B : Set (Quotient P.relation),
    @MeasurableSet _ (MeasurableSpace.generateFrom A) B →
      extend ((Subtype.val : core → Quotient P.relation) ⁻¹' B) = B
  smooth_eq_image : ∀ B : Set core, MeasurableSet B →
    (∃ c : B → (ℕ → Bool), Measurable c ∧ Function.Injective c) →
      extend B = Subtype.val '' B

variable {G : Type*} [Group G] [MulAction G X]
  [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [tX : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X] [BorelSpace X]

/-- The local hyperfinite retraction, with the strong idealisticity of the orbit
relation supplied. The topology refinement uses the same quotient
sigma-algebra, and the original closed cover remains closed. -/
theorem localHyperfiniteRetraction_of_idealistic
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hI : StronglyIdealistic.{u, 0} P.relation) (hNS : ¬ QuotientHasBorelClassifier P)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (A : Set (Set (Quotient P.relation))) (hCount : A.Countable)
    (hTests : ∀ B ∈ A, MeasurableSet B) :
    Nonempty (LocalHyperfiniteRetraction P A) := by
  have hInv (g : G) (x : X) : P.relation.r x (g • x) :=
    (hOrbit _ _).2 (MulAction.mem_orbit_iff.2 ⟨g, rfl⟩)
  obtain ⟨t', hRefine, hPolish, hBorel, hAction, _, hContinuous⟩ :=
    exists_polish_refinement_for_quotient_tests P hInv A hCount hTests
  let K' := K.refine hRefine
  letI : TopologicalSpace X := t'
  letI : PolishSpace X := hPolish
  letI : BorelSpace X := hBorel
  letI : ContinuousSMul G X := hAction
  obtain ⟨H, hH, ⟨e⟩, hOutside, f, hf, hE0, hFiber, _⟩ :=
    exists_orbitRetractionCore P K' hNS hOrbit (hasSmoothQuotientSelectors_of_idealistic P hI)
  obtain ⟨j, hj, hRestrict, hUniv, hCompl, hUnion, hFixed, hSmooth⟩ :=
    exists_orbitRetractionExtension P H hH hOrbit hOutside A hTests hContinuous f hf hE0 hFiber
  exact ⟨⟨H, hH, e, j, hj, hRestrict, hUniv, hCompl, hUnion, hFixed, hSmooth⟩⟩

/-- A nonsmooth F-sigma orbit quotient has the local hyperfinite retraction
fixing any countable family of measurable tests. -/
theorem localHyperfiniteRetraction
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hNS : ¬ QuotientHasBorelClassifier P)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (A : Set (Set (Quotient P.relation))) (hCount : A.Countable)
    (hTests : ∀ B ∈ A, MeasurableSet B) :
    Nonempty (LocalHyperfiniteRetraction P A) := by
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  have hAction : Measurable (fun p : G × X ↦ p.1 • p.2) := continuous_smul.measurable
  have hI : StronglyIdealistic.{u, 0} P.relation :=
    stronglyIdealistic_of_measurable_orbit_action hAction P.relation
    (fun x y ↦ (hOrbit x y).trans MulAction.mem_orbit_iff)
  exact localHyperfiniteRetraction_of_idealistic P K hI hNS hOrbit A hCount hTests

end Papers.DixmierSpectra260926319v2.Certificate

end
