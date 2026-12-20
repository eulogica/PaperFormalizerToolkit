module

public import Papers.DixmierSpectra260926319v2.Certificate.ActiveSuccessorTopology

/-!
# History-aware retained-topology refinement

At a successor stage, refine the retained Polish action topology for the
current residual, prescribed event, current label, and any countable family
of earlier quotient tests. The earlier tests remain clopen at every later
restriction of this topology.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set TopologicalSpace

variable {G X T : Type*} [Group G] [MulAction G X]
  [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [tX : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
  [mX : MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [tT : TopologicalSpace T] [SecondCountableTopology T] [MeasurableSpace T]
  [BorelSpace T]

/-- Clopen quotient tests for a label on a larger residual imply continuity
of its restriction to any smaller residual contained in it. -/
theorem continuous_quotientLabel_on_subtype_of_clopen_image_tests
    (P : BorelQuotientPresentation X) {H : Set (Quotient P.relation)}
    (c : (Hᶜ : Set (Quotient P.relation)) → T) (R : Set X)
    (hR : R ⊆ P.quotientMap ⁻¹' Hᶜ)
    (hTests : ∀ V ∈ countableBasis T,
      @IsClopen X tX
        (P.quotientMap ⁻¹' (Subtype.val '' (c ⁻¹' V)))) :
    @Continuous R T (TopologicalSpace.induced (Subtype.val : R → X) tX) tT
      (fun x ↦ c ⟨P.quotientMap x.val, hR x.property⟩) := by
  let f (x : R) : T := c ⟨P.quotientMap x.val, hR x.property⟩
  change Continuous f
  apply (isBasis_countableBasis T).continuous_iff.mpr
  intro V hV
  have hEq : f ⁻¹' V = (Subtype.val : R → X) ⁻¹'
      (P.quotientMap ⁻¹' (Subtype.val '' (c ⁻¹' V))) := by
    ext x
    change c ⟨P.quotientMap x.val, hR x.property⟩ ∈ V ↔
      P.quotientMap x.val ∈ Subtype.val '' (c ⁻¹' V)
    constructor
    · intro hx
      exact ⟨⟨P.quotientMap x.val, hR x.property⟩, hx, rfl⟩
    · rintro ⟨q, hq, hqx⟩
      have hq' : q = (⟨P.quotientMap x.val, hR x.property⟩ :
          (Hᶜ : Set (Quotient P.relation))) := Subtype.ext hqx
      exact hq' ▸ hq
  rw [hEq]
  exact (hTests V hV).isOpen.preimage continuous_subtype_val

/-- Refine the retained topology for a current residual, its prescribed test,
the current label, and a countable family of earlier quotient tests. The
result keeps the original measurable space and closed orbit cover. -/
theorem exists_activeSuccessorTopology_with_history
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ (g : G) (x : X), P.relation.r x (g • x))
    {H A : Set (Quotient P.relation)} (hH : MeasurableSet H) (hA : MeasurableSet A)
    (c : (Hᶜ : Set (Quotient P.relation)) → T) (hc : Measurable c)
    (earlierTests : Set (Set (Quotient P.relation))) (hEarlierCount : earlierTests.Countable)
    (hEarlierMeas : ∀ B ∈ earlierTests, MeasurableSet B) :
    ∃ t' : TopologicalSpace X,
      t' ≤ tX ∧ @PolishSpace X t' ∧ @BorelSpace X t' mX ∧
      @ContinuousSMul G X (inferInstance : SMul G X) tG t' ∧
      @IsClopen X t' (P.quotientMap ⁻¹' Hᶜ) ∧
      @IsClopen X t' (P.quotientMap ⁻¹' A) ∧
      (∀ B ∈ earlierTests, @IsClopen X t' (P.quotientMap ⁻¹' B)) ∧
      @Continuous (P.quotientMap ⁻¹' Hᶜ : Set X) T
        (TopologicalSpace.induced (Subtype.val : (P.quotientMap ⁻¹' Hᶜ : Set X) → X) t') tT
        (fun x ↦ c ⟨P.quotientMap x.val, x.property⟩) ∧
      ∃ K' : @ClosedOrbitCover G X _ _ t',
        @ClosedOrbitCover.piece G X _ _ t' K' = @ClosedOrbitCover.piece G X _ _ tX K := by
  let U : Set X := P.quotientMap ⁻¹' Hᶜ
  let ι : (Hᶜ : Set (Quotient P.relation)) → Quotient P.relation := Subtype.val
  let E : Set T → Set (Quotient P.relation) := fun B ↦ ι '' (c ⁻¹' B)
  let tests := insert H (insert A (earlierTests ∪ E '' countableBasis T))
  have hCount : tests.Countable :=
    (((hEarlierCount.union ((countable_countableBasis T).image E)).insert A).insert H)
  have hMeas : ∀ B ∈ tests, MeasurableSet B := by
    intro B hB
    rcases mem_insert_iff.mp hB with rfl | hB
    · exact hH
    rcases mem_insert_iff.mp hB with rfl | hB
    · exact hA
    rcases mem_or_mem_of_mem_union hB with hB | hB
    · exact hEarlierMeas B hB
    · obtain ⟨V, hV, rfl⟩ := hB
      exact (MeasurableEmbedding.subtype_coe hH.compl).measurableSet_image.mpr
        (hc (isOpen_of_mem_countableBasis hV).measurableSet)
  obtain ⟨t', hLe, hPolish, hBorel, hAction, hTests, _⟩ :=
    exists_polish_refinement_for_quotient_tests P hOrbit tests hCount hMeas
  have hRes : @IsClopen X t' U := by
    simpa only [U, preimage_compl] using (hTests H (mem_insert H _)).compl
  have hNewTest : @IsClopen X t' (P.quotientMap ⁻¹' A) :=
    hTests A (mem_insert_of_mem H (mem_insert A _))
  have hEarlierTest (B : Set (Quotient P.relation)) (hB : B ∈ earlierTests) :
      @IsClopen X t' (P.quotientMap ⁻¹' B) :=
    hTests B (mem_insert_of_mem H (mem_insert_of_mem A (mem_union_left _ hB)))
  have hImageTest (V : Set T) (hV : V ∈ countableBasis T) :
      @IsClopen X t' (P.quotientMap ⁻¹' (Subtype.val '' (c ⁻¹' V))) := by
    apply hTests (E V)
    exact mem_insert_of_mem H (mem_insert_of_mem A (mem_union_right _ ⟨V, hV, rfl⟩))
  refine ⟨t', hLe, hPolish, hBorel, hAction, hRes, hNewTest, hEarlierTest, ?_,
    K.refine hLe, rfl⟩
  letI : TopologicalSpace X := t'
  letI : PolishSpace X := hPolish
  letI : BorelSpace X := hBorel
  have hSub : U ⊆ P.quotientMap ⁻¹' Hᶜ := by
    intro x hx
    exact hx
  exact continuous_quotientLabel_on_subtype_of_clopen_image_tests P c U hSub hImageTest

end Papers.DixmierSpectra260926319v2.Certificate
