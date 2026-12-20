module

public import Papers.DixmierSpectra260926319v2.Certificate.QuotientTestRefinement
public import Papers.DixmierSpectra260926319v2.Certificate.SmoothHullJoin

/-!
# Refining the whole active presentation at a CH successor

The old residual and the new test are clopen in one retained Polish
action topology. The old label on the residual is continuous for the
subspace topology because its basis preimages were included as tests.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set TopologicalSpace

variable {G X T : Type*} [Group G] [MulAction G X]
  [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [tX : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
  [mX : MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [tT : TopologicalSpace T] [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]

/-- Refine the retained topology for the prescribed event and the old
label without changing the measurable presentation or the closed cover. -/
theorem exists_activeSuccessorTopology
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ (g : G) (x : X), P.relation.r x (g • x))
    {H A : Set (Quotient P.relation)} (hH : MeasurableSet H) (hA : MeasurableSet A)
    (c : (Hᶜ : Set (Quotient P.relation)) → T) (hc : Measurable c) :
    ∃ t' : TopologicalSpace X,
      t' ≤ tX ∧ @PolishSpace X t' ∧ @BorelSpace X t' mX ∧
      @ContinuousSMul G X (inferInstance : SMul G X) tG t' ∧
      @IsClopen X t' (P.quotientMap ⁻¹' Hᶜ) ∧
      @IsClopen X t' (P.quotientMap ⁻¹' A) ∧
      @Continuous (P.quotientMap ⁻¹' Hᶜ : Set X) T
        (TopologicalSpace.induced (Subtype.val : (P.quotientMap ⁻¹' Hᶜ : Set X) → X) t') tT
        (fun x => c ⟨P.quotientMap x.val, x.property⟩) ∧
      ∃ K' : @ClosedOrbitCover G X _ _ t',
        @ClosedOrbitCover.piece G X _ _ t' K' = @ClosedOrbitCover.piece G X _ _ tX K := by
  let U : Set X := P.quotientMap ⁻¹' Hᶜ
  let ι : (Hᶜ : Set (Quotient P.relation)) → Quotient P.relation := Subtype.val
  let E : Set T → Set (Quotient P.relation) := fun B => ι '' (c ⁻¹' B)
  let tests := insert H (insert A (E '' countableBasis T))
  have hCount : tests.Countable := (((countable_countableBasis T).image E).insert A).insert H
  have hMeas : ∀ B ∈ tests, MeasurableSet B := by
    intro B hB
    rcases mem_insert_iff.mp hB with rfl | hB
    · exact hH
    rcases mem_insert_iff.mp hB with rfl | hB
    · exact hA
    obtain ⟨V, hV, rfl⟩ := hB
    exact (MeasurableEmbedding.subtype_coe hH.compl).measurableSet_image.mpr
      (hc (isOpen_of_mem_countableBasis hV).measurableSet)
  obtain ⟨t', hLe, hPolish, hBorel, hAction, hTests, _⟩ :=
    exists_polish_refinement_for_quotient_tests P hOrbit tests hCount hMeas
  have hRes : @IsClopen X t' U := by
    simpa only [U, preimage_compl] using (hTests H (mem_insert H _)).compl
  have hNewTest : @IsClopen X t' (P.quotientMap ⁻¹' A) :=
    hTests A (mem_insert_of_mem H (mem_insert A _))
  refine ⟨t', hLe, hPolish, hBorel, hAction, hRes, hNewTest, ?_, K.refine hLe, rfl⟩
  letI : TopologicalSpace X := t'
  let f (x : U) : T := c ⟨P.quotientMap x.val, x.property⟩
  change Continuous f
  apply (isBasis_countableBasis T).continuous_iff.mpr
  intro B hB
  have hTest : E B ∈ tests :=
    mem_insert_of_mem H (mem_insert_of_mem A ⟨B, hB, rfl⟩)
  have hEq : f ⁻¹' B = (Subtype.val : U → X) ⁻¹' (P.quotientMap ⁻¹' E B) := by
    ext x
    change c ⟨P.quotientMap x.val, x.property⟩ ∈ B ↔ P.quotientMap x.val ∈ E B
    constructor
    · intro hx
      exact ⟨⟨P.quotientMap x.val, x.property⟩, hx, rfl⟩
    · rintro ⟨q, hq, hqx⟩
      have hSub : q = (⟨P.quotientMap x.val, x.property⟩ : (Hᶜ : Set (Quotient P.relation))) :=
        Subtype.ext hqx
      exact hSub ▸ hq
  rw [hEq]
  exact (hTests (E B) hTest).isOpen.preimage continuous_subtype_val

end Papers.DixmierSpectra260926319v2.Certificate
