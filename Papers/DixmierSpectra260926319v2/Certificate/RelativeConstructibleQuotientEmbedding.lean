module

public import Papers.DixmierSpectra260926319v2.Certificate.RelativeConstructibleArithmeticGraphs

/-!
# Classwise embeddings from the upward transfer of a coded witness

The maps on representatives use the two decoded codes and the Borel inclusion of
the saturated image. The last theorem applies this construction to a witness in
the relative model with the presentation and arithmetic graphs.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.CodedQuotientEmbeddingWitness

open Set

variable {X Y : Set (ℕ → ℕ)} [StandardBorelSpace X] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {gX : ℕ → Set X} {gY : ℕ → Set Y}

/-- A coded witness gives a classwise Borel embedding into the full target,
with the inverse lift on the representatives of its quotient image. -/
noncomputable def classwiseEmbedding (w : CodedQuotientEmbeddingWitness P R gX gY)
    (hX : ∀ n, MeasurableSet (gX n)) (hY : ∀ n, MeasurableSet (gY n)) :
    ClasswiseBorelEmbedding P R := by
  let hImage := w.image_measurable hY
  letI : StandardBorelSpace w.image := hImage.standardBorel
  let I := R.restrictEmbedding hImage w.saturated
  let E := w.quotientEquiv hX hY
  let F : Quotient P.relation → Quotient R.relation := I.map ∘ E
  have hF : MeasurableEmbedding F := I.map_embedding.comp E.measurableEmbedding
  have hInclusion (y : {y : Y // R.quotientMap y ∈ range F}) :
      R.quotientMap y.val ∈ range I.map := by
    obtain ⟨q, hq⟩ := y.property
    exact ⟨E q, hq⟩
  let toInclusion (y : {y : Y // R.quotientMap y ∈ range F}) :
      {y : Y // R.quotientMap y ∈ range I.map} := ⟨y.val, hInclusion y⟩
  have hToInclusion : Measurable toInclusion :=
    measurable_subtype_coe.subtype_mk (h := hInclusion)
  refine
    { map := F
      map_embedding := hF
      forwardLift := I.forwardLift ∘ w.forwardLift
      measurable_forwardLift := I.measurable_forwardLift.comp (w.forwardLift_measurable hX)
      forwardLift_quotient := fun x => I.forwardLift_quotient (w.forwardLift x)
      inverseLift := w.inverseLift ∘ I.inverseLift ∘ toInclusion
      measurable_inverseLift :=
        (w.inverseLift_measurable hY).comp (I.measurable_inverseLift.comp hToInclusion)
      inverseLift_quotient := ?_ }
  intro y
  apply hF.injective
  change I.map (E (E.symm ((R.restrict hImage).quotientMap (I.inverseLift (toInclusion y))))) =
    F (hF.equivRange.symm ⟨R.quotientMap y.val, y.property⟩)
  rw [E.apply_symm_apply]
  exact (ClasswiseBorelEmbedding.map_quotientMap_inverseLift I (toInclusion y)).trans
    (MeasurableCantorBernstein.map_equivRange_symm hF y.property).symm

end Papers.DixmierSpectra260926319v2.Certificate.CodedQuotientEmbeddingWitness

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory

universe u

/-- Truth of the internal witness sentence for the four given presentation
codes yields a classwise Borel embedding of the represented quotients. -/
theorem nonempty_classwiseEmbedding_of_arithmeticGraphCarrier
    {X Y : Set (ℕ → ℕ)} [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (presentation : PresentationReals)
    (hX : Represents baireGenerator (presentation 0) X)
    (hY : Represents baireGenerator (presentation 1) Y)
    (hE : Represents (baireCarrierPairGenerator X X) (presentation 2) {p | P.relation.r p.1 p.2})
    (hR : Represents (baireCarrierPairGenerator Y Y) (presentation 3) {p | R.relation.r p.1 p.2})
    (hInternal : letI : MembershipLanguage.Structure (arithmeticGraphCarrier.{u} presentation) :=
        (setMembershipModel
          (arithmeticGraphCarrier.{u} presentation)).instMembershipLanguageStructure
      internalQuotientWitnessExistenceFormula.Realize
        (setArithmeticParameters (carrier := arithmeticGraphCarrier.{u} presentation)
          (relativeConstructibleClass_isTransitive (arithmeticGraphOracle presentation))
          (omega_mem_relativeConstructibleClass (arithmeticGraphOracle presentation))
          (arithmeticGraphCarrier_contains presentation))) :
    Nonempty (ClasswiseBorelEmbedding P R) := by
  obtain ⟨w⟩ := (mem_quotientWitnessPresentationSet_iff P R presentation hX hY hE hR).mp
    (mem_quotientWitnessPresentationSet_of_arithmeticGraphCarrier presentation hInternal)
  exact ⟨w.classwiseEmbedding
    (fun n => (measurableSet_baireGenerator n).preimage measurable_subtype_coe)
    (fun n => (measurableSet_baireGenerator n).preimage measurable_subtype_coe)⟩

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

end
