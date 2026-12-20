module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientRestriction

/-!
# Quotient embeddings from embeddings of the representative spaces

An injective Borel reduction with saturated image descends to a measurable
embedding of the full quotient sigma-algebras. The inverse on representatives
is the measurable inverse on the image of the given embedding.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2

open Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}

namespace ClasswiseBorelEmbedding

/-- Descend a measurable embedding whose range is saturated and which preserves
and reflects the presenting relations. -/
noncomputable def ofSaturatedMeasurableEmbedding
    {f : X → Y} (hf : MeasurableEmbedding f)
    (hRel : ∀ x x', P.relation.r x x' ↔ R.relation.r (f x) (f x'))
    (hSat : ∀ ⦃y y'⦄, R.relation.r y y' → y ∈ range f → y' ∈ range f) :
    ClasswiseBorelEmbedding P R := by
  let F : Quotient P.relation → Quotient R.relation :=
    Quotient.map f fun x x' h => (hRel x x').1 h
  have hF (x : X) : F (P.quotientMap x) = R.quotientMap (f x) := rfl
  have hInj : Function.Injective F := by
    intro q q' h
    obtain ⟨x, rfl⟩ := P.quotientMap_surjective q
    obtain ⟨x', rfl⟩ := P.quotientMap_surjective q'
    apply P.quotientMap_eq_iff.2
    apply (hRel x x').2
    exact R.quotientMap_eq_iff.1 ((hF x).symm.trans (h.trans (hF x')))
  have hMeas : Measurable F := by
    intro U hU
    apply P.measurableSet_quotient_iff.2
    have hEq : P.quotientMap ⁻¹' (F ⁻¹' U) = f ⁻¹' (R.quotientMap ⁻¹' U) := by
      ext x
      simp only [mem_preimage, hF]
    rw [hEq]
    exact hf.measurable (R.measurable_quotientMap hU)
  have hImage (B : Set (Quotient P.relation)) :
      R.quotientMap ⁻¹' (F '' B) = f '' (P.quotientMap ⁻¹' B) := by
    ext y
    constructor
    · rintro ⟨q, hq, hqy⟩
      obtain ⟨x, rfl⟩ := P.quotientMap_surjective q
      have hFy : R.relation.r (f x) y :=
        R.quotientMap_eq_iff.1 ((hF x).symm.trans hqy)
      obtain ⟨x', rfl⟩ := hSat hFy ⟨x, rfl⟩
      have hxx' : P.quotientMap x = P.quotientMap x' :=
        P.quotientMap_eq_iff.2 ((hRel x x').2 hFy)
      refine ⟨x', ?_, rfl⟩
      change P.quotientMap x' ∈ B
      rw [← hxx']
      exact hq
    · rintro ⟨x, hx, rfl⟩
      exact ⟨P.quotientMap x, hx, hF x⟩
  have hEmb : MeasurableEmbedding F := by
    refine ⟨hInj, hMeas, ?_⟩
    intro B hB
    apply R.measurableSet_quotient_iff.2
    rw [hImage B]
    exact hf.measurableSet_image.mpr (P.measurable_quotientMap hB)
  have hMem (y : {y : Y // R.quotientMap y ∈ range F}) : y.val ∈ range f := by
    have hy : y.val ∈ R.quotientMap ⁻¹' (F '' (univ : Set (Quotient P.relation))) := by
      simpa only [image_univ, mem_preimage] using y.property
    rw [hImage] at hy
    obtain ⟨x, _, hx⟩ := hy
    exact ⟨x, hx⟩
  let toRange (y : {y : Y // R.quotientMap y ∈ range F}) : range f :=
    ⟨y.val, hMem y⟩
  refine
    { map := F
      map_embedding := hEmb
      forwardLift := f
      measurable_forwardLift := hf.measurable
      forwardLift_quotient := fun x => (hF x).symm
      inverseLift := hf.equivRange.symm ∘ toRange
      measurable_inverseLift := hf.equivRange.symm.measurable.comp
        (measurable_subtype_coe.subtype_mk (h := hMem))
      inverseLift_quotient := ?_ }
  intro y
  apply hInj
  change F (P.quotientMap (hf.equivRange.symm (toRange y))) =
    F (hEmb.equivRange.symm ⟨R.quotientMap y.val, y.property⟩)
  rw [hF, MeasurableCantorBernstein.map_equivRange_symm hf (hMem y),
    MeasurableCantorBernstein.map_equivRange_symm hEmb y.property]

end ClasswiseBorelEmbedding

namespace MeasurableCantorBernstein.ClasswiseBorelEquivalence

/-- Reverse a classwise Borel isomorphism, including its two lifts. -/
def symm (E : ClasswiseBorelEquivalence P R) : ClasswiseBorelEquivalence R P where
  quotientEquiv := E.quotientEquiv.symm
  forwardLift := E.inverseLift
  measurable_forwardLift := E.measurable_inverseLift
  forward_commutes := E.inverse_commutes
  inverseLift := E.forwardLift
  measurable_inverseLift := E.measurable_forwardLift
  inverse_commutes := E.forward_commutes

/-- Use a classwise Borel isomorphism as an embedding by restricting its inverse lift
to the representative range subtype. -/
noncomputable def toEmbedding (E : ClasswiseBorelEquivalence P R) :
    ClasswiseBorelEmbedding P R := by
  let hEmb := E.quotientEquiv.measurableEmbedding
  refine
    { map := E.quotientEquiv
      map_embedding := hEmb
      forwardLift := E.forwardLift
      measurable_forwardLift := E.measurable_forwardLift
      forwardLift_quotient := E.forward_commutes
      inverseLift := E.inverseLift ∘ Subtype.val
      measurable_inverseLift := E.measurable_inverseLift.comp measurable_subtype_coe
      inverseLift_quotient := ?_ }
  intro y
  apply hEmb.injective
  change E.quotientEquiv (P.quotientMap (E.inverseLift y.val)) =
    E.quotientEquiv (hEmb.equivRange.symm ⟨R.quotientMap y.val, y.property⟩)
  rw [E.inverse_commutes, E.quotientEquiv.apply_symm_apply,
    map_equivRange_symm hEmb y.property]

end MeasurableCantorBernstein.ClasswiseBorelEquivalence

end Papers.DixmierSpectra260926319v2
