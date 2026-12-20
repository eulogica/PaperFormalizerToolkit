module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientRestriction

/-!
# Restricting a classwise embedding to a target quotient piece

If the range lies in a measurable quotient piece, the forward
representatives already lie in its saturated preimage. The inverse
lift on that restricted presentation uses the same original lift.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2

open Set

namespace BorelQuotientPresentation

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]

/-- The preimage of an ambient quotient piece is saturated. -/
theorem quotientPreimage_saturated (P : BorelQuotientPresentation Y)
    (A : Set (Quotient P.relation)) :
    ∀ ⦃x y : Y⦄, P.relation.r x y → x ∈ P.quotientMap ⁻¹' A → y ∈ P.quotientMap ⁻¹' A := by
  intro x y hxy hx
  change P.quotientMap y ∈ A
  exact P.quotientMap_eq_iff.mpr hxy ▸ hx

end BorelQuotientPresentation

namespace ClasswiseBorelEmbedding

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]
  {S : BorelQuotientPresentation X} {P : BorelQuotientPresentation Y}
  {A : Set (Quotient P.relation)}
  (F : ClasswiseBorelEmbedding S P) (hA : MeasurableSet A) (hRange : range F.map ⊆ A)

/-- Restrict the target to a measurable quotient piece containing the range. -/
noncomputable def restrictTarget :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' A : Set Y) :=
      (hA.preimage P.measurable_quotientMap).standardBorel
    ClasswiseBorelEmbedding S (P.restrict (hA.preimage P.measurable_quotientMap)) := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' A : Set Y) :=
    (hA.preimage P.measurable_quotientMap).standardBorel
  let U := P.quotientMap ⁻¹' A
  let hU : MeasurableSet U := hA.preimage P.measurable_quotientMap
  let R := P.restrict hU
  let I := P.restrictEmbedding hU (P.quotientPreimage_saturated A)
  let toRestricted (x : X) : U :=
    ⟨F.forwardLift x, by
      change P.quotientMap (F.forwardLift x) ∈ A
      rw [F.forwardLift_quotient]
      exact hRange (mem_range_self (S.quotientMap x))⟩
  have hInclude (y : U) : I.map (R.quotientMap y) = P.quotientMap y.val :=
    P.restrictMap_quotientMap hU y
  have hForward (x : X) : I.map (R.quotientMap (toRestricted x)) = F.map (S.quotientMap x) :=
    (hInclude (toRestricted x)).trans (F.forwardLift_quotient x)
  let q : Quotient S.relation → Quotient R.relation :=
    Quotient.lift (fun x ↦ R.quotientMap (toRestricted x)) (fun x y h ↦
      I.map_embedding.injective ((hForward x).trans
        ((congrArg F.map (S.quotientMap_eq_iff.mpr h)).trans (hForward y).symm)))
  have hMap (a : Quotient S.relation) : I.map (q a) = F.map a := by
    obtain ⟨x, rfl⟩ := S.quotientMap_surjective a
    exact hForward x
  have hComp : I.map ∘ q = F.map := funext hMap
  have hInj : Function.Injective q := fun a b hab ↦
    F.map_embedding.injective ((hMap a).symm.trans ((congrArg I.map hab).trans (hMap b)))
  have hMeas : Measurable q := I.map_embedding.measurable_comp_iff.mp
    (hComp.symm ▸ F.map_embedding.measurable)
  have hEmb : MeasurableEmbedding q := by
    refine ⟨hInj, hMeas, fun B hB ↦ I.map_embedding.measurableSet_image.mp ?_⟩
    rw [← Set.image_comp, hComp]
    exact F.map_embedding.measurableSet_image.mpr hB
  let toAmbient (y : {y : U // R.quotientMap y ∈ range q}) :
      {y : Y // P.quotientMap y ∈ range F.map} :=
    ⟨y.val.val, by
      obtain ⟨a, ha⟩ := y.property
      exact ⟨a, (hMap a).symm.trans ((congrArg I.map ha).trans (hInclude y.val))⟩⟩
  refine
    { map := q
      map_embedding := hEmb
      forwardLift := toRestricted
      measurable_forwardLift := F.measurable_forwardLift.subtype_mk
      forwardLift_quotient := fun _ ↦ rfl
      inverseLift := F.inverseLift ∘ toAmbient
      measurable_inverseLift := F.measurable_inverseLift.comp
        ((measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk)
      inverseLift_quotient := ?_ }
  intro y
  apply F.map_embedding.injective
  calc
    F.map (S.quotientMap (F.inverseLift (toAmbient y))) = P.quotientMap y.val.val :=
      F.map_quotientMap_inverseLift (toAmbient y)
    _ = I.map (R.quotientMap y.val) := (hInclude y.val).symm
    _ = I.map (q (hEmb.equivRange.symm ⟨R.quotientMap y.val, y.property⟩)) :=
      congrArg I.map (MeasurableCantorBernstein.map_equivRange_symm hEmb y.property).symm
    _ = F.map (hEmb.equivRange.symm ⟨R.quotientMap y.val, y.property⟩) := hMap _

/-- Restriction leaves the forward representative itself unchanged. -/
theorem restrictTarget_forwardLift_val (x : X) :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' A : Set Y) :=
      (hA.preimage P.measurable_quotientMap).standardBorel
    ((F.restrictTarget hA hRange).forwardLift x).val = F.forwardLift x := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' A : Set Y) :=
    (hA.preimage P.measurable_quotientMap).standardBorel
  rfl

/-- Inclusion of the restricted quotient recovers the original map. -/
theorem restrictTarget_map (a : Quotient S.relation) :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' A : Set Y) :=
      (hA.preimage P.measurable_quotientMap).standardBorel
    (P.restrictEmbedding (hA.preimage P.measurable_quotientMap)
      (P.quotientPreimage_saturated A)).map ((F.restrictTarget hA hRange).map a) = F.map a := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' A : Set Y) :=
    (hA.preimage P.measurable_quotientMap).standardBorel
  obtain ⟨x, rfl⟩ := S.quotientMap_surjective a
  let E := F.restrictTarget hA hRange
  let I := P.restrictEmbedding (hA.preimage P.measurable_quotientMap)
    (P.quotientPreimage_saturated A)
  calc
    I.map (E.map (S.quotientMap x)) =
        I.map ((P.restrict (hA.preimage P.measurable_quotientMap)).quotientMap
          (E.forwardLift x)) :=
      congrArg I.map (E.forwardLift_quotient x).symm
    _ = P.quotientMap (F.forwardLift x) :=
      P.restrictMap_quotientMap (hA.preimage P.measurable_quotientMap) (E.forwardLift x)
    _ = F.map (S.quotientMap x) := F.forwardLift_quotient x

/-- On a restricted representative in the image, the inverse lift is the
original inverse lift of that same ambient representative. -/
theorem restrictTarget_inverseLift :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' A : Set Y) :=
      (hA.preimage P.measurable_quotientMap).standardBorel
    ∀ (y : {y : (P.quotientMap ⁻¹' A : Set Y) //
        (P.restrict (hA.preimage P.measurable_quotientMap)).quotientMap y ∈
          range (F.restrictTarget hA hRange).map})
      (hy : P.quotientMap y.val.val ∈ range F.map),
      (F.restrictTarget hA hRange).inverseLift y = F.inverseLift ⟨y.val.val, hy⟩ := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' A : Set Y) :=
    (hA.preimage P.measurable_quotientMap).standardBorel
  intro y hy
  rfl

end ClasswiseBorelEmbedding
end Papers.DixmierSpectra260926319v2
