module

public import Papers.DixmierSpectra260926319v2.PaperCantorBernsteinLifts
import all Papers.DixmierSpectra260926319v2.PaperCantorBernsteinLifts

/-!
# Restrictions and composition of Borel quotient embeddings

For a measurable saturated set, the quotient of the restricted relation is
measurably identified with the corresponding piece of the ambient quotient.
The representative lifts are inclusion and restriction of the same point.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2

open Set

namespace BorelQuotientPresentation

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  (P : BorelQuotientPresentation X)

theorem quotientMap_eq_mk (x : X) : P.quotientMap x = Quotient.mk P.relation x := rfl

theorem quotientMap_surjective : Function.Surjective P.quotientMap := by
  intro q
  refine Quotient.inductionOn q (fun x ↦ ?_)
  exact ⟨x, P.quotientMap_eq_mk x⟩

theorem quotientMap_eq_iff {x y : X} :
    P.quotientMap x = P.quotientMap y ↔ P.relation.r x y := by
  rw [P.quotientMap_eq_mk x, P.quotientMap_eq_mk y]
  exact ⟨Quotient.exact, Quotient.sound⟩

/-- The restriction of the presenting relation to a measurable subtype. -/
def restrict {s : Set X} (hs : MeasurableSet s) :
    letI : StandardBorelSpace s := hs.standardBorel
    BorelQuotientPresentation s := by
  letI : StandardBorelSpace s := hs.standardBorel
  exact
    { relation := Setoid.comap (Subtype.val : s → X) P.relation
      relation_measurable :=
        ((measurable_subtype_coe.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp measurable_snd)) P.relation_measurable }

theorem restrict_rel_iff {s : Set X} (hs : MeasurableSet s) (x y : s) :
    letI : StandardBorelSpace s := hs.standardBorel
    (P.restrict hs).relation.r x y ↔ P.relation.r x.val y.val :=
  Iff.rfl

/-- The quotient map induced by inclusion of the restricted representatives. -/
def restrictMap {s : Set X} (hs : MeasurableSet s) :
    letI : StandardBorelSpace s := hs.standardBorel
    Quotient (P.restrict hs).relation → Quotient P.relation :=
  Quotient.lift (fun x : s ↦ P.quotientMap x.val)
    (fun x y h ↦ P.quotientMap_eq_iff.2 ((P.restrict_rel_iff hs x y).1 h))

theorem restrictMap_quotientMap {s : Set X} (hs : MeasurableSet s) (x : s) :
    letI : StandardBorelSpace s := hs.standardBorel
    P.restrictMap hs ((P.restrict hs).quotientMap x) = P.quotientMap x.val := by
  letI : StandardBorelSpace s := hs.standardBorel
  exact congrArg (P.restrictMap hs) ((P.restrict hs).quotientMap_eq_mk x)

theorem range_restrictMap {s : Set X} (hs : MeasurableSet s) :
    letI : StandardBorelSpace s := hs.standardBorel
    range (P.restrictMap hs) = P.quotientMap '' s := by
  letI : StandardBorelSpace s := hs.standardBorel
  ext q
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := (P.restrict hs).quotientMap_surjective z
    exact ⟨x.val, x.property, (P.restrictMap_quotientMap hs x).symm.trans hz⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(P.restrict hs).quotientMap ⟨x, hx⟩, P.restrictMap_quotientMap hs ⟨x, hx⟩⟩

/-- For a saturated restriction, inclusion induces a classwise Borel embedding. -/
noncomputable def restrictEmbedding {s : Set X} (hs : MeasurableSet s)
    (hSat : ∀ ⦃x y⦄, P.relation.r x y → x ∈ s → y ∈ s) :
    letI : StandardBorelSpace s := hs.standardBorel
    ClasswiseBorelEmbedding (P.restrict hs) P := by
  letI : StandardBorelSpace s := hs.standardBorel
  let R := P.restrict hs
  let q := P.restrictMap hs
  have hInj : Function.Injective q := by
    intro a b h
    obtain ⟨x, rfl⟩ := R.quotientMap_surjective a
    obtain ⟨y, rfl⟩ := R.quotientMap_surjective b
    apply R.quotientMap_eq_iff.2
    apply (P.restrict_rel_iff hs x y).2
    exact P.quotientMap_eq_iff.1 (by
      simpa only [q, R, P.restrictMap_quotientMap] using h)
  have hMeas : Measurable q := by
    intro A hA
    apply R.measurableSet_quotient_iff.2
    have hEq : R.quotientMap ⁻¹' (q ⁻¹' A) =
        (Subtype.val : s → X) ⁻¹' (P.quotientMap ⁻¹' A) := by
      ext x
      simp only [mem_preimage, q, R, P.restrictMap_quotientMap]
    rw [hEq]
    exact measurable_subtype_coe (P.measurable_quotientMap hA)
  have hImage (B : Set (Quotient R.relation)) :
      P.quotientMap ⁻¹' (q '' B) =
        (Subtype.val : s → X) '' (R.quotientMap ⁻¹' B) := by
    ext x
    constructor
    · rintro ⟨z, hz, hzx⟩
      obtain ⟨y, rfl⟩ := R.quotientMap_surjective z
      have hyx : P.relation.r y.val x :=
        P.quotientMap_eq_iff.1 ((P.restrictMap_quotientMap hs y).symm.trans hzx)
      let w : s := ⟨x, hSat hyx y.property⟩
      have hw : R.quotientMap y = R.quotientMap w :=
        R.quotientMap_eq_iff.2 ((P.restrict_rel_iff hs y w).2 hyx)
      refine ⟨w, ?_, rfl⟩
      change R.quotientMap w ∈ B
      rw [← hw]
      exact hz
    · rintro ⟨y, hy, rfl⟩
      exact ⟨R.quotientMap y, hy, P.restrictMap_quotientMap hs y⟩
  have hEmb : MeasurableEmbedding q := by
    refine ⟨hInj, hMeas, ?_⟩
    intro B hB
    apply P.measurableSet_quotient_iff.2
    rw [hImage]
    exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image.2
      (R.measurable_quotientMap hB)
  have hInvMem (x : {x : X // P.quotientMap x ∈ range q}) : x.val ∈ s := by
    have hx : P.quotientMap x.val ∈ P.quotientMap '' s := by
      rw [← P.range_restrictMap hs]
      exact x.property
    obtain ⟨y, hy, hEq⟩ := hx
    exact hSat (P.quotientMap_eq_iff.1 hEq) hy
  let inv (x : {x : X // P.quotientMap x ∈ range q}) : s := ⟨x.val, hInvMem x⟩
  have hInv : Measurable inv := measurable_subtype_coe.subtype_mk (h := hInvMem)
  refine
    { map := q
      map_embedding := hEmb
      forwardLift := Subtype.val
      measurable_forwardLift := measurable_subtype_coe
      forwardLift_quotient := fun x ↦ (P.restrictMap_quotientMap hs x).symm
      inverseLift := inv
      measurable_inverseLift := hInv
      inverseLift_quotient := ?_ }
  intro x
  apply hInj
  change P.restrictMap hs ((P.restrict hs).quotientMap (inv x)) =
    q (hEmb.equivRange.symm ⟨P.quotientMap x, x.property⟩)
  exact (P.restrictMap_quotientMap hs (inv x)).trans
    (MeasurableCantorBernstein.map_equivRange_symm hEmb x.property).symm

theorem range_restrictEmbedding {s : Set X} (hs : MeasurableSet s)
    (hSat : ∀ ⦃x y⦄, P.relation.r x y → x ∈ s → y ∈ s) :
    letI : StandardBorelSpace s := hs.standardBorel
    range (P.restrictEmbedding hs hSat).map = P.quotientMap '' s :=
  P.range_restrictMap hs

/-- Identify the quotient of the restricted relation with its ambient quotient piece. -/
noncomputable def restrictQuotientEquiv {s : Set X} (hs : MeasurableSet s)
    (hSat : ∀ ⦃x y⦄, P.relation.r x y → x ∈ s → y ∈ s) :
    letI : StandardBorelSpace s := hs.standardBorel
    Quotient (P.restrict hs).relation ≃ᵐ (P.quotientMap '' s : Set (Quotient P.relation)) := by
  letI : StandardBorelSpace s := hs.standardBorel
  let F := P.restrictEmbedding hs hSat
  let castRange : range F.map ≃ᵐ (P.quotientMap '' s : Set (Quotient P.relation)) :=
    { toEquiv := Equiv.setCongr (P.range_restrictEmbedding hs hSat)
      measurable_toFun := measurable_subtype_coe.subtype_mk
      measurable_invFun := measurable_subtype_coe.subtype_mk }
  exact F.map_embedding.equivRange.trans castRange

theorem restrictQuotientEquiv_apply_quotientMap {s : Set X} (hs : MeasurableSet s)
    (hSat : ∀ ⦃x y⦄, P.relation.r x y → x ∈ s → y ∈ s) (x : s) :
    letI : StandardBorelSpace s := hs.standardBorel
    (P.restrictQuotientEquiv hs hSat ((P.restrict hs).quotientMap x)).val =
      P.quotientMap x.val := by
  letI : StandardBorelSpace s := hs.standardBorel
  change ((P.restrictEmbedding hs hSat).map_embedding.equivRange
    ((P.restrict hs).quotientMap x)).val = _
  exact (congrArg Subtype.val ((P.restrictEmbedding hs hSat).map_embedding.equivRange_apply
    ((P.restrict hs).quotientMap x))).trans (P.restrictMap_quotientMap hs x)

end BorelQuotientPresentation

namespace ClasswiseBorelEmbedding

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {S : BorelQuotientPresentation Z}

theorem map_quotientMap_inverseLift (F : ClasswiseBorelEmbedding P R)
    (y : {y : Y // R.quotientMap y ∈ range F.map}) :
    F.map (P.quotientMap (F.inverseLift y)) = R.quotientMap y := by
  rw [F.inverseLift_quotient]
  exact MeasurableCantorBernstein.map_equivRange_symm F.map_embedding y.property

/-- Compose classwise Borel embeddings, restricting the inverse lifts to the
representatives of the composite quotient image. -/
noncomputable def comp (G : ClasswiseBorelEmbedding R S) (F : ClasswiseBorelEmbedding P R) :
    ClasswiseBorelEmbedding P S := by
  let q := G.map ∘ F.map
  let D := {z : Z | S.quotientMap z ∈ range q}
  let toRangeG (z : D) : {z : Z // S.quotientMap z ∈ range G.map} :=
    ⟨z.val, by
      obtain ⟨a, ha⟩ := z.property
      exact ⟨F.map a, ha⟩⟩
  let toRangeF (z : D) : {y : Y // R.quotientMap y ∈ range F.map} :=
    ⟨G.inverseLift (toRangeG z), by
      obtain ⟨a, ha⟩ := z.property
      exact ⟨a, G.map_embedding.injective
        (ha.trans (G.map_quotientMap_inverseLift (toRangeG z)).symm)⟩⟩
  have hG : Measurable toRangeG := measurable_subtype_coe.subtype_mk
  have hF : Measurable toRangeF := (G.measurable_inverseLift.comp hG).subtype_mk
  have hEmb : MeasurableEmbedding q := G.map_embedding.comp F.map_embedding
  refine
    { map := q
      map_embedding := hEmb
      forwardLift := G.forwardLift ∘ F.forwardLift
      measurable_forwardLift := G.measurable_forwardLift.comp F.measurable_forwardLift
      forwardLift_quotient := fun x ↦
        (G.forwardLift_quotient (F.forwardLift x)).trans
          (congrArg G.map (F.forwardLift_quotient x))
      inverseLift := F.inverseLift ∘ toRangeF
      measurable_inverseLift := F.measurable_inverseLift.comp hF
      inverseLift_quotient := ?_ }
  intro z
  apply hEmb.injective
  calc
    q (P.quotientMap (F.inverseLift (toRangeF z))) =
        G.map (R.quotientMap (G.inverseLift (toRangeG z))) :=
      congrArg G.map (F.map_quotientMap_inverseLift (toRangeF z))
    _ = S.quotientMap z := G.map_quotientMap_inverseLift (toRangeG z)
    _ = q (hEmb.equivRange.symm ⟨S.quotientMap z, z.property⟩) :=
      (MeasurableCantorBernstein.map_equivRange_symm hEmb z.property).symm

end ClasswiseBorelEmbedding

end Papers.DixmierSpectra260926319v2

end
