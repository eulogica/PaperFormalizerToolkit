module

public import Papers.DixmierSpectra260926319v2.Certificate.IdealisticQuotient
public import Papers.DixmierSpectra260926319v2.Certificate.EventualEqualityQuotient

/-!
# Classwise Borel embeddings from idealistic reductions

The image of each quotient-measurable set is Borel by applying the image
theorem for strongly idealistic relations to its invariant preimage. The inverse lift
on the entire saturated image comes from the same result with the full carrier.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

universe u v

variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]

/-- A Borel reduction from a strongly idealistic relation gives a classwise Borel
embedding with that reduction as its forward lift. -/
theorem classwiseBorelEmbedding_with_forwardLift_of_idealistic_reduction
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (hI : StronglyIdealistic.{u, v} P.relation) (f : X → Y) (hf : Measurable f)
    (hReduce : ∀ x x', P.relation.r x x' ↔ R.relation.r (f x) (f x')) :
    ∃ e : ClasswiseBorelEmbedding P R, e.forwardLift = f := by
  let q : Quotient P.relation → Quotient R.relation :=
    Quotient.lift (fun x ↦ R.quotientMap (f x))
      (fun x x' h ↦ R.quotientMap_eq_iff.2 ((hReduce x x').1 h))
  have hQ (x : X) : q (P.quotientMap x) = R.quotientMap (f x) :=
    congrArg q (P.quotientMap_eq_mk x)
  have hInj : Function.Injective q := by
    intro a b hab
    obtain ⟨x, rfl⟩ := P.quotientMap_surjective a
    obtain ⟨x', rfl⟩ := P.quotientMap_surjective b
    apply P.quotientMap_eq_iff.2
    apply (hReduce x x').2
    exact R.quotientMap_eq_iff.1 ((hQ x).symm.trans (hab.trans (hQ x')))
  have hMeas : Measurable q := by
    intro V hV
    apply P.measurableSet_quotient_iff.2
    have hPreimage : P.quotientMap ⁻¹' (q ⁻¹' V) =
        (R.quotientMap ∘ f) ⁻¹' V := by
      ext x
      simp only [mem_preimage, Function.comp_apply, hQ]
    rw [hPreimage]
    exact (R.measurable_quotientMap.comp hf) hV
  have hImagePreimage (U : Set (Quotient P.relation)) :
      R.quotientMap ⁻¹' (q '' U) =
        saturatedReductionImage R.relation f (P.quotientMap ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      obtain ⟨x, rfl⟩ := P.quotientMap_surjective z
      exact ⟨x, hz, R.quotientMap_eq_iff.1 ((hQ x).symm.trans hzy)⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨P.quotientMap x, hx, (hQ x).trans (R.quotientMap_eq_iff.2 hxy)⟩
  have hEmb : MeasurableEmbedding q := by
    refine ⟨hInj, hMeas, ?_⟩
    intro U hU
    apply R.measurableSet_quotient_iff.2
    rw [hImagePreimage U]
    have hInvariant :
        ∀ ⦃x y⦄, P.relation.r x y → x ∈ P.quotientMap ⁻¹' U →
          y ∈ P.quotientMap ⁻¹' U := by
      intro x y hxy hx
      change P.quotientMap y ∈ U
      exact P.quotientMap_eq_iff.2 hxy ▸ hx
    exact (idealistic_images_and_inverse_lifts P R hI f hf hReduce
      (P.quotientMap ⁻¹' U) (P.measurable_quotientMap hU) hInvariant).1
  have hUniv : ∀ ⦃x y : X⦄, P.relation.r x y → x ∈ (univ : Set X) → y ∈ univ := by
    intro x y _ _
    exact mem_univ y
  obtain ⟨_, g, hg, hRight, _⟩ := idealistic_images_and_inverse_lifts
    P R hI f hf hReduce univ MeasurableSet.univ hUniv
  let D : Set Y := R.quotientMap ⁻¹' range q
  have hDomain : D = saturatedReductionImage R.relation f (univ : Set X) := by
    simpa only [D, image_univ, preimage_univ] using
      hImagePreimage (univ : Set (Quotient P.relation))
  let enter (y : D) : saturatedReductionImage R.relation f (univ : Set X) :=
    ⟨y.val, hDomain ▸ y.property⟩
  let inverse (y : D) : X := (g (enter y)).val
  have hEnter : Measurable enter := measurable_subtype_coe.subtype_mk
  refine ⟨{ map := q
            map_embedding := hEmb
            forwardLift := f
            measurable_forwardLift := hf
            forwardLift_quotient := fun x ↦ (hQ x).symm
            inverseLift := inverse
            measurable_inverseLift := measurable_subtype_coe.comp (hg.comp hEnter)
            inverseLift_quotient := ?_ }, rfl⟩
  intro y
  apply hInj
  exact ((hQ (inverse y)).trans (R.quotientMap_eq_iff.2 (hRight (enter y)))).trans
    (MeasurableCantorBernstein.map_equivRange_symm hEmb y.property).symm

/-- The classwise embedding of a labeled essentially hyperfinite strongly idealistic
relation into the parameterized eventual-equality relation. Its forward lift
keeps the prescribed label as its first coordinate. -/
theorem classwiseBorelEmbedding_labeled_essentiallyHyperfinite
    (P : BorelQuotientPresentation X) (hI : StronglyIdealistic.{u, v} P.relation)
    (T : Type v) [MeasurableSpace T] [StandardBorelSpace T]
    (label : X → T) (hLabel : Measurable label)
    (hInvariant : ∀ x y, P.relation.r x y → label x = label y)
    (f : X → ℕ → Bool) (hf : Measurable f)
    (hReduce : ∀ x y, P.relation.r x y ↔ beckerKechrisE0 (f x) (f y)) :
    ∃ e : ClasswiseBorelEmbedding P (parametrizedEventualEqualityPresentation T),
      e.forwardLift = fun x ↦ (label x, f x) := by
  apply classwiseBorelEmbedding_with_forwardLift_of_idealistic_reduction
    P (parametrizedEventualEqualityPresentation T) hI _ (hLabel.prodMk hf)
  intro x y
  change P.relation.r x y ↔ label x = label y ∧ beckerKechrisE0 (f x) (f y)
  exact ⟨fun h ↦ ⟨hInvariant x y h, (hReduce x y).1 h⟩, fun h ↦ (hReduce x y).2 h.2⟩

end Papers.DixmierSpectra260926319v2.Certificate

end
