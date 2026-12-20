module

public import Papers.DixmierSpectra260926319v2.Certificate.BaireCoordinateCode
public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientRestriction

/-!
# Quotient embeddings from coded witnesses

The coordinate partitions supply total Baire-space values before
the range and inverse conditions are imposed. The quotient construction
uses only the supplied codes, the saturated image, and the pointwise
identities from the coded-embedding lemma.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set BorelRealCode

local notation "Baire" => (ℕ → ℕ)

variable {X Y : Set Baire} [StandardBorelSpace X] [StandardBorelSpace Y]

/-- A forward coordinate code, a coded saturated image, and an inverse
coordinate code on representatives of that image. -/
structure CodedQuotientEmbeddingWitness (P : BorelQuotientPresentation X)
    (R : BorelQuotientPresentation Y) (gX : ℕ → Set X) (gY : ℕ → Set Y) where
  image : Set Y
  imageCode : ℕ → ℕ
  imageDenotes : Represents gY imageCode image
  forward : CoordinateCode gX
  forward_inTarget : ∀ x, forward.decode x ∈ Y
  forward_inImage : ∀ x, forward.decodeInto forward_inTarget x ∈ image
  backward : CoordinateCode (fun n => (Subtype.val : image → Y) ⁻¹' gY n)
  backward_inSource : ∀ y, backward.decode y ∈ X
  saturated : ∀ ⦃y z⦄, R.relation.r y z → y ∈ image → z ∈ image
  reduces : ∀ x x', P.relation.r x x' ↔
    R.relation.r (forward.decodeInto forward_inTarget x) (forward.decodeInto forward_inTarget x')
  inverse_after_forward : ∀ x, P.relation.r
    (backward.decodeInto backward_inSource ⟨forward.decodeInto forward_inTarget x, forward_inImage x⟩) x
  forward_after_inverse : ∀ y, R.relation.r
    (forward.decodeInto forward_inTarget (backward.decodeInto backward_inSource y)) y.val

namespace CodedQuotientEmbeddingWitness

variable {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
variable {gX : ℕ → Set X} {gY : ℕ → Set Y}

variable (w : CodedQuotientEmbeddingWitness P R gX gY)

/-- The decoded forward map into the image carrier. -/
noncomputable def forwardLift (x : X) : w.image :=
  ⟨w.forward.decodeInto w.forward_inTarget x, w.forward_inImage x⟩

/-- The decoded inverse on representatives from the image. -/
noncomputable def inverseLift (y : w.image) : X :=
  w.backward.decodeInto w.backward_inSource y

theorem image_measurable (hY : ∀ n, MeasurableSet (gY n)) : MeasurableSet w.image :=
  w.imageDenotes.measurableSet hY

theorem forwardLift_measurable (hX : ∀ n, MeasurableSet (gX n)) :
    Measurable w.forwardLift :=
  (w.forward.measurable_decodeInto hX w.forward_inTarget).subtype_mk (h := w.forward_inImage)

theorem inverseLift_measurable (hY : ∀ n, MeasurableSet (gY n)) :
    Measurable w.inverseLift :=
  w.backward.measurable_decodeInto (fun n => (hY n).preimage measurable_subtype_coe) w.backward_inSource

theorem inverse_respects {y z : w.image} (h : R.relation.r y.val z.val) :
    P.relation.r (w.inverseLift y) (w.inverseLift z) := by
  apply (w.reduces _ _).mpr
  exact R.relation.iseqv.trans (w.forward_after_inverse y)
    (R.relation.iseqv.trans h (R.relation.iseqv.symm (w.forward_after_inverse z)))

/-- The coded identities yield inverse measurable maps on the source
quotient and the quotient of the saturated image. -/
noncomputable def quotientEquiv (hX : ∀ n, MeasurableSet (gX n))
    (hY : ∀ n, MeasurableSet (gY n)) :
    letI : StandardBorelSpace w.image := (w.image_measurable hY).standardBorel
    Quotient P.relation ≃ᵐ Quotient (R.restrict (w.image_measurable hY)).relation := by
  letI : StandardBorelSpace w.image := (w.image_measurable hY).standardBorel
  let Rimage := R.restrict (w.image_measurable hY)
  refine
    { toFun := Quotient.map w.forwardLift fun x x' h => (w.reduces x x').mp h
      invFun := Quotient.map w.inverseLift fun _ _ h => w.inverse_respects h
      left_inv := ?_
      right_inv := ?_
      measurable_toFun :=
        measurable_from_quotient.mpr (measurable_quotient_mk''.comp (w.forwardLift_measurable hX))
      measurable_invFun :=
        measurable_from_quotient.mpr (measurable_quotient_mk''.comp (w.inverseLift_measurable hY)) }
  · intro q
    refine Quotient.inductionOn q (fun x => ?_)
    change Quotient.mk P.relation (w.inverseLift (w.forwardLift x)) = Quotient.mk P.relation x
    exact Quotient.sound (w.inverse_after_forward x)
  · intro q
    refine Quotient.inductionOn q (fun y => ?_)
    change Quotient.mk Rimage.relation (w.forwardLift (w.inverseLift y)) =
      Quotient.mk Rimage.relation y
    exact Quotient.sound (w.forward_after_inverse y)

/-- The supplied coded maps give a classwise Borel isomorphism onto the
quotient of the saturated image. -/
noncomputable def classwiseEquiv (hX : ∀ n, MeasurableSet (gX n))
    (hY : ∀ n, MeasurableSet (gY n)) :
    letI : StandardBorelSpace w.image := (w.image_measurable hY).standardBorel
    MeasurableCantorBernstein.ClasswiseBorelEquivalence P (R.restrict (w.image_measurable hY)) := by
  letI : StandardBorelSpace w.image := (w.image_measurable hY).standardBorel
  exact
    { quotientEquiv := w.quotientEquiv hX hY
      forwardLift := w.forwardLift
      measurable_forwardLift := w.forwardLift_measurable hX
      forward_commutes := fun _ => rfl
      inverseLift := w.inverseLift
      measurable_inverseLift := w.inverseLift_measurable hY
      inverse_commutes := fun _ => rfl }

/-- The coded witness induces the required measurable embedding of
the full quotient sigma-algebras, with its stated map on classes. -/
theorem exists_quotientMeasurableEmbedding (hX : ∀ n, MeasurableSet (gX n))
    (hY : ∀ n, MeasurableSet (gY n)) :
    ∃ F : Quotient P.relation → Quotient R.relation, MeasurableEmbedding F ∧
      range F = R.quotientMap '' w.image ∧
      ∀ x, F (P.quotientMap x) = R.quotientMap (w.forwardLift x).val := by
  let hS := w.image_measurable hY
  letI : StandardBorelSpace w.image := hS.standardBorel
  let I := R.restrictEmbedding hS w.saturated
  let E := w.quotientEquiv hX hY
  refine ⟨I.map ∘ E, I.map_embedding.comp E.measurableEmbedding, ?_, ?_⟩
  · have hRange : range (I.map ∘ E) = range I.map := by
      ext z
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨E q, hq⟩
      · rintro ⟨r, rfl⟩
        obtain ⟨q, rfl⟩ := E.surjective r
        exact ⟨q, rfl⟩
    exact hRange.trans (R.range_restrictEmbedding hS w.saturated)
  · intro x
    change R.restrictMap hS ((R.restrict hS).quotientMap (w.forwardLift x)) =
      R.quotientMap (w.forwardLift x).val
    exact R.restrictMap_quotientMap hS (w.forwardLift x)

end CodedQuotientEmbeddingWitness

end Papers.DixmierSpectra260926319v2.Certificate
