module

public import Papers.DixmierSpectra260926319v2.Certificate.EssentiallyHyperfiniteQuotientPiece
public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientRestriction

/-!
# Matching the images of two embeddings with a common source

The shared source quotient identifies the two Borel ranges. Composing
the inverse representative lift of one embedding with the forward lift
of the other gives both classwise lifts on the actual pieces.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

variable {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {S : BorelQuotientPresentation Z}

/-- The classwise equivalence of the two images of one presenting quotient. -/
noncomputable def ClasswiseBorelPieceEquivalence.ofCommonSource
    (F : ClasswiseBorelEmbedding S P) (G : ClasswiseBorelEmbedding S R) :
    ClasswiseBorelPieceEquivalence P R (range F.map) (range G.map) where
  quotientEquiv := F.map_embedding.equivRange.symm.trans G.map_embedding.equivRange
  forwardLift x := ⟨G.forwardLift (F.inverseLift x),
    ⟨S.quotientMap (F.inverseLift x), (G.forwardLift_quotient _).symm⟩⟩
  measurable_forwardLift := (G.measurable_forwardLift.comp F.measurable_inverseLift).subtype_mk
  forward_commutes := by
    intro x
    apply Subtype.ext
    change R.quotientMap (G.forwardLift (F.inverseLift x)) =
      (G.map_embedding.equivRange (F.map_embedding.equivRange.symm
        (pieceQuotientMap P (range F.map) x))).val
    rw [G.forwardLift_quotient, F.inverseLift_quotient, MeasurableEmbedding.equivRange_apply] <;> rfl
  inverseLift y := ⟨F.forwardLift (G.inverseLift y),
    ⟨S.quotientMap (G.inverseLift y), (F.forwardLift_quotient _).symm⟩⟩
  measurable_inverseLift := (F.measurable_forwardLift.comp G.measurable_inverseLift).subtype_mk
  inverse_commutes := by
    intro y
    apply Subtype.ext
    change P.quotientMap (F.forwardLift (G.inverseLift y)) =
      (F.map_embedding.equivRange (G.map_embedding.equivRange.symm
        (pieceQuotientMap R (range G.map) y))).val
    rw [F.forwardLift_quotient, G.inverseLift_quotient, MeasurableEmbedding.equivRange_apply] <;> rfl

/-- The range of a classwise embedding of parameterized eventual equality
is essentially hyperfinite. Its inverse lift supplies the reduction. -/
theorem EssentiallyHyperfinitePiece.range_of_parametrizedE0Embedding
    {T : Type*} [MeasurableSpace T] [StandardBorelSpace T]
    (F : ClasswiseBorelEmbedding (parametrizedEventualEqualityPresentation T) P) :
    EssentiallyHyperfinitePiece P (range F.map) := by
  let Q := parametrizedEventualEqualityPresentation T
  obtain ⟨code, hCode, hInj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated T
  refine ⟨encodeParametrizedE0 code ∘ F.inverseLift,
    (measurable_encodeParametrizedE0 hCode).comp F.measurable_inverseLift, ?_⟩
  intro x y
  have hRel : P.relation.r x.val y.val ↔ Q.relation.r (F.inverseLift x) (F.inverseLift y) := by
    rw [← P.quotientMap_eq_iff, ← Q.quotientMap_eq_iff]
    rw [← F.map_quotientMap_inverseLift x, ← F.map_quotientMap_inverseLift y]
    exact F.map_embedding.injective.eq_iff
  exact hRel.trans (encodeParametrizedE0_reduces hInj (F.inverseLift x) (F.inverseLift y))

end Papers.DixmierSpectra260926319v2.Certificate
