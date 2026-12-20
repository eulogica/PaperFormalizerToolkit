module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientRestriction
public import Papers.DixmierSpectra260926319v2.Certificate.ClasswiseCorePasting

/-!
# The classwise equivalence between an increment and its image

The reservoir embedding starts from the quotient of the saturated
representatives of the active increment. The identification with the
actual quotient piece turns this embedding into the equivalence onto its
image that is pasted to the old core map.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {M : Set (Quotient P.relation)}

local notation "restricted(" hM ")" => P.restrict (MeasurableSet.preimage hM P.measurable_quotientMap)

namespace ClasswiseBorelPieceEquivalence

/-- Transfer the classwise embedding of the restricted representatives
to the actual quotient piece and take its exact measurable image. -/
noncomputable def ofRestrictedEmbedding
    (hM : MeasurableSet M) :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' M : Set X) :=
      (hM.preimage P.measurable_quotientMap).standardBorel
    ∀ (c : Quotient (restricted(hM)).relation ≃ᵐ M)
      (hc : ∀ x, c ((restricted(hM)).quotientMap x) = pieceQuotientMap P M x)
      (F : ClasswiseBorelEmbedding (restricted(hM)) R),
      ClasswiseBorelPieceEquivalence P R M (range F.map) := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' M : Set X) :=
    (hM.preimage P.measurable_quotientMap).standardBorel
  intro c hc F
  exact
    { quotientEquiv := c.symm.trans F.map_embedding.equivRange
      forwardLift x := ⟨F.forwardLift x, ⟨(restricted(hM)).quotientMap x, (F.forwardLift_quotient x).symm⟩⟩
      measurable_forwardLift := F.measurable_forwardLift.subtype_mk
      forward_commutes := by
        intro x
        apply Subtype.ext
        change R.quotientMap (F.forwardLift x) =
          (F.map_embedding.equivRange (c.symm (pieceQuotientMap P M x))).val
        rw [F.forwardLift_quotient, ← hc x, MeasurableEquiv.symm_apply_apply,
          MeasurableEmbedding.equivRange_apply]
      inverseLift := F.inverseLift
      measurable_inverseLift := F.measurable_inverseLift
      inverse_commutes := by
        intro y
        change pieceQuotientMap P M (F.inverseLift y) =
          c (F.map_embedding.equivRange.symm (pieceQuotientMap R (range F.map) y))
        rw [← hc (F.inverseLift y), F.inverseLift_quotient] <;> rfl }

/-- The quotient component is the embedding on the restricted quotient,
transported through the piece identification. -/
theorem ofRestrictedEmbedding_quotientEquiv_val
    (hM : MeasurableSet M) :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' M : Set X) :=
      (hM.preimage P.measurable_quotientMap).standardBorel
    ∀ (c : Quotient (restricted(hM)).relation ≃ᵐ M)
      (hc : ∀ x, c ((restricted(hM)).quotientMap x) = pieceQuotientMap P M x)
      (F : ClasswiseBorelEmbedding (restricted(hM)) R) (q : M),
      ((ofRestrictedEmbedding hM c hc F).quotientEquiv q).val = F.map (c.symm q) := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' M : Set X) :=
    (hM.preimage P.measurable_quotientMap).standardBorel
  intro c hc F q
  exact congrArg Subtype.val (MeasurableEmbedding.equivRange_apply F.map_embedding (c.symm q))

end ClasswiseBorelPieceEquivalence
end Papers.DixmierSpectra260926319v2.Certificate
