module

public import Papers.DixmierSpectra260926319v2.Certificate.CHQuotientStage

/-!
# Composition of compatibility between stages

Successor coherence propagates to every earlier stage. Core maps agree
on inclusions, and the trace of an earlier section event on the middle
core is the event used for the next extension.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

namespace CHQuotientSide

variable {X T D : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace D] [StandardBorelSpace D]
  {P : BorelQuotientPresentation X}

/-- Restriction to an earlier core absorbs a later retraction in the
opposite order, just by agreement on the nested cores. -/
theorem sectionEvent_absorption_of_core_subset
    (earlier : CHQuotientSide (T := T) P) (later : CHQuotientSide (T := D) P)
    (h : earlier.core ⊆ later.core) (A : Set (Quotient P.relation)) :
    earlier.sectionEvent ((Subtype.val : earlier.core → _) ⁻¹'
      later.sectionEvent ((Subtype.val : later.core → _) ⁻¹' A)) =
      earlier.sectionEvent ((Subtype.val : earlier.core → _) ⁻¹' A) := by
  apply congrArg earlier.sectionEvent
  ext x
  exact QuotientRetraction.mem_extend_inside later.law later.label _ (Set.inclusion h x)

end CHQuotientSide

namespace CHStageExtension

variable {X Y T S D : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace T] [StandardBorelSpace T]
  [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace D] [StandardBorelSpace D]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {a : CHQuotientStage (T := T) P R} {b : CHQuotientStage (T := S) P R}
  {c : CHQuotientStage (T := D) P R}

/-- Compose the bonding maps, inclusions and coherence identities for
three ordered stages. -/
def trans (ab : CHStageExtension a b) (bc : CHStageExtension b c) : CHStageExtension a c where
  left_le := ab.left_le.trans bc.left_le
  right_le := ab.right_le.trans bc.right_le
  coreExtends := by
    intro q
    change c.coreEquiv.quotientEquiv (Set.inclusion bc.left_le (Set.inclusion ab.left_le q)) =
      Set.inclusion bc.right_le (Set.inclusion ab.right_le (a.coreEquiv.quotientEquiv q))
    rw [bc.coreExtends, ab.coreExtends]
  bond := ab.bond ∘ bc.bond
  measurable_bond := ab.measurable_bond.comp bc.measurable_bond
  surjective_bond := ab.surjective_bond.comp bc.surjective_bond
  left_factor := by
    intro q
    let p : (b.left.coreᶜ : Set (Quotient P.relation)) :=
      ⟨q.val, fun h => q.property (bc.left_le h)⟩
    exact (congrArg ab.bond (bc.left_factor q)).trans (ab.left_factor p)
  right_factor := by
    intro q
    let p : (b.right.coreᶜ : Set (Quotient R.relation)) :=
      ⟨q.val, fun h => q.property (bc.right_le h)⟩
    exact (congrArg ab.bond (bc.right_factor q)).trans (ab.right_factor p)
  left_absorption := by
    intro B hB
    let U := (Subtype.val : b.left.core → _) ⁻¹' a.left.sectionEvent B
    have hU : MeasurableSet U := measurable_subtype_coe (a.left.measurableSet_sectionEvent hB)
    have hAbs := bc.left_absorption U hU
    rwa [show b.left.sectionEvent U = a.left.sectionEvent B from ab.left_absorption B hB] at hAbs
  right_absorption := by
    intro B hB
    let U := (Subtype.val : b.right.core → _) ⁻¹' a.right.sectionEvent B
    have hU : MeasurableSet U := measurable_subtype_coe (a.right.measurableSet_sectionEvent hB)
    have hAbs := bc.right_absorption U hU
    rwa [show b.right.sectionEvent U = a.right.sectionEvent B from ab.right_absorption B hB] at hAbs
  core_matching := by
    intro B hB
    let U := (Subtype.val : b.left.core → _) ⁻¹' a.left.sectionEvent B
    have hU : MeasurableSet U := measurable_subtype_coe (a.left.measurableSet_sectionEvent hB)
    have hLeft : b.left.sectionEvent U = a.left.sectionEvent B := ab.left_absorption B hB
    let V := a.coreEquiv.quotientEquiv '' B
    have hV : MeasurableSet V :=
      a.coreEquiv.quotientEquiv.measurableEmbedding.measurableSet_image.mpr hB
    have hRight : b.right.sectionEvent (b.coreEquiv.quotientEquiv '' U) = a.right.sectionEvent V :=
      (congrArg b.right.sectionEvent (ab.core_matching B hB)).trans (ab.right_absorption V hV)
    simpa only [hLeft, hRight] using bc.core_matching U hU

end CHStageExtension
end Papers.DixmierSpectra260926319v2.Certificate
