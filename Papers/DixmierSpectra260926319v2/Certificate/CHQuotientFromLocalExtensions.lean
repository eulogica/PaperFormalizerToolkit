module

public import Papers.DixmierSpectra260926319v2.Certificate.CHTransfiniteHistory
public import Papers.DixmierSpectra260926319v2.Certificate.CHQuotientEventScheduling
public import Papers.DixmierSpectra260926319v2.Certificate.CHScheduledQuotientEquivalence

/-!
# Applying the transfinite history to scheduled quotient events

The local extension must fix any test assigned at its index. If each
of the two schedules reaches every measurable event, the completed
coherent history gives the ordinary measurable quotient equivalence.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

universe u v w

variable {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}

/-- An absent test imposes no condition on that side at the given index. -/
def CHStagePackage.FixesTests (a : CHStagePackage P R)
    (left : Option (MeasurableQuotientEvent P)) (right : Option (MeasurableQuotientEvent R)) : Prop :=
  letI : MeasurableSpace a.labels := a.measurableLabels
  letI : StandardBorelSpace a.labels := a.standardLabels
  (∀ A : MeasurableQuotientEvent P, left = some A →
    a.stage.left.sectionEvent ((Subtype.val : a.stage.left.core → _) ⁻¹' A.val) = A.val) ∧
  (∀ B : MeasurableQuotientEvent R, right = some B →
    a.stage.right.sectionEvent ((Subtype.val : a.stage.right.core → _) ⁻¹' B.val) = B.val)

/-- A local construction at every index of a well-order gives the final
quotient equivalence when it extends the earlier stages, preserves their
invariants, and fixes the tests of the two exhaustive schedules. -/
theorem nonempty_measurableQuotientEquiv_of_localScheduledExtensions
    {I : Type v} [LinearOrder I] [WellFoundedLT I]
    (Extra : I → CHStagePackage P R → Type w) [∀ i, Nonempty (CHHistoryFrame Extra i)]
    (testLeft : I → Option (MeasurableQuotientEvent P))
    (testRight : I → Option (MeasurableQuotientEvent R))
    (hLeft : ∀ A : MeasurableQuotientEvent P, ∃ i, testLeft i = some A)
    (hRight : ∀ B : MeasurableQuotientEvent R, ∃ i, testRight i = some B)
    (Invariant : ∀ i, (∀ j, j < i → CHHistoryFrame Extra j) → CHHistoryFrame Extra i → Prop)
    (extend : ∀ (i : I) (past : ∀ j, j < i → CHHistoryFrame Extra j),
      (∀ (j : I) (hj : j < i),
        let prev := fun k (hk : k < j) => past k (hk.trans hj)
        CHHistoryFrame.CompatibleWith prev (past j hj) ∧
          Invariant j prev (past j hj) ∧ (past j hj).current.FixesTests (testLeft j) (testRight j)) →
      ∃ f, CHHistoryFrame.CompatibleWith past f ∧
        Invariant i past f ∧ f.current.FixesTests (testLeft i) (testRight i)) :
    Nonempty (Quotient P.relation ≃ᵐ Quotient R.relation) := by
  obtain ⟨f, hf, transition, _, _⟩ :=
    CHHistoryFrame.exists_coherentFrames_of_localExtensions
      (fun i past next => Invariant i past next ∧ next.current.FixesTests (testLeft i) (testRight i))
      extend
  let T (i : I) := (f i).current.labels
  letI : ∀ i, MeasurableSpace (T i) := fun i => (f i).current.measurableLabels
  letI : ∀ i, StandardBorelSpace (T i) := fun i => (f i).current.standardLabels
  let stages (i : I) : CHQuotientStage (T := T i) P R := (f i).current.stage
  have hFixedLeft (A : Set (Quotient P.relation)) (hA : MeasurableSet A) :
      ∃ i, (stages i).left.sectionEvent ((Subtype.val : (stages i).left.core → _) ⁻¹' A) = A := by
    obtain ⟨i, hi⟩ := hLeft ⟨A, hA⟩
    exact ⟨i, (hf i).2.1 ⟨A, hA⟩ hi⟩
  have hFixedRight (B : Set (Quotient R.relation)) (hB : MeasurableSet B) :
      ∃ i, (stages i).right.sectionEvent ((Subtype.val : (stages i).right.core → _) ⁻¹' B) = B := by
    obtain ⟨i, hi⟩ := hRight ⟨B, hB⟩
    exact ⟨i, (hf i).2.2 ⟨B, hB⟩ hi⟩
  obtain ⟨e, _⟩ := exists_measurableQuotientEquiv_of_scheduledStages stages transition hFixedLeft hFixedRight
  exact ⟨e⟩

end Papers.DixmierSpectra260926319v2.Certificate
