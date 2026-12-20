module

public import Papers.DixmierSpectra260926319v2.Certificate.CHTransfiniteHistory

/-!
# Attaching a new stage to its decoded predecessor history

The predecessor frames retain the edges needed by the local construction.
A family of coherent incoming transitions gives a new frame. At a
successor, that family comes from composition through the last old stage.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.CHHistoryFrame

open Set

universe u v w

variable {I : Type v} [LinearOrder I]
  {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {Extra : I → CHStagePackage P R → Type w} {i : I}
  (past : ∀ j, j < i → CHHistoryFrame Extra j)
  (next : CHStagePackage P R) (payload : Extra i next)

local notation "previous" => (fun j : Set.Iio i => past (Subtype.val j) (Subtype.property j))

/-- Store exact predecessor stages as sources for the supplied transitions. -/
def insertStage (incoming : ∀ j : Set.Iio i, (previous j).current.Transition next) :
    CHHistoryFrame Extra i where
  current := next
  payload := payload
  source j hj := (past j hj).current
  incoming j hj := incoming ⟨j, hj⟩

/-- Incoming transitions with the composition law give a valid new frame,
provided the predecessor transitions agree with the stored strict arrows. -/
theorem insertStage_compatible
    (old : ∀ j k : Set.Iio i, j ≤ k → (previous j).current.Transition (previous k).current)
    (hRead : ∀ j k (h : j < k), ∃ hp : (previous k).source j.val h = (previous j).current,
      old j k h.le = (previous k).castIncoming j.val h hp)
    (incoming : ∀ j : Set.Iio i, (previous j).current.Transition next)
    (hComp : ∀ j k (h : j ≤ k),
      CHStagePackage.Transition.trans (previous j).current (previous k).current next
        (old j k h) (incoming k) = incoming j) :
    CompatibleWith past (insertStage past next payload incoming) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro j k hjk hk hp
  let k' : Set.Iio i := ⟨k, hk⟩
  let j' : Set.Iio i := ⟨j, hjk.trans hk⟩
  have h : j' < k' := hjk
  obtain ⟨_, hArrow⟩ := hRead j' k' h
  have hExact : old j' k' h.le = (past k hk).castIncoming j hjk hp := hArrow
  change CHStagePackage.Transition.trans (previous j').current (previous k').current next
    ((past k hk).castIncoming j hjk hp) (incoming k') = incoming j'
  exact (congrArg
    (fun e => CHStagePackage.Transition.trans (previous j').current (previous k').current next
      e (incoming k')) hExact.symm).trans (hComp j' k' h.le)

/-- At a successor, form coherent incoming transitions by composing the
single successor transition with the earlier transitions to the last stage.
The direct transition from that last stage is preserved. -/
theorem exists_successorIncoming_of_last
    (hPast : ∀ j (hj : j < i),
      CompatibleWith (fun k hk => past k (hk.trans hj)) (past j hj))
    (last : Set.Iio i) (hLast : ∀ j : Set.Iio i, j ≤ last)
    (step : (previous last).current.Transition next) :
    ∃ incoming : ∀ j : Set.Iio i, (previous j).current.Transition next,
      CompatibleWith past (insertStage past next payload incoming) ∧ incoming last = step := by
  obtain ⟨old, hRefl, hRead, hComp⟩ := exists_coherentTransitions_of_frames
    (domain := Set.Iio i) (fun hj hk => hj.trans hk) previous (fun j => hPast j.val j.property)
  let incoming (j : Set.Iio i) : (previous j).current.Transition next :=
    CHStagePackage.Transition.trans (previous j).current (previous last).current next
      (old j last (hLast j)) step
  refine ⟨incoming, insertStage_compatible past next payload old hRead incoming ?_, ?_⟩
  · intro j k hjk
    let a := (previous j).current
    let b := (previous k).current
    let c := (previous last).current
    change CHStagePackage.Transition.trans a b next (old j k hjk)
        (CHStagePackage.Transition.trans b c next (old k last (hLast k)) step) =
      CHStagePackage.Transition.trans a c next (old j last (hLast j)) step
    have hAssoc := @CHStageExtension.trans_assoc X Y a.labels b.labels c.labels next.labels
      _ _ _ _ a.measurableLabels a.standardLabels b.measurableLabels b.standardLabels
      c.measurableLabels c.standardLabels next.measurableLabels next.standardLabels
      P R a.stage b.stage c.stage next.stage (old j k hjk) (old k last (hLast k)) step
    exact hAssoc.symm.trans
      (congrArg (fun e => CHStagePackage.Transition.trans a c next e step)
        (hComp j k last hjk (hLast k)))
  · change CHStagePackage.Transition.trans (previous last).current (previous last).current next
      (old last last le_rfl) step = step
    rw [hRefl] <;> exact CHStagePackage.Transition.refl_trans (previous last).current next step

end Papers.DixmierSpectra260926319v2.Certificate.CHHistoryFrame
