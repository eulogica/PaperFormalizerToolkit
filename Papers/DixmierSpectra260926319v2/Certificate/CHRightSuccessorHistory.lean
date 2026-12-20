module

public import Papers.DixmierSpectra260926319v2.Certificate.CHStageSymmetry
public import Papers.DixmierSpectra260926319v2.Certificate.CountableSuccessorHistory

/-!
# Right-active successors in the countable history

Apply the left-active construction with the presentations interchanged.
Restore the original source stages of the resulting transitions by
double-swap equality. The transport preserves the bonding functions.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

namespace CHStageExtension

variable {X Y T D : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace D] [StandardBorelSpace D]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {a a' : CHQuotientStage (T := T) P R} {b : CHQuotientStage (T := D) P R}

/-- Transport a transition along equality of its source stages. -/
def transportSource (e : CHStageExtension a b) (h : a = a') : CHStageExtension a' b :=
  h ▸ e

@[simp] theorem transportSource_bond (e : CHStageExtension a b) (h : a = a') :
    (e.transportSource h).bond = e.bond := by
  cases h
  rfl

end CHStageExtension

variable {ι G X Y T : Type*} [Countable ι] [Group G] [MulAction G Y]
  [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [SeparableSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [StandardBorelSpace X]
  [tY : TopologicalSpace Y] [PolishSpace Y] [ContinuousSMul G Y]
  [mY : MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
  [mT : MeasurableSpace T] [StandardBorelSpace T] [TopologicalSpace T] [SecondCountableTopology T]
  [T1Space T] [BorelSpace T]

/-- Extend the history on the right. The retained refinement captures the
locally closed orbit locus, makes the earlier cores clopen, and preserves
continuity of the earlier labels on the new right residual. -/
theorem exists_CHRightSuccessor_for_countable_history_with_closure_and_capture
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (old : CHQuotientStage (T := T) P R) (K : ClosedOrbitCover G Y)
    (hOrbit : ∀ x y : Y, R.relation.r x y ↔ y ∈ MulAction.orbit G x)
    {A : Set (Quotient R.relation)} (hA : MeasurableSet A)
    {S : ι → Type*} [∀ i, MeasurableSpace (S i)] [∀ i, StandardBorelSpace (S i)]
    [∀ i, TopologicalSpace (S i)] [∀ i, SecondCountableTopology (S i)] [∀ i, BorelSpace (S i)]
    (past : ∀ i, CHQuotientStage (T := S i) P R)
    (toOld : ∀ i, CHStageExtension (past i) old) :
    let hSmul : ∀ (g : G) y, R.relation.r y (g • y) :=
      fun g y => (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
    ∃ t' : TopologicalSpace Y,
      t' ≤ tY ∧ @PolishSpace Y t' ∧ @BorelSpace Y t' mY ∧
      @ContinuousSMul G Y (inferInstance : SMul G Y) tG t' ∧
      ∃ K' : @ClosedOrbitCover G Y _ _ t',
        @ClosedOrbitCover.piece G Y _ _ t' K' = @ClosedOrbitCover.piece G Y _ _ tY K ∧
        let U := activeResidualSubMulAction R old.right.core hSmul
        let D := GoodOrbitClosure G (TopologicalSpace.induced (Subtype.val : U → Y) t')
        ∃ hD : StandardBorelSpace D,
          letI := hD
          ∃ next : CHQuotientStage (T := D) P R,
            ∃ transition : CHStageExtension old next,
              (∃ s : T → D, Measurable s ∧ Function.RightInverse s transition.bond) ∧
              next.right.sectionEvent ((Subtype.val : next.right.core → _) ⁻¹' A) = A ∧
              (∀ (y : U) (hy : R.quotientMap y.val ∈ next.right.coreᶜ),
                (next.right.label ⟨R.quotientMap y.val, hy⟩).val =
                  @closure U (TopologicalSpace.induced (Subtype.val : U → Y) t')
                    (MulAction.orbit G y)) ∧
              (∀ y : Y, y ∈ @locallyClosedOrbitLocus G Y _ _ t' →
                R.quotientMap y ∈ next.right.core) ∧
              @IsClopen Y t' (R.quotientMap ⁻¹' old.right.core) ∧
              @Continuous (R.quotientMap ⁻¹' next.right.coreᶜ : Set Y) T
                (TopologicalSpace.induced
                  (Subtype.val : (R.quotientMap ⁻¹' next.right.coreᶜ : Set Y) → Y) t')
                inferInstance
                (fun y => old.right.label ⟨R.quotientMap y.val, fun h =>
                  y.property (transition.right_le h)⟩) ∧
              ∀ i,
                @IsClopen Y t' (R.quotientMap ⁻¹' (past i).right.core) ∧
                @Continuous (R.quotientMap ⁻¹' next.right.coreᶜ : Set Y) (S i)
                  (TopologicalSpace.induced
                    (Subtype.val : (R.quotientMap ⁻¹' next.right.coreᶜ : Set Y) → Y) t')
                  inferInstance
                  (fun y => (past i).right.label ⟨R.quotientMap y.val, fun h =>
                    y.property (transition.right_le ((toOld i).right_le h))⟩) ∧
                ∃ e : CHStageExtension (past i) next, e.bond = (toOld i).bond ∘ transition.bond := by
  obtain ⟨t', hLe, hPolish, hBorel, hAction, K', hPieces, hD, nextSwapped, step,
      hSection, hFixed, hClosure, hCapture, hOldCore, hOldLabel, hPast⟩ :=
    exists_CHSuccessor_for_countable_history_with_closure_and_capture old.swap K hOrbit hA
      (fun i => (past i).swap) (fun i => (toOld i).swap)
  letI := hD
  let next := nextSwapped.swap
  let transition : CHStageExtension old next := step.swap.transportSource old.swap_swap
  have hBond : transition.bond = step.bond :=
    (CHStageExtension.transportSource_bond step.swap old.swap_swap).trans rfl
  refine ⟨t', hLe, hPolish, hBorel, hAction, K', hPieces, hD, next, transition,
    ?_, hFixed, hClosure, hCapture, hOldCore, hOldLabel, ?_⟩
  · obtain ⟨s, hs, hsRight⟩ := hSection
    refine ⟨s, ?_, ?_⟩
    · let U := activeResidualSubMulAction R old.right.core
        (fun g y => (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
      let tU := TopologicalSpace.induced (Subtype.val : U → Y) t'
      change @Measurable T (GoodOrbitClosure G tU) mT
        (GoodOrbitClosure.instMeasurableSpace (G := G) tU) s
      exact hs
    · intro t
      exact (congrFun hBond (s t)).trans (hsRight t)
  · intro i
    obtain ⟨hCore, hLabel, move, hMove⟩ := hPast i
    let e : CHStageExtension (past i) next := move.swap.transportSource (past i).swap_swap
    have he : e.bond = move.bond :=
      (CHStageExtension.transportSource_bond move.swap (past i).swap_swap).trans rfl
    refine ⟨hCore, hLabel, e, ?_⟩
    calc
      e.bond = move.bond := he
      _ = (toOld i).bond ∘ step.bond := hMove
      _ = (toOld i).bond ∘ transition.bond :=
        congrArg (fun f => (toOld i).bond ∘ f) hBond.symm

end Papers.DixmierSpectra260926319v2.Certificate
