module

public import Papers.DixmierSpectra260926319v2.Certificate.ActiveHistoryRefinement
public import Papers.DixmierSpectra260926319v2.Certificate.CHSuccessorStage

/-!
# A CH successor with the earlier topology tests retained

Refine the entire active presentation for the old core, prescribed
test and earlier quotient tests. Construct the next measurable stage
on the actual good-closure parameter space of the induced residual.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

variable {G X Y T : Type*} [Group G] [MulAction G X]
  [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [SeparableSpace G] [MeasurableSpace G] [BorelSpace G]
  [tX : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
  [mX : MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  [MeasurableSpace T] [StandardBorelSpace T] [TopologicalSpace T] [SecondCountableTopology T]
  [T1Space T] [BorelSpace T]

/-- The first side is active. The supplied history tests are made
clopen in the same retained refinement as the prescribed test. -/
theorem exists_CHSuccessor_with_history_tests_and_closure_and_capture
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (old : CHQuotientStage (T := T) P R) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    {A : Set (Quotient P.relation)} (hA : MeasurableSet A)
    (earlierTests : Set (Set (Quotient P.relation))) (hEarlierCount : earlierTests.Countable)
    (hEarlierMeas : ∀ B ∈ earlierTests, MeasurableSet B) :
    let hSmul : ∀ (g : G) x, P.relation.r x (g • x) :=
      fun g x => (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
    ∃ t' : TopologicalSpace X,
      t' ≤ tX ∧ @PolishSpace X t' ∧ @BorelSpace X t' mX ∧
      @ContinuousSMul G X (inferInstance : SMul G X) tG t' ∧
      (∀ B ∈ earlierTests, @IsClopen X t' (P.quotientMap ⁻¹' B)) ∧
      ∃ K' : @ClosedOrbitCover G X _ _ t',
        @ClosedOrbitCover.piece G X _ _ t' K' = @ClosedOrbitCover.piece G X _ _ tX K ∧
        let U := activeResidualSubMulAction P old.left.core hSmul
        let D := GoodOrbitClosure G (TopologicalSpace.induced (Subtype.val : U → X) t')
        ∃ hD : StandardBorelSpace D,
          letI := hD
          ∃ next : CHQuotientStage (T := D) P R,
            ∃ transition : CHStageExtension old next,
              (∃ s : T → D, Measurable s ∧ Function.RightInverse s transition.bond) ∧
              next.left.sectionEvent ((Subtype.val : next.left.core → _) ⁻¹' A) = A ∧
              (∀ (x : U) (hx : P.quotientMap x.val ∈ next.left.coreᶜ),
                (next.left.label ⟨P.quotientMap x.val, hx⟩).val =
                  @closure U (TopologicalSpace.induced (Subtype.val : U → X) t')
                    (MulAction.orbit G x)) ∧
              ∀ x : X, x ∈ @locallyClosedOrbitLocus G X _ _ t' →
                P.quotientMap x ∈ next.left.core := by
  have hSmul (g : G) (x : X) : P.relation.r x (g • x) :=
    (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
  obtain ⟨t', hLe, hPolish, hBorel, hAction, hResidual, hTest, hHistory, hContinuous, K', hPieces⟩ :=
    exists_activeSuccessorTopology_with_history P K hSmul old.left.measurable_core hA
      old.left.label old.left.measurable_label earlierTests hEarlierCount hEarlierMeas
  refine ⟨t', hLe, hPolish, hBorel, hAction, hHistory, K', hPieces, ?_⟩
  letI : TopologicalSpace X := t'
  letI : PolishSpace X := hPolish
  letI : BorelSpace X := hBorel
  letI : ContinuousSMul G X := hAction
  let U := activeResidualSubMulAction P old.left.core hSmul
  letI : PolishSpace U := activeResidual_polish P old.left.core hSmul hResidual
  letI : ContinuousSMul G U := continuousSMul_subMulAction U
  obtain ⟨active, hActiveClosure, hActiveCapture⟩ :=
    activeAmbientSuccessor_of_clopenResidual_with_closure_and_capture P K' hOrbit hSmul
      old.left.measurable_core hA hResidual hTest old.left.label old.left.measurable_label
      hContinuous old.left.reservoir old.left.reservoir_outside old.left.reservoir_label
  let D := GoodOrbitClosure G (inferInstance : TopologicalSpace U)
  let hD : StandardBorelSpace D := standardBorelSpace_goodOrbitClosure (K'.restrictToSubMulAction U)
  letI : StandardBorelSpace D := hD
  obtain ⟨next, transition, hSection, hFixed, hCore, hLabel⟩ :=
    exists_CHStageSuccessor_of_active_with_label old A active
  refine ⟨hD, next, transition, hSection, hFixed, ?_, ?_⟩
  · intro x hx
    have he := hLabel ⟨P.quotientMap x.val, hx⟩
    exact (congrArg (fun C : D => C.val) he).trans (hActiveClosure x (hCore ▸ hx))
  · intro x hx
    rw [hCore]
    exact hActiveCapture x hx

/-- The refined successor with its original history tests and closure identity. -/
theorem exists_CHSuccessor_with_history_tests_and_closure
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (old : CHQuotientStage (T := T) P R) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    {A : Set (Quotient P.relation)} (hA : MeasurableSet A)
    (earlierTests : Set (Set (Quotient P.relation))) (hEarlierCount : earlierTests.Countable)
    (hEarlierMeas : ∀ B ∈ earlierTests, MeasurableSet B) :
    let hSmul : ∀ (g : G) x, P.relation.r x (g • x) :=
      fun g x => (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
    ∃ t' : TopologicalSpace X,
      t' ≤ tX ∧ @PolishSpace X t' ∧ @BorelSpace X t' mX ∧
      @ContinuousSMul G X (inferInstance : SMul G X) tG t' ∧
      (∀ B ∈ earlierTests, @IsClopen X t' (P.quotientMap ⁻¹' B)) ∧
      ∃ K' : @ClosedOrbitCover G X _ _ t',
        @ClosedOrbitCover.piece G X _ _ t' K' = @ClosedOrbitCover.piece G X _ _ tX K ∧
        let U := activeResidualSubMulAction P old.left.core hSmul
        let D := GoodOrbitClosure G (TopologicalSpace.induced (Subtype.val : U → X) t')
        ∃ hD : StandardBorelSpace D,
          letI := hD
          ∃ next : CHQuotientStage (T := D) P R,
            ∃ transition : CHStageExtension old next,
              (∃ s : T → D, Measurable s ∧ Function.RightInverse s transition.bond) ∧
              next.left.sectionEvent ((Subtype.val : next.left.core → _) ⁻¹' A) = A ∧
              ∀ (x : U) (hx : P.quotientMap x.val ∈ next.left.coreᶜ),
                (next.left.label ⟨P.quotientMap x.val, hx⟩).val =
                  @closure U (TopologicalSpace.induced (Subtype.val : U → X) t')
                    (MulAction.orbit G x) := by
  obtain ⟨t', hLe, hPolish, hBorel, hAction, hHistory, K', hPieces, hD, next, transition,
      hSection, hFixed, hClosure, _⟩ :=
    exists_CHSuccessor_with_history_tests_and_closure_and_capture old K hOrbit hA
      earlierTests hEarlierCount hEarlierMeas
  exact ⟨t', hLe, hPolish, hBorel, hAction, hHistory, K', hPieces, hD, next, transition,
    hSection, hFixed, hClosure⟩

/-- The refined successor with the original history-test interface. -/
theorem exists_CHSuccessor_with_history_tests
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (old : CHQuotientStage (T := T) P R) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    {A : Set (Quotient P.relation)} (hA : MeasurableSet A)
    (earlierTests : Set (Set (Quotient P.relation))) (hEarlierCount : earlierTests.Countable)
    (hEarlierMeas : ∀ B ∈ earlierTests, MeasurableSet B) :
    let hSmul : ∀ (g : G) x, P.relation.r x (g • x) :=
      fun g x => (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
    ∃ t' : TopologicalSpace X,
      t' ≤ tX ∧ @PolishSpace X t' ∧ @BorelSpace X t' mX ∧
      @ContinuousSMul G X (inferInstance : SMul G X) tG t' ∧
      (∀ B ∈ earlierTests, @IsClopen X t' (P.quotientMap ⁻¹' B)) ∧
      ∃ K' : @ClosedOrbitCover G X _ _ t',
        @ClosedOrbitCover.piece G X _ _ t' K' = @ClosedOrbitCover.piece G X _ _ tX K ∧
        let U := activeResidualSubMulAction P old.left.core hSmul
        let D := GoodOrbitClosure G (TopologicalSpace.induced (Subtype.val : U → X) t')
        ∃ hD : StandardBorelSpace D,
          letI := hD
          ∃ next : CHQuotientStage (T := D) P R,
            ∃ transition : CHStageExtension old next,
              (∃ s : T → D, Measurable s ∧ Function.RightInverse s transition.bond) ∧
              next.left.sectionEvent ((Subtype.val : next.left.core → _) ⁻¹' A) = A := by
  obtain ⟨t', hLe, hPolish, hBorel, hAction, hHistory, K', hPieces, hD, next, transition,
      hSection, hFixed, _⟩ :=
    exists_CHSuccessor_with_history_tests_and_closure old K hOrbit hA
      earlierTests hEarlierCount hEarlierMeas
  exact ⟨t', hLe, hPolish, hBorel, hAction, hHistory, K', hPieces, hD, next, transition,
    hSection, hFixed⟩

end Papers.DixmierSpectra260926319v2.Certificate
