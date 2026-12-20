module

public import Papers.DixmierSpectra260926319v2.Certificate.CHSuccessorWithHistory
public import Papers.DixmierSpectra260926319v2.Certificate.CHStageExtensionComposition

/-!
# Propagating a countable history through a successor

Collect the earlier cores and the images of all earlier label-basis
preimages as invariant quotient tests. Their clopen pullbacks ensure
continuity of every earlier label on the new active residual.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

section HistoryTests

variable {ι X Y : Type*} [Countable ι] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {S : ι → Type*} [∀ i, MeasurableSpace (S i)] [∀ i, StandardBorelSpace (S i)]
  [∀ i, TopologicalSpace (S i)] [∀ i, SecondCountableTopology (S i)] [∀ i, BorelSpace (S i)]
  (past : ∀ i, CHQuotientStage (T := S i) P R)

/-- The ambient quotient event of an earlier label's basis element,
with its domain restricted to that earlier residual. -/
def earlierLeftLabelEvent (i : ι) (V : Set (S i)) : Set (Quotient P.relation) :=
  Subtype.val '' ((past i).left.label ⁻¹' V)

/-- The earlier cores and the basis tests of their labels. -/
def earlierLeftTests : Set (Set (Quotient P.relation)) :=
  range (fun i => (past i).left.core) ∪
    ⋃ i, earlierLeftLabelEvent past i '' countableBasis (S i)

theorem countable_earlierLeftTests : (earlierLeftTests past).Countable :=
  (countable_range _).union (countable_iUnion fun i =>
    (countable_countableBasis (S i)).image (earlierLeftLabelEvent past i))

theorem measurable_earlierLeftTests {B : Set (Quotient P.relation)}
    (hB : B ∈ earlierLeftTests past) : MeasurableSet B := by
  rcases mem_or_mem_of_mem_union hB with hCore | hTests
  · obtain ⟨i, rfl⟩ := hCore
    exact (past i).left.measurable_core
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hTests
    obtain ⟨V, hV, rfl⟩ := hi
    exact (MeasurableEmbedding.subtype_coe (past i).left.measurable_core.compl).measurableSet_image.mpr
      ((past i).left.measurable_label (isOpen_of_mem_countableBasis hV).measurableSet)

end HistoryTests

variable {ι G X Y T : Type*} [Countable ι] [Group G] [MulAction G X]
  [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [SeparableSpace G] [MeasurableSpace G] [BorelSpace G]
  [tX : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
  [mX : MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  [MeasurableSpace T] [StandardBorelSpace T] [TopologicalSpace T] [SecondCountableTopology T]
  [T1Space T] [BorelSpace T]

/-- Extend a countable family of compatible earlier stages on the first
side. The retained topology makes each earlier core clopen and each
earlier label continuous on the new active residual. -/
theorem exists_CHSuccessor_for_countable_history_with_closure_and_capture
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (old : CHQuotientStage (T := T) P R) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    {A : Set (Quotient P.relation)} (hA : MeasurableSet A)
    {S : ι → Type*} [∀ i, MeasurableSpace (S i)] [∀ i, StandardBorelSpace (S i)]
    [∀ i, TopologicalSpace (S i)] [∀ i, SecondCountableTopology (S i)] [∀ i, BorelSpace (S i)]
    (past : ∀ i, CHQuotientStage (T := S i) P R)
    (toOld : ∀ i, CHStageExtension (past i) old) :
    let hSmul : ∀ (g : G) x, P.relation.r x (g • x) :=
      fun g x => (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
    ∃ t' : TopologicalSpace X,
      t' ≤ tX ∧ @PolishSpace X t' ∧ @BorelSpace X t' mX ∧
      @ContinuousSMul G X (inferInstance : SMul G X) tG t' ∧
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
              (∀ x : X, x ∈ @locallyClosedOrbitLocus G X _ _ t' →
                P.quotientMap x ∈ next.left.core) ∧
              @IsClopen X t' (P.quotientMap ⁻¹' old.left.core) ∧
              @Continuous (P.quotientMap ⁻¹' next.left.coreᶜ : Set X) T
                (TopologicalSpace.induced
                  (Subtype.val : (P.quotientMap ⁻¹' next.left.coreᶜ : Set X) → X) t')
                inferInstance
                (fun x => old.left.label ⟨P.quotientMap x.val, fun h =>
                  x.property (transition.left_le h)⟩) ∧
              ∀ i,
                @IsClopen X t' (P.quotientMap ⁻¹' (past i).left.core) ∧
                @Continuous (P.quotientMap ⁻¹' next.left.coreᶜ : Set X) (S i)
                  (TopologicalSpace.induced
                    (Subtype.val : (P.quotientMap ⁻¹' next.left.coreᶜ : Set X) → X) t')
                  inferInstance
                  (fun x => (past i).left.label ⟨P.quotientMap x.val, fun h =>
                    x.property (transition.left_le ((toOld i).left_le h))⟩) ∧
                ∃ e : CHStageExtension (past i) next, e.bond = (toOld i).bond ∘ transition.bond := by
  let E (V : Set T) : Set (Quotient P.relation) :=
    Subtype.val '' (old.left.label ⁻¹' V)
  let current := insert old.left.core (E '' countableBasis T)
  let tests := earlierLeftTests past ∪ current
  have hCount : tests.Countable :=
    (countable_earlierLeftTests past).union (((countable_countableBasis T).image E).insert _)
  have hMeas : ∀ B ∈ tests, MeasurableSet B := by
    intro B hB
    rcases mem_or_mem_of_mem_union hB with hB | hB
    · exact measurable_earlierLeftTests past hB
    · rcases mem_insert_iff.mp hB with rfl | hB
      · exact old.left.measurable_core
      · obtain ⟨V, hV, rfl⟩ := hB
        exact (MeasurableEmbedding.subtype_coe old.left.measurable_core.compl).measurableSet_image.mpr
          (old.left.measurable_label (isOpen_of_mem_countableBasis hV).measurableSet)
  obtain ⟨t', hLe, hPolish, hBorel, hAction, hTests, K', hPieces, hD, next, transition,
      hSection, hFixed, hClosure, hCapture⟩ :=
    exists_CHSuccessor_with_history_tests_and_closure_and_capture old K hOrbit hA tests hCount hMeas
  refine ⟨t', hLe, hPolish, hBorel, hAction, K', hPieces, hD, next, transition, hSection, hFixed, hClosure,
    hCapture, hTests _ (mem_union_right _ (mem_insert _ _)), ?_⟩
  letI : TopologicalSpace X := t'
  letI : PolishSpace X := hPolish
  letI : BorelSpace X := hBorel
  letI := hD
  constructor
  · apply continuous_quotientLabel_on_subtype_of_clopen_image_tests P old.left.label
      (P.quotientMap ⁻¹' next.left.coreᶜ) (fun _ hx h => hx (transition.left_le h))
    intro V hV
    exact hTests _ (mem_union_right _ (mem_insert_of_mem _ ⟨V, hV, rfl⟩))
  · intro i
    have hCoreTest : (past i).left.core ∈ earlierLeftTests past :=
      mem_union_left _ (mem_range_self i)
    refine ⟨hTests _ (mem_union_left _ hCoreTest), ?_, (toOld i).trans transition, rfl⟩
    apply continuous_quotientLabel_on_subtype_of_clopen_image_tests P (past i).left.label
      (P.quotientMap ⁻¹' next.left.coreᶜ)
      (fun _ hx h => hx (transition.left_le ((toOld i).left_le h)))
    intro V hV
    exact hTests _ (mem_union_left _ (mem_union_right _ (mem_iUnion_of_mem i ⟨V, hV, rfl⟩)))

/-- The countable-history construction with its original closure identity interface. -/
theorem exists_CHSuccessor_for_countable_history_with_closure
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (old : CHQuotientStage (T := T) P R) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    {A : Set (Quotient P.relation)} (hA : MeasurableSet A)
    {S : ι → Type*} [∀ i, MeasurableSpace (S i)] [∀ i, StandardBorelSpace (S i)]
    [∀ i, TopologicalSpace (S i)] [∀ i, SecondCountableTopology (S i)] [∀ i, BorelSpace (S i)]
    (past : ∀ i, CHQuotientStage (T := S i) P R)
    (toOld : ∀ i, CHStageExtension (past i) old) :
    let hSmul : ∀ (g : G) x, P.relation.r x (g • x) :=
      fun g x => (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
    ∃ t' : TopologicalSpace X,
      t' ≤ tX ∧ @PolishSpace X t' ∧ @BorelSpace X t' mX ∧
      @ContinuousSMul G X (inferInstance : SMul G X) tG t' ∧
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
              @IsClopen X t' (P.quotientMap ⁻¹' old.left.core) ∧
              @Continuous (P.quotientMap ⁻¹' next.left.coreᶜ : Set X) T
                (TopologicalSpace.induced
                  (Subtype.val : (P.quotientMap ⁻¹' next.left.coreᶜ : Set X) → X) t')
                inferInstance
                (fun x => old.left.label ⟨P.quotientMap x.val, fun h =>
                  x.property (transition.left_le h)⟩) ∧
              ∀ i,
                @IsClopen X t' (P.quotientMap ⁻¹' (past i).left.core) ∧
                @Continuous (P.quotientMap ⁻¹' next.left.coreᶜ : Set X) (S i)
                  (TopologicalSpace.induced
                    (Subtype.val : (P.quotientMap ⁻¹' next.left.coreᶜ : Set X) → X) t')
                  inferInstance
                  (fun x => (past i).left.label ⟨P.quotientMap x.val, fun h =>
                    x.property (transition.left_le ((toOld i).left_le h))⟩) ∧
                ∃ e : CHStageExtension (past i) next, e.bond = (toOld i).bond ∘ transition.bond := by
  obtain ⟨t', hLe, hPolish, hBorel, hAction, K', hPieces, hD, next, transition,
      hSection, hFixed, hClosure, _, hOldCore, hOldLabel, hPast⟩ :=
    exists_CHSuccessor_for_countable_history_with_closure_and_capture old K hOrbit hA past toOld
  exact ⟨t', hLe, hPolish, hBorel, hAction, K', hPieces, hD, next, transition,
    hSection, hFixed, hClosure, hOldCore, hOldLabel, hPast⟩

/-- The countable-history construction with the original interface. -/
theorem exists_CHSuccessor_for_countable_history
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (old : CHQuotientStage (T := T) P R) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    {A : Set (Quotient P.relation)} (hA : MeasurableSet A)
    {S : ι → Type*} [∀ i, MeasurableSpace (S i)] [∀ i, StandardBorelSpace (S i)]
    [∀ i, TopologicalSpace (S i)] [∀ i, SecondCountableTopology (S i)] [∀ i, BorelSpace (S i)]
    (past : ∀ i, CHQuotientStage (T := S i) P R)
    (toOld : ∀ i, CHStageExtension (past i) old) :
    let hSmul : ∀ (g : G) x, P.relation.r x (g • x) :=
      fun g x => (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
    ∃ t' : TopologicalSpace X,
      t' ≤ tX ∧ @PolishSpace X t' ∧ @BorelSpace X t' mX ∧
      @ContinuousSMul G X (inferInstance : SMul G X) tG t' ∧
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
              @IsClopen X t' (P.quotientMap ⁻¹' old.left.core) ∧
              @Continuous (P.quotientMap ⁻¹' next.left.coreᶜ : Set X) T
                (TopologicalSpace.induced
                  (Subtype.val : (P.quotientMap ⁻¹' next.left.coreᶜ : Set X) → X) t')
                inferInstance
                (fun x => old.left.label ⟨P.quotientMap x.val, fun h =>
                  x.property (transition.left_le h)⟩) ∧
              ∀ i,
                @IsClopen X t' (P.quotientMap ⁻¹' (past i).left.core) ∧
                @Continuous (P.quotientMap ⁻¹' next.left.coreᶜ : Set X) (S i)
                  (TopologicalSpace.induced
                    (Subtype.val : (P.quotientMap ⁻¹' next.left.coreᶜ : Set X) → X) t')
                  inferInstance
                  (fun x => (past i).left.label ⟨P.quotientMap x.val, fun h =>
                    x.property (transition.left_le ((toOld i).left_le h))⟩) ∧
                ∃ e : CHStageExtension (past i) next, e.bond = (toOld i).bond ∘ transition.bond := by
  obtain ⟨t', hLe, hPolish, hBorel, hAction, K', hPieces, hD, next, transition,
      hSection, hFixed, _, hOldCore, hOldLabel, hPast⟩ :=
    exists_CHSuccessor_for_countable_history_with_closure old K hOrbit hA past toOld
  exact ⟨t', hLe, hPolish, hBorel, hAction, K', hPieces, hD, next, transition,
    hSection, hFixed, hOldCore, hOldLabel, hPast⟩

end Papers.DixmierSpectra260926319v2.Certificate
