module

public import Papers.DixmierSpectra260926319v2.Certificate.CHQuotientStage
public import Papers.DixmierSpectra260926319v2.Certificate.GoodClosureAmbientInclusion
public import Papers.DixmierSpectra260926319v2.Certificate.CHCountableLabelPaths
public import Papers.DixmierSpectra260926319v2.Certificate.CHLimitSubpathRealization

/-!
# Cofinal paths through actual active closures

A cofinal sequence of active stages on one side supplies residual good
closures. Their ambient images form a measurable path of compatible
closures. A common representative chosen at the later label identifies
the two closures needed to verify an adjacent bonding equation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

variable {G X : Type*} [Group G] [MulAction G X]
  [mX : MeasurableSpace X] [StandardBorelSpace X]

/-- The actual closure label of an active stage, computed on the old residual. -/
abbrev CHActiveClosureLabel (P : BorelQuotientPresentation X)
    (hOrbit : ∀ (g : G) (x : X), P.relation.r x (g • x))
    (s : TopologicalSpace X) (H : Set (Quotient P.relation)) :=
  let U := activeResidualSubMulAction P H hOrbit
  GoodOrbitClosure G (TopologicalSpace.induced (Subtype.val : U → X) s)

/-- The cofinal active stages on one side, with the actual closure identity
from the countable-history successor. The old core at each stage contains
the new core of the previous selected active stage. -/
structure CHActiveClosureHistory (P : BorelQuotientPresentation X)
    (hOrbit : ∀ (g : G) (x : X), P.relation.r x (g • x))
    (t : ℕ → TopologicalSpace X) (H : ℕ → Set (Quotient P.relation))
    [∀ n, StandardBorelSpace (CHActiveClosureLabel P hOrbit (t n) (H n))] where
  side : ∀ n, CHQuotientSide (T := CHActiveClosureLabel P hOrbit (t n) (H n)) P
  closed_oldResidual : ∀ n, @IsClosed X (t n) (P.quotientMap ⁻¹' (H n)ᶜ)
  old_le : ∀ n, H n ⊆ (side n).core
  core_into_next_old : ∀ n, (side n).core ⊆ H (n + 1)
  label_orbit : ∀ n (x : activeResidualSubMulAction P (H n) hOrbit)
    (hx : P.quotientMap x.val ∈ (side n).coreᶜ),
    ((side n).label ⟨P.quotientMap x.val, hx⟩).val =
      @closure (activeResidualSubMulAction P (H n) hOrbit)
        (TopologicalSpace.induced Subtype.val (t n)) (MulAction.orbit G x)

namespace CHActiveClosureHistory

variable {P : BorelQuotientPresentation X}
  {hOrbit : ∀ (g : G) (x : X), P.relation.r x (g • x)}
  {t : ℕ → TopologicalSpace X} {H : ℕ → Set (Quotient P.relation)}
  [∀ n, StandardBorelSpace (CHActiveClosureLabel P hOrbit (t n) (H n))]
  (d : CHActiveClosureHistory P hOrbit t H)

/-- Include a selected stage's residual closure into its ambient presentation. -/
def ambient (n : ℕ) (C : CHActiveClosureLabel P hOrbit (t n) (H n)) :
    GoodOrbitClosure G (t n) :=
  GoodOrbitClosure.toAmbient (tX := t n) (activeResidualSubMulAction P (H n) hOrbit)
    (d.closed_oldResidual n) C

theorem measurable_ambient (n : ℕ) : Measurable (d.ambient n) :=
  GoodOrbitClosure.measurable_toAmbient (tX := t n)
    (activeResidualSubMulAction P (H n) hOrbit) (d.closed_oldResidual n)

theorem injective_ambient (n : ℕ) : Function.Injective (d.ambient n) :=
  GoodOrbitClosure.injective_toAmbient (tX := t n)
    (activeResidualSubMulAction P (H n) hOrbit) (d.closed_oldResidual n)

theorem ambient_subset_oldResidual (n : ℕ)
    (C : CHActiveClosureLabel P hOrbit (t n) (H n)) :
    (d.ambient n C).val ⊆ P.quotientMap ⁻¹' (H n)ᶜ := by
  rintro _ ⟨y, _, rfl⟩
  exact y.property

/-- The image of a label is the actual ambient closure of any representative
whose quotient lies outside the enlarged core. -/
theorem ambient_label_eq (n : ℕ) (x : X) (hx : P.quotientMap x ∈ (d.side n).coreᶜ) :
    (d.ambient n ((d.side n).label ⟨P.quotientMap x, hx⟩)).val =
      @closure X (t n) (MulAction.orbit G x) := by
  let U := activeResidualSubMulAction P (H n) hOrbit
  let tU := TopologicalSpace.induced (Subtype.val : U → X) (t n)
  letI : TopologicalSpace X := t n
  letI : TopologicalSpace U := tU
  let u : U := ⟨x, fun hxH => hx (d.old_le n hxH)⟩
  have hClosed : @IsClosed X (t n) (U : Set X) := d.closed_oldResidual n
  have hEmbedding : @Topology.IsClosedEmbedding U X tU (t n) (Subtype.val : U → X) :=
    @IsClosed.isClosedEmbedding_subtypeVal X (t n) (U : Set X) hClosed
  have hEq : ((d.side n).label ⟨P.quotientMap x, hx⟩).val =
      @closure U tU (MulAction.orbit G u) := d.label_orbit n u hx
  change (Subtype.val : U → X) '' ((d.side n).label ⟨P.quotientMap x, hx⟩).val =
    @closure X (t n) (MulAction.orbit G x)
  calc
    _ = (Subtype.val : U → X) '' (@closure U tU (MulAction.orbit G u)) :=
      congrArg (fun s : Set U => (Subtype.val : U → X) '' s) hEq
    _ = @closure X (t n) ((Subtype.val : U → X) '' MulAction.orbit G u) :=
      (hEmbedding.closure_image_eq (MulAction.orbit G u)).symm
    _ = _ := congrArg (@closure X (t n)) (GoodOrbitClosure.subtype_image_orbit (tX := t n) U u)

/-- Adjacent bonds between the selected active stages factor the actual
residual labels. In a full history these are the compositional bonds. -/
def FactorsThroughNext
    (bond : ∀ n, CHActiveClosureLabel P hOrbit (t (n + 1)) (H (n + 1)) →
      CHActiveClosureLabel P hOrbit (t n) (H n)) : Prop :=
  ∀ n (q : ((d.side (n + 1)).coreᶜ : Set (Quotient P.relation))),
    bond n ((d.side (n + 1)).label q) =
      (d.side n).label ⟨q.val, fun h => q.property
        (d.old_le (n + 1) (d.core_into_next_old n h))⟩

section Path

variable (hIncreasing : Antitone t)
  (bond : ∀ n, CHActiveClosureLabel P hOrbit (t (n + 1)) (H (n + 1)) →
    CHActiveClosureLabel P hOrbit (t n) (H n))
  (hFactor : d.FactorsThroughNext bond)

local notation "SelectedLabels" =>
  (fun n : ℕ => CHActiveClosureLabel P hOrbit (t n) (H n))

include hIncreasing hFactor in
theorem coarsen_ambient_coordinate
    (path : CompatibleLabelPath (T := SelectedLabels) bond) (n : ℕ) :
    @closure X (t n) (d.ambient (n + 1) (path.val (n + 1))).val =
      (d.ambient n (path.val n)).val := by
  obtain ⟨q, hq⟩ := (d.side (n + 1)).surjective_label (path.val (n + 1))
  obtain ⟨x, hx⟩ := P.quotientMap_surjective q.val
  have hxLater : P.quotientMap x ∈ (d.side (n + 1)).coreᶜ := hx.symm ▸ q.property
  have hxEarlier : P.quotientMap x ∈ (d.side n).coreᶜ :=
    fun h => hxLater (d.old_le (n + 1) (d.core_into_next_old n h))
  let qx : ((d.side (n + 1)).coreᶜ : Set (Quotient P.relation)) :=
    ⟨P.quotientMap x, hxLater⟩
  have hLater : (d.side (n + 1)).label qx = path.val (n + 1) :=
    (congrArg (d.side (n + 1)).label (Subtype.ext hx)).trans hq
  have hEarlier : (d.side n).label ⟨P.quotientMap x, hxEarlier⟩ = path.val n := by
    calc
      _ = bond n ((d.side (n + 1)).label qx) := (hFactor n qx).symm
      _ = bond n (path.val (n + 1)) := congrArg (bond n) hLater
      _ = _ := path.property n
  calc
    _ = @closure X (t n) (@closure X (t (n + 1)) (MulAction.orbit G x)) := by
      rw [← hLater, d.ambient_label_eq (n + 1) x hxLater]
    _ = @closure X (t n) (MulAction.orbit G x) :=
      coarsen_closure_eq (hIncreasing (Nat.le_succ n)) _
    _ = _ := by rw [← hEarlier, d.ambient_label_eq n x hxEarlier]

/-- The actual cofinal label path as a path of ambient good closures. -/
def compatibleAmbientPath (hIncreasing : Antitone t)
    (bond : ∀ n, SelectedLabels (n + 1) → SelectedLabels n)
    (hFactor : d.FactorsThroughNext bond)
    (path : CompatibleLabelPath (T := SelectedLabels) bond) :
    CompatibleOrbitClosures G t :=
  ⟨fun n => d.ambient n (path.val n), d.coarsen_ambient_coordinate hIncreasing bond hFactor path⟩

theorem measurable_compatibleAmbientPath :
    Measurable (d.compatibleAmbientPath hIncreasing bond hFactor) := by
  letI : ∀ n, MeasurableSpace (SelectedLabels n) := fun n =>
    GoodOrbitClosure.instMeasurableSpace (G := G) (TopologicalSpace.induced
      (Subtype.val : activeResidualSubMulAction P (H n) hOrbit → X) (t n))
  have hVal : Measurable
      (Subtype.val : CompatibleLabelPath (T := SelectedLabels) bond → ∀ n, SelectedLabels n) :=
    measurable_subtype_coe
  have hCoordinates : Measurable (fun path : CompatibleLabelPath (T := SelectedLabels) bond =>
      fun n => d.ambient n (path.val n)) := by
    refine measurable_pi_lambda _ fun n => ?_
    have hEval : Measurable (fun labels : ∀ k, SelectedLabels k => labels n) := measurable_pi_apply n
    exact (d.measurable_ambient n).comp (hEval.comp hVal)
  exact hCoordinates.subtype_mk

theorem injective_compatibleAmbientPath :
    Function.Injective (d.compatibleAmbientPath hIncreasing bond hFactor) := by
  intro path path' hEq
  apply Subtype.ext
  funext n
  exact d.injective_ambient n (congrArg (fun C : CompatibleOrbitClosures G t => C.val n) hEq)

/-- The actual selected history labels of a representative in the joined
residual. The point remains outside each selected enlarged core. -/
def labelPathOfResidual
    (x : activeResidualSubMulAction P (⋃ n, (d.side n).core) hOrbit) :
    CompatibleLabelPath (T := SelectedLabels) bond :=
  ⟨fun n => (d.side n).label ⟨P.quotientMap x.val, fun h => x.property (mem_iUnion_of_mem n h)⟩,
    fun n => hFactor n ⟨P.quotientMap x.val, fun h => x.property (mem_iUnion_of_mem (n + 1) h)⟩⟩

theorem measurable_labelPathOfResidual :
    Measurable (d.labelPathOfResidual bond hFactor) := by
  have hQuot : Measurable
      (fun x : activeResidualSubMulAction P (⋃ n, (d.side n).core) hOrbit => P.quotientMap x.val) :=
    P.measurable_quotientMap.comp measurable_subtype_coe
  have hCoordinates : Measurable (fun x => (d.labelPathOfResidual bond hFactor x).val) :=
    measurable_pi_lambda _ fun n => (d.side n).measurable_label.comp hQuot.subtype_mk
  exact hCoordinates.subtype_mk

include hIncreasing in
/-- The residual point's join closure determines its selected labels. -/
theorem joinClosure_labelPathOfResidual
    (x : activeResidualSubMulAction P (⋃ n, (d.side n).core) hOrbit) :
    @closure X (iInf t) (MulAction.orbit G x.val) =
      ⋂ n, (d.ambient n ((d.labelPathOfResidual bond hFactor x).val n)).val := by
  rw [closure_join_eq_iInter t hIncreasing]
  refine iInter_congr fun n => ?_
  have hx : P.quotientMap x.val ∈ (d.side n).coreᶜ :=
    fun h => x.property (mem_iUnion_of_mem n h)
  exact (d.ambient_label_eq n x.val hx).symm

include hIncreasing hFactor in
/-- A representative selected by fusion realizes every selected active label.
Its joined orbit closure is the intersection of the ambient coordinates. -/
theorem exists_cofinalRepresentative [tG : TopologicalSpace G] [SeparableSpace G]
    (hPolish : ∀ n, @PolishSpace X (t n))
    (hAction : ∀ n, @ContinuousSMul G X _ tG (t n))
    (K : @ClosedOrbitCover G X _ _ (t 0))
    (hBorel : mX = @borel X (iInf t)) :
    let U := activeResidualSubMulAction P (⋃ n, (d.side n).core) hOrbit
    ∃ r : CompatibleLabelPath (T := SelectedLabels) bond → U, Measurable r ∧ ∀ path,
      (∀ n, (d.side n).label ⟨P.quotientMap (r path).val, fun h =>
        (r path).property (mem_iUnion_of_mem n h)⟩ = path.val n) ∧
      @closure X (iInf t) (MulAction.orbit G (r path).val) =
        ⋂ n, (d.ambient n (path.val n)).val := by
  let F := d.compatibleAmbientPath hIncreasing bond hFactor
  have hAvoid (path : CompatibleLabelPath (T := SelectedLabels) bond) (k : ℕ) :
      ∃ n, ((F path).val n).val ⊆ P.quotientMap ⁻¹' ((d.side k).core)ᶜ := by
    refine ⟨k + 1, ?_⟩
    intro x hx hxCore
    exact d.ambient_subset_oldResidual (k + 1) (path.val (k + 1)) hx
      (d.core_into_next_old k hxCore)
  obtain ⟨r, hr, hCoordinates⟩ := exists_measurable_CHLimitResidualRepresentative P hOrbit
    t hIncreasing hPolish hAction K hBorel (fun n => (d.side n).core) F
    (d.measurable_compatibleAmbientPath hIncreasing bond hFactor) hAvoid
  refine ⟨r, hr, fun path => ⟨?_, (hCoordinates path).2⟩⟩
  intro n
  have hx : P.quotientMap (r path).val ∈ (d.side n).coreᶜ :=
    fun h => (r path).property (mem_iUnion_of_mem n h)
  apply d.injective_ambient n
  apply Subtype.ext
  exact (d.ambient_label_eq n (r path).val hx).trans ((hCoordinates path).1 n)

end Path

end CHActiveClosureHistory

end Papers.DixmierSpectra260926319v2.Certificate
