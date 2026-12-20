module

public import Papers.DixmierSpectra260926319v2.Certificate.CHActiveClosureHistoryPath
public import Papers.DixmierSpectra260926319v2.Certificate.CHLimitClosureIdentification

/-!
# The joined residual and its full label paths

A measurable bijection onto the selected cofinal label paths lets us
apply the orbit-closure identification to the entire history. The inverse
is tied to the actual labels of every representative of a joined closure.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.CHActiveClosureHistory

open Set TopologicalSpace

variable {G X D : Type*} [Group G] [MulAction G X]
  [tG : TopologicalSpace G] [SeparableSpace G]
  [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace D] [StandardBorelSpace D]
  {P : BorelQuotientPresentation X}
  {hOrbit : ∀ (g : G) (x : X), P.relation.r x (g • x)}
  {t : ℕ → TopologicalSpace X} {H : ℕ → Set (Quotient P.relation)}
  [∀ n, StandardBorelSpace (CHActiveClosureLabel P hOrbit (t n) (H n))]
  (d : CHActiveClosureHistory P hOrbit t H)

local notation "U" =>
  activeResidualSubMulAction P (⋃ n, CHQuotientSide.core (CHActiveClosureHistory.side d n)) hOrbit
local notation "tU" => TopologicalSpace.induced (Subtype.val : U → X) (iInf t)

private theorem image_residualClosure
    (hClosed : @IsClosed X (iInf t) (U : Set X)) (x : U) :
    (Subtype.val : U → X) '' @closure U tU (MulAction.orbit G x) =
      @closure X (iInf t) (MulAction.orbit G x.val) := by
  letI : TopologicalSpace X := iInf t
  letI : TopologicalSpace U := tU
  have hEmbedding : @Topology.IsClosedEmbedding U X tU (iInf t) (Subtype.val : U → X) :=
    @IsClosed.isClosedEmbedding_subtypeVal X (iInf t) (U : Set X) hClosed
  calc
    _ = @closure X (iInf t) ((Subtype.val : U → X) '' MulAction.orbit G x) :=
      (hEmbedding.closure_image_eq (MulAction.orbit G x)).symm
    _ = _ := congrArg (@closure X (iInf t))
      (GoodOrbitClosure.subtype_image_orbit (tX := iInf t) U x)

variable
  (bond : ∀ n, CHActiveClosureLabel P hOrbit (t (n + 1)) (H (n + 1)) →
    CHActiveClosureLabel P hOrbit (t n) (H n))
  (hFactor : d.FactorsThroughNext bond)

private theorem selectedPath_eq_of_ambientClosure_eq
    (x y : U) (hEq : @closure X (iInf t) (MulAction.orbit G x.val) =
      @closure X (iInf t) (MulAction.orbit G y.val)) :
    d.labelPathOfResidual bond hFactor x = d.labelPathOfResidual bond hFactor y := by
  apply Subtype.ext
  funext n
  apply d.injective_ambient n
  apply Subtype.ext
  have hx : P.quotientMap x.val ∈ (d.side n).coreᶜ :=
    fun h => x.property (mem_iUnion_of_mem n h)
  have hy : P.quotientMap y.val ∈ (d.side n).coreᶜ :=
    fun h => y.property (mem_iUnion_of_mem n h)
  calc
    _ = @closure X (t n) (MulAction.orbit G x.val) := d.ambient_label_eq n x.val hx
    _ = @closure X (t n) (@closure X (iInf t) (MulAction.orbit G x.val)) :=
      (coarsen_closure_eq (iInf_le t n) _).symm
    _ = @closure X (t n) (@closure X (iInf t) (MulAction.orbit G y.val)) :=
      congrArg (@closure X (t n)) hEq
    _ = @closure X (t n) (MulAction.orbit G y.val) := coarsen_closure_eq (iInf_le t n) _
    _ = _ := (d.ambient_label_eq n y.val hy).symm

/-- The full path is Borel equivalent to the joined-residual good closure
space. The selected coordinates of the inverse are the actual labels of
any point with that orbit closure. -/
theorem exists_fullPathClosureIdentification
    (hIncreasing : Antitone t) (hPolish : ∀ n, @PolishSpace X (t n))
    (hAction : ∀ n, @ContinuousSMul G X _ tG (t n))
    (K : @ClosedOrbitCover G X _ _ (t 0))
    (hBorel : mX = @borel X (iInf t))
    (hClosed : @IsClosed X (iInf t) (U : Set X))
    (hNoLocal : @locallyClosedOrbitLocus G U _ _ tU = ∅)
    (select : D → CompatibleLabelPath
      (T := fun n : ℕ => CHActiveClosureLabel P hOrbit (t n) (H n)) bond)
    (hSelect : Measurable select)
    (hSelectBij : Function.Bijective select) :
    ∃ e : D ≃ᵐ GoodOrbitClosure G tU, ∃ r : D → U, Measurable r ∧
      (∀ p, d.labelPathOfResidual bond hFactor (r p) = select p) ∧
      (∀ p, (e p).val = @closure U tU (MulAction.orbit G (r p))) ∧
      ∀ (C : GoodOrbitClosure G tU) (x : U),
        C.val = @closure U tU (MulAction.orbit G x) →
          select (e.symm C) = d.labelPathOfResidual bond hFactor x := by
  let F := d.compatibleAmbientPath hIncreasing bond hFactor ∘ select
  have hF : Measurable F := (d.measurable_compatibleAmbientPath hIncreasing bond hFactor).comp hSelect
  have hFInj : Function.Injective F :=
    (d.injective_compatibleAmbientPath hIncreasing bond hFactor).comp hSelectBij.injective
  obtain ⟨chooseRep, hChooseRep, hRealizes⟩ :=
    d.exists_cofinalRepresentative hIncreasing bond hFactor hPolish hAction K hBorel
  let r := chooseRep ∘ select
  have hrPath (p : D) : d.labelPathOfResidual bond hFactor (r p) = select p := by
    apply Subtype.ext
    funext n
    exact (hRealizes (select p)).1 n
  obtain ⟨f, _, hRelative, _, hFinish⟩ :=
    exists_CHLimitGoodClosureIdentification t hIncreasing hPolish hAction K U hClosed hNoLocal
      F hF hFInj r (fun p => (hRealizes (select p)).2)
  have hCoverage (C : GoodOrbitClosure G tU) :
      ∃ p : D, (Subtype.val : U → X) '' C.val = ⋂ n, ((F p).val n).val := by
    obtain ⟨x, _, hCx⟩ := C.property
    obtain ⟨p, hp⟩ := hSelectBij.surjective (d.labelPathOfResidual bond hFactor x)
    refine ⟨p, ?_⟩
    change _ = ⋂ n, (d.ambient n ((select p).val n)).val
    rw [hCx, hp, d.image_residualClosure hClosed]
    exact d.joinClosure_labelPathOfResidual hIncreasing bond hFactor x
  obtain ⟨e, he⟩ := hFinish hCoverage
  have hRel (p : D) : (e p).val = @closure U tU (MulAction.orbit G (r p)) := by
    rw [he p]
    exact hRelative p
  refine ⟨e, r, hChooseRep.comp hSelect, hrPath, hRel, ?_⟩
  intro C x hCx
  have hSameRelative : @closure U tU (MulAction.orbit G (r (e.symm C))) =
      @closure U tU (MulAction.orbit G x) := by
    rw [← hRel, e.apply_symm_apply, hCx]
  have hSameAmbient : @closure X (iInf t) (MulAction.orbit G (r (e.symm C)).val) =
      @closure X (iInf t) (MulAction.orbit G x.val) := by
    rw [← d.image_residualClosure hClosed (r (e.symm C)), ← d.image_residualClosure hClosed x,
      hSameRelative]
  exact (hrPath (e.symm C)).symm.trans
    (d.selectedPath_eq_of_ambientClosure_eq bond hFactor _ _ hSameAmbient)

end Papers.DixmierSpectra260926319v2.Certificate.CHActiveClosureHistory
