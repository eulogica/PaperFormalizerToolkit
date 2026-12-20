module

public import Papers.DixmierSpectra260926319v2.Certificate.CHLimitStageFromJoinedClosures
public import Papers.DixmierSpectra260926319v2.Certificate.CHOrdinalLimitExtensions

/-!
# The geometric limit construction along a cofinal sequence

Take the actual history bonds along one cofinal sequence. The joined
closure identifications over its path space produce the countable-limit
stage. Every earlier ordinal stage then has a coherent transition to it.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

universe u v

section History

variable {ι : Type v} [Preorder ι]
  {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {T : ι → Type u} [∀ i, MeasurableSpace (T i)] [∀ i, StandardBorelSpace (T i)]

/-- The actual ordered history restricted along the selected sequence. -/
def cofinalStageLabelHistory
    (stages : ∀ i, CHQuotientStage (T := T i) P R)
    (earlier : ∀ i j, i ≤ j → CHStageExtension (stages i) (stages j))
    (hRefl : ∀ i, earlier i i le_rfl = CHStageExtension.refl (stages i))
    (hTrans : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      (earlier i j hij).trans (earlier j k hjk) = earlier i k (hij.trans hjk))
    (s : ℕ → ι) (hs : Monotone s) : CHLabelBondHistory (T := fun n => T (s n)) :=
  CHLabelBondHistory.ofStageExtensions (fun n => stages (s n))
    (fun m n h => earlier (s m) (s n) (hs h))
    (fun n => hRefl (s n))
    (fun l m n hlm hmn => hTrans (s l) (s m) (s n) (hs hlm) (hs hmn))

variable
  (stages : ∀ i, CHQuotientStage (T := T i) P R)
  (earlier : ∀ i j, i ≤ j → CHStageExtension (stages i) (stages j))
  (hRefl : ∀ i, earlier i i le_rfl = CHStageExtension.refl (stages i))
  (hTrans : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
    (earlier i j hij).trans (earlier j k hjk) = earlier i k (hij.trans hjk))
  (s : ℕ → ι) (hs : Monotone s)

local notation "cofinalBonds" => cofinalStageLabelHistory stages earlier hRefl hTrans s hs
local notation "Paths" => CompatibleLabelPath (T := fun n : ℕ => T (s n))
  (CHLabelBondHistory.adjacent cofinalBonds)
local notation "H" => (⋃ n, CHQuotientSide.core (CHQuotientStage.left (stages (s n))))
local notation "K" => (⋃ n, CHQuotientSide.core (CHQuotientStage.right (stages (s n))))

variable {G J : Type u} [Group G] [Group J] [MulAction G X] [MulAction J Y]
  [TopologicalSpace G] [TopologicalSpace J] [SeparableSpace G] [SeparableSpace J]
  [tX : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X] [BorelSpace X]
  [tY : TopologicalSpace Y] [PolishSpace Y] [ContinuousSMul J Y] [BorelSpace Y]
  (hSmulLeft : ∀ (g : G) (x : X), P.relation.r x (g • x))
  (hSmulRight : ∀ (g : J) (y : Y), R.relation.r y (g • y))

local notation "U" => activeResidualSubMulAction P H hSmulLeft
local notation "V" => activeResidualSubMulAction R K hSmulRight
local notation "tU" => TopologicalSpace.induced (Subtype.val : U → X) tX
local notation "tV" => TopologicalSpace.induced (Subtype.val : V → Y) tY

/-- Apply the joined-residual construction along the selected sequence
and extend its transitions to every stage of the earlier history. -/
theorem exists_CHLimitStage_from_cofinalHistory
    (hCofinal : ∀ i, ∃ n, i ≤ s n)
    (coverLeft : ClosedOrbitCover G X) (coverRight : ClosedOrbitCover J Y)
    (hOrbitLeft : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hOrbitRight : ∀ x y : Y, R.relation.r x y ↔ y ∈ MulAction.orbit J x)
    (hClosedLeft : IsClosed (P.quotientMap ⁻¹' Hᶜ))
    (hClosedRight : IsClosed (R.quotientMap ⁻¹' Kᶜ))
    (hNoLocalLeft : @locallyClosedOrbitLocus G U _ _ tU = ∅)
    (hNoLocalRight : @locallyClosedOrbitLocus J V _ _ tV = ∅)
    (eLeft : Paths ≃ᵐ GoodOrbitClosure G tU)
    (eRight : Paths ≃ᵐ GoodOrbitClosure J tV)
    (hEarlierLeft : ∀ (C : GoodOrbitClosure G tU) (x : U),
      C.val = @closure U tU (MulAction.orbit G x) →
        ∀ n, (eLeft.symm C).val n = (stages (s n)).left.label
          ⟨P.quotientMap x.val, fun h => x.property (mem_iUnion_of_mem n h)⟩)
    (hEarlierRight : ∀ (C : GoodOrbitClosure J tV) (y : V),
      C.val = @closure V tV (MulAction.orbit J y) →
        ∀ n, (eRight.symm C).val n = (stages (s n)).right.label
          ⟨R.quotientMap y.val, fun h => y.property (mem_iUnion_of_mem n h)⟩) :
    letI : StandardBorelSpace Paths :=
      standardBorelSpace_compatibleLabelPath (T := fun n : ℕ => T (s n))
        (cofinalBonds).adjacent (cofinalBonds).measurable_adjacent
    ∃ next : CHQuotientStage (T := Paths) P R,
      ∃ E : ∀ i, CHStageExtension (stages i) next,
        (∀ n : ℕ, Eq (α := Paths → T (s n)) (E (s n)).bond
          (compatibleLabelPathCoordinate (T := fun k : ℕ => T (s k))
            (CHLabelBondHistory.adjacent cofinalBonds) n)) ∧
        ∀ i j (h : i ≤ j), (earlier i j h).trans (E j) = E i := by
  letI : StandardBorelSpace Paths :=
    standardBorelSpace_compatibleLabelPath (T := fun n : ℕ => T (s n))
        (cofinalBonds).adjacent (cofinalBonds).measurable_adjacent
  obtain ⟨next, F, hF, hFComp⟩ :=
    exists_CHLimitStage_of_joinedClosures (T := fun n : ℕ => T (s n))
      (fun n => stages (s n)) hSmulLeft hSmulRight
      (fun m n h => earlier (s m) (s n) (hs h)) cofinalBonds (fun _ _ _ => rfl)
      coverLeft coverRight hOrbitLeft hOrbitRight hClosedLeft hClosedRight
      hNoLocalLeft hNoLocalRight eLeft eRight hEarlierLeft hEarlierRight
  obtain ⟨E, hE, hComp⟩ :=
    exists_limitExtensions_of_cofinal stages earlier hRefl hTrans s hs hCofinal next F hFComp
  refine ⟨next, E, ?_, hComp⟩
  intro n
  exact (congrArg (fun e : CHStageExtension (stages (s n)) next => e.bond) (hE n)).trans (hF n)

end History

end Papers.DixmierSpectra260926319v2.Certificate
