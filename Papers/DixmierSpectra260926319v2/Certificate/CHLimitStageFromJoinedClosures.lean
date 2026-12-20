module

public import Papers.DixmierSpectra260926319v2.Certificate.CHLimitSideFromClosure
public import Papers.DixmierSpectra260926319v2.Certificate.CHLimitStageCoherence
public import Papers.DixmierSpectra260926319v2.Certificate.CHLimitTransitionComposition

/-!
# The countable-limit stage from joined closure identifications

On each joined residual, the independent path-to-closure identification
determines the full historical labels. Apply the actual residual
construction on both sides, then adjoin and match the first copies.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

universe u

private theorem limit_pathCoordinate_factors
    {G X : Type u} [Group G] [MulAction G X] [tX : TopologicalSpace X]
    [MeasurableSpace X] [StandardBorelSpace X] {P : BorelQuotientPresentation X}
    {T : ℕ → Type u} [∀ n, MeasurableSpace (T n)] [∀ n, StandardBorelSpace (T n)]
    (history : CHLabelBondHistory (T := T))
    [StandardBorelSpace (CompatibleLabelPath history.adjacent)]
    (old : ∀ n, CHQuotientSide (T := T n) P)
    (hSmul : ∀ (g : G) (x : X), P.relation.r x (g • x))
    (d : CHLimitSideData (T := CompatibleLabelPath history.adjacent) P (⋃ n, (old n).core)) :
    let U := activeResidualSubMulAction P (⋃ n, (old n).core) hSmul
    let tU := TopologicalSpace.induced (Subtype.val : U → X) tX
    ∀ (hNoLocal : @locallyClosedOrbitLocus G U _ _ tU = ∅)
      (e : CompatibleLabelPath history.adjacent ≃ᵐ GoodOrbitClosure G tU)
      (hLabel : ∀ (x : U) (C : GoodOrbitClosure G tU),
        C.val = @closure U tU (MulAction.orbit G x) →
          d.label ⟨P.quotientMap x.val, x.property⟩ = e.symm C)
      (hEarlier : ∀ (C : GoodOrbitClosure G tU) (x : U),
        C.val = @closure U tU (MulAction.orbit G x) →
          ∀ n, (e.symm C).val n = (old n).label
            ⟨P.quotientMap x.val, fun h => x.property (mem_iUnion_of_mem n h)⟩),
      ∀ n (q : ((⋃ i, (old i).core)ᶜ : Set (Quotient P.relation))),
        compatibleLabelPathCoordinate history.adjacent n (d.label q) =
          (old n).label ⟨q.val, fun h => q.property (mem_iUnion_of_mem n h)⟩ := by
  dsimp only
  intro hNoLocal e hLabel hEarlier n q
  obtain ⟨x, hx⟩ := P.quotientMap_surjective q.val
  let U := activeResidualSubMulAction P (⋃ i, (old i).core) hSmul
  let tU := TopologicalSpace.induced (Subtype.val : U → X) tX
  let xU : U := ⟨x, by
    change P.quotientMap x ∈ (⋃ i, (old i).core)ᶜ
    rw [hx]
    exact q.property⟩
  let C : GoodOrbitClosure G tU :=
    ⟨@closure U tU (MulAction.orbit G xU), xU,
      Set.eq_empty_iff_forall_notMem.mp hNoLocal xU, rfl⟩
  have hQuot : (⟨P.quotientMap xU.val, xU.property⟩ :
      ((⋃ i, (old i).core)ᶜ : Set (Quotient P.relation))) = q := Subtype.ext hx
  have hPath : d.label q = e.symm C :=
    (congrArg d.label hQuot).symm.trans (hLabel xU C rfl)
  change (d.label q).val n = _
  rw [hPath]
  exact (hEarlier C xU rfl n).trans (congrArg (old n).label (Subtype.ext hx))

section Joined

variable {G J X Y : Type u} [Group G] [Group J] [MulAction G X] [MulAction J Y]
  [TopologicalSpace G] [TopologicalSpace J] [SeparableSpace G] [SeparableSpace J]
  [tX : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
  [tY : TopologicalSpace Y] [PolishSpace Y] [ContinuousSMul J Y]
  [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {T : ℕ → Type u} [∀ n, MeasurableSpace (T n)] [∀ n, StandardBorelSpace (T n)]
  (stages : ∀ n, CHQuotientStage (T := T n) P R)
  (hSmulLeft : ∀ (g : G) (x : X), P.relation.r x (g • x))
  (hSmulRight : ∀ (g : J) (y : Y), R.relation.r y (g • y))

local notation "H" => (⋃ n, CHQuotientSide.core (CHQuotientStage.left (stages n)))
local notation "K" => (⋃ n, CHQuotientSide.core (CHQuotientStage.right (stages n)))
local notation "U" => activeResidualSubMulAction P H hSmulLeft
local notation "V" => activeResidualSubMulAction R K hSmulRight
local notation "tU" => TopologicalSpace.induced (Subtype.val : U → X) tX
local notation "tV" => TopologicalSpace.induced (Subtype.val : V → Y) tY

/-- The two joined closure identifications produce the new common-path
stage, whose bonding maps to all earlier stages are the exact projections. -/
theorem exists_CHLimitStage_of_joinedClosures
    (earlier : ∀ m n, m ≤ n → CHStageExtension (stages m) (stages n))
    (history : CHLabelBondHistory (T := T))
    (hComposite : ∀ m n (h : m ≤ n), history.composite m n h = (earlier m n h).bond)
    (coverLeft : ClosedOrbitCover G X) (coverRight : ClosedOrbitCover J Y)
    (hOrbitLeft : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hOrbitRight : ∀ x y : Y, R.relation.r x y ↔ y ∈ MulAction.orbit J x)
    (hClosedLeft : IsClosed (P.quotientMap ⁻¹' Hᶜ))
    (hClosedRight : IsClosed (R.quotientMap ⁻¹' Kᶜ))
    (hNoLocalLeft : @locallyClosedOrbitLocus G U _ _ tU = ∅)
    (hNoLocalRight : @locallyClosedOrbitLocus J V _ _ tV = ∅)
    (eLeft : CompatibleLabelPath history.adjacent ≃ᵐ GoodOrbitClosure G tU)
    (eRight : CompatibleLabelPath history.adjacent ≃ᵐ GoodOrbitClosure J tV)
    (hEarlierLeft : ∀ (C : GoodOrbitClosure G tU) (x : U),
      C.val = @closure U tU (MulAction.orbit G x) →
        ∀ n, (eLeft.symm C).val n = (stages n).left.label
          ⟨P.quotientMap x.val, fun h => x.property (mem_iUnion_of_mem n h)⟩)
    (hEarlierRight : ∀ (C : GoodOrbitClosure J tV) (y : V),
      C.val = @closure V tV (MulAction.orbit J y) →
        ∀ n, (eRight.symm C).val n = (stages n).right.label
          ⟨R.quotientMap y.val, fun h => y.property (mem_iUnion_of_mem n h)⟩) :
    letI : StandardBorelSpace (CompatibleLabelPath history.adjacent) :=
      standardBorelSpace_compatibleLabelPath history.adjacent history.measurable_adjacent
    ∃ next : CHQuotientStage (T := CompatibleLabelPath history.adjacent) P R,
      ∃ F : ∀ n, CHStageExtension (stages n) next,
        (∀ n, (F n).bond = compatibleLabelPathCoordinate history.adjacent n) ∧
        ∀ m n (h : m ≤ n), (earlier m n h).trans (F n) = F m := by
  letI : StandardBorelSpace (CompatibleLabelPath history.adjacent) :=
    standardBorelSpace_compatibleLabelPath history.adjacent history.measurable_adjacent
  have hAdjacent (n : ℕ) : history.adjacent n = (earlier n (n + 1) (Nat.le_succ n)).bond := by
    funext x
    have hStep := history.composite_step n n (Nat.le_refl n) x
    rw [history.composite_refl] at hStep
    exact hStep.symm.trans (congrFun (hComposite n (n + 1) (Nat.le_succ n)) x)
  have hSurj (n : ℕ) : Function.Surjective (history.adjacent n) := by
    rw [hAdjacent n]
    exact (earlier n (n + 1) (Nat.le_succ n)).surjective_bond
  have hNonempty := nonempty_compatibleLabelPath history.adjacent hSurj (stages 0).label_nonempty
  have hH : MeasurableSet H := MeasurableSet.iUnion fun n => (stages n).left.measurable_core
  have hK : MeasurableSet K := MeasurableSet.iUnion fun n => (stages n).right.measurable_core
  obtain ⟨l, hLabelLeft⟩ := exists_CHLimitSideData_of_closureEquiv P coverLeft hOrbitLeft hSmulLeft
    H hH hClosedLeft hNoLocalLeft eLeft
  obtain ⟨r, hLabelRight⟩ := exists_CHLimitSideData_of_closureEquiv R coverRight hOrbitRight hSmulRight
    K hK hClosedRight hNoLocalRight eRight
  obtain ⟨next, _, _, transitions⟩ := exists_CHLimitStage_of_pathData stages earlier l r hNonempty
    (compatibleLabelPathCoordinate history.adjacent)
    (measurable_compatibleLabelPathCoordinate history.adjacent)
    (surjective_compatibleLabelPathCoordinate history.adjacent hSurj)
    (limit_pathCoordinate_factors history (fun n => (stages n).left) hSmulLeft l
      hNoLocalLeft eLeft hLabelLeft hEarlierLeft)
    (limit_pathCoordinate_factors history (fun n => (stages n).right) hSmulRight r
      hNoLocalRight eRight hLabelRight hEarlierRight)
  refine ⟨next, exists_coherentLimitExtensions stages earlier history hComposite next ?_⟩
  intro n
  obtain ⟨E, hE, _, _⟩ := transitions n
  exact ⟨E, hE⟩

end Joined

end Papers.DixmierSpectra260926319v2.Certificate
