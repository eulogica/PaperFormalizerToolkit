module

public import Papers.DixmierSpectra260926319v2.Certificate.CHCofinalLabelRestriction
public import Papers.DixmierSpectra260926319v2.Certificate.CHStageExtensionComposition

/-!
# Composing the transition maps at a countable limit

The full history determines the ordered label bonds. The maps to the
limit are its coordinate projections, which compose with the earlier
bonds by the path equations.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

section Extension

open Set

variable {X Y T S : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace T] [StandardBorelSpace T]
  [MeasurableSpace S] [StandardBorelSpace S]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}

namespace CHStageExtension

/-- The identity transition of a stage. -/
def refl (a : CHQuotientStage (T := T) P R) : CHStageExtension a a where
  left_le := subset_rfl
  right_le := subset_rfl
  coreExtends := fun _ => rfl
  bond := id
  measurable_bond := measurable_id
  surjective_bond := fun x => ⟨x, rfl⟩
  left_factor := fun _ => rfl
  right_factor := fun _ => rfl
  left_absorption := fun B _ => congrArg a.left.sectionEvent (a.left.restrict_sectionEvent B)
  right_absorption := fun B _ => congrArg a.right.sectionEvent (a.right.restrict_sectionEvent B)
  core_matching := by
    intro B _
    rw [a.left.restrict_sectionEvent, a.right.restrict_sectionEvent]

/-- The bond is the only data field of a transition between fixed stages. -/
theorem ext_bond {a : CHQuotientStage (T := T) P R} {b : CHQuotientStage (T := S) P R}
    (E F : CHStageExtension a b) (hBond : E.bond = F.bond) : E = F := by
  cases E
  cases F
  cases hBond
  rfl

end CHStageExtension

end Extension

section History

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {T : ℕ → Type*} [∀ n, MeasurableSpace (T n)] [∀ n, StandardBorelSpace (T n)]
  (stages : ∀ n, CHQuotientStage (T := T n) P R)
  (earlier : ∀ m n, m ≤ n → CHStageExtension (stages m) (stages n))

/-- Use the actual transition bonds and their composition for the history
from which compatible paths are formed. -/
def CHLabelBondHistory.ofStageExtensions
    (hRefl : ∀ n, earlier n n (Nat.le_refl n) = CHStageExtension.refl (stages n))
    (hTrans : ∀ m n k (hmn : m ≤ n) (hnk : n ≤ k),
      (earlier m n hmn).trans (earlier n k hnk) = earlier m k (hmn.trans hnk)) :
    CHLabelBondHistory (T := T) where
  adjacent n := (earlier n (n + 1) (Nat.le_succ n)).bond
  composite m n h := (earlier m n h).bond
  measurable_adjacent n := (earlier n (n + 1) (Nat.le_succ n)).measurable_bond
  measurable_composite m n h := (earlier m n h).measurable_bond
  composite_refl n x := congrArg (fun E : CHStageExtension (stages n) (stages n) => E.bond x) (hRefl n)
  composite_step m n hmn x :=
    congrArg (fun E : CHStageExtension (stages m) (stages (n + 1)) => E.bond x)
      (hTrans m n (n + 1) hmn (Nat.le_succ n)).symm

/-- Choose the actual transitions into the limit. They compose as
transitions, with the bond equations supplied by the compatible paths. -/
theorem exists_coherentLimitExtensions
    (history : CHLabelBondHistory (T := T))
    [StandardBorelSpace (CompatibleLabelPath history.adjacent)]
    (hComposite : ∀ m n (h : m ≤ n), history.composite m n h = (earlier m n h).bond)
    (next : CHQuotientStage (T := CompatibleLabelPath history.adjacent) P R)
    (hNext : ∀ n, ∃ F : CHStageExtension (stages n) next,
      F.bond = compatibleLabelPathCoordinate history.adjacent n) :
    ∃ F : ∀ n, CHStageExtension (stages n) next,
      (∀ n, (F n).bond = compatibleLabelPathCoordinate history.adjacent n) ∧
      ∀ m n (h : m ≤ n), (earlier m n h).trans (F n) = F m := by
  let F (n : ℕ) := Classical.choose (hNext n)
  have hF (n : ℕ) : (F n).bond = compatibleLabelPathCoordinate history.adjacent n :=
    Classical.choose_spec (hNext n)
  refine ⟨F, hF, fun m n h => CHStageExtension.ext_bond _ _ ?_⟩
  funext p
  change (earlier m n h).bond ((F n).bond p) = (F m).bond p
  rw [hF n, hF m, ← hComposite m n h]
  exact compatibleLabelPath_composite history p m n h

end History

end Papers.DixmierSpectra260926319v2.Certificate
