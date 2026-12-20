module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeNodeEvaluation
public import Mathlib.Data.PNat.Basic
public import Mathlib.Logic.Equiv.List

/-!
# Exact positive child labels and the weighted tuple convention

Positive source labels k correspond bijectively to implementation indices k-1.
The actual weight is exactly k under that reindexing. Both tuple recursion
translations are proved; no extra cofinal-system hypothesis is introduced.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open SequenceGroups

/-- Positive paper labels and natural implementation indices are genuinely bijective. -/
def positiveIndexEquiv : ℕ+ ≃ ℕ := Equiv.pnatEquivNat

/-- Relabel whole finite paths, rather than only individual weights. -/
def positivePathEquiv : List ℕ+ ≃ List ℕ :=
  Equiv.listEquivOfEquiv positiveIndexEquiv

/-- The shifted implementation weight is precisely the source positive label. -/
theorem weight_positiveIndex (k : ℕ+) : weight (positiveIndexEquiv k) = (k : ℝ) := by
  change ((k.natPred + 1 : ℕ) : ℝ) = ((k : ℕ) : ℝ)
  exact congrArg (fun n : ℕ ↦ (n : ℝ)) (PNat.natPred_add_one k)

/-- The literal leaf-first tuple recursion with positive paper child labels. -/
inductive PositiveTupleAt (s : CofinalSystem) : CountableOrdinal → CountableOrdinal →
    List ℕ+ → List CountableOrdinal → Prop
  | root (α : CountableOrdinal) : PositiveTupleAt s α α [] []
  | extend {α γ : CountableOrdinal} (hα : α.val ≠ 0) (k : ℕ+)
      {ns : List ℕ+} {bs : List CountableOrdinal}
      (h : PositiveTupleAt s (s.childLevel α (positiveIndexEquiv k)) γ ns bs) :
      PositiveTupleAt s α γ (ns ++ [k]) (bs ++ [s.childLevel α (positiveIndexEquiv k)])

variable (s : CofinalSystem)

/-- Positive tuples translate to exactly the already checked natural-index tuple tree. -/
theorem positiveTupleAt_to_nat {α γ : CountableOrdinal} {ns : List ℕ+}
    {bs : List CountableOrdinal} (h : PositiveTupleAt s α γ ns bs) :
    s.TupleAt α γ (ns.map positiveIndexEquiv) bs := by
  induction h with
  | root α => exact .root α
  | extend hα k h ih =>
    simpa only [List.map_append, List.map_singleton] using
      (CofinalSystem.TupleAt.extend hα (positiveIndexEquiv k) ih)

/-- The inverse translation covers every actual natural-index tuple, with no range premise. -/
theorem natTupleAt_to_positive {α γ : CountableOrdinal} {ns : List ℕ}
    {bs : List CountableOrdinal} (h : s.TupleAt α γ ns bs) :
    PositiveTupleAt s α γ (ns.map positiveIndexEquiv.symm) bs := by
  induction h with
  | root α => exact .root α
  | extend hα n h ih =>
    simpa only [List.map_append, List.map_singleton, Equiv.apply_symm_apply] using
      (PositiveTupleAt.extend hα (positiveIndexEquiv.symm n)
        (by simpa only [Equiv.apply_symm_apply] using ih))

/-- Exact source tuple membership in both directions, not merely an injective encoding. -/
theorem positiveTupleAt_iff_nat {α γ : CountableOrdinal} {ns : List ℕ+}
    {bs : List CountableOrdinal} :
    PositiveTupleAt s α γ ns bs ↔ s.TupleAt α γ (ns.map positiveIndexEquiv) bs := by
  constructor
  · exact positiveTupleAt_to_nat s
  · intro h
    simpa only [List.map_map, Equiv.symm_comp_self, List.map_id] using
      (natTupleAt_to_positive s h)

/-- The actual weighted row becomes k times the child value under the source relabeling. -/
theorem positive_weighted_row {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {α : CountableOrdinal} (x : s.Ambient α Z) (u : s.Node α)
    (hu : (s.level u).val ≠ 0) (k : ℕ+) :
    row s x u (positiveIndexEquiv k) =
      (k : ℝ) • nodeValue s x (s.child u hu (positiveIndexEquiv k)) := by
  rw [row_positive s x u hu, weight_positiveIndex]

/-- Actual c0 reindexing by a bijection preserves its vanishing condition. -/
noncomputable def reindexC0 {I J V : Type*} [NormedAddCommGroup V]
    (e : I ≃ J) (f : DiscreteC0 J V) : DiscreteC0 I V :=
  c0Representative
    (hasC0Representative_restrict (g := fun j ↦ f j) ⟨f, fun _ ↦ rfl⟩ e e.injective)

@[simp] theorem reindexC0_apply {I J V : Type*} [NormedAddCommGroup V]
    (e : I ≃ J) (f : DiscreteC0 J V) (i : I) : reindexC0 e f i = f (e i) :=
  c0Representative_apply _ _

/-- Reindexing preserves the exact sup norm, including finite and empty index sets. -/
theorem reindexC0_norm {I J V : Type*} [NormedAddCommGroup V]
    (e : I ≃ J) (f : DiscreteC0 J V) : ‖reindexC0 e f‖ = ‖f‖ := by
  apply le_antisymm
  · apply (norm_discreteC0_le_iff _ (norm_nonneg f)).2
    intro i
    rw [reindexC0_apply]
    exact norm_discreteC0_apply_le f (e i)
  · apply (norm_discreteC0_le_iff f (norm_nonneg (reindexC0 e f))).2
    intro j
    calc
      ‖f j‖ = ‖reindexC0 e f (e.symm j)‖ := by rw [reindexC0_apply, e.apply_symm_apply]
      _ ≤ ‖reindexC0 e f‖ := norm_discreteC0_apply_le _ _

/-- Relabeling actual c0 coordinate families preserves the exact norm metric and topology. -/
noncomputable def reindexC0IsometryEquiv {I J V : Type*} [NormedAddCommGroup V]
    (e : I ≃ J) : DiscreteC0 J V ≃ᵢ DiscreteC0 I V where
  toEquiv :=
    { toFun := reindexC0 e
      invFun := reindexC0 e.symm
      left_inv f := by
        apply DFunLike.ext
        intro j
        rw [reindexC0_apply, reindexC0_apply, e.apply_symm_apply]
      right_inv f := by
        apply DFunLike.ext
        intro i
        rw [reindexC0_apply, reindexC0_apply, e.symm_apply_apply] }
  isometry_toFun := isometry_iff_dist_eq.2 fun f g ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have heq : reindexC0 e f - reindexC0 e g = reindexC0 e (f - g) := by
      apply DFunLike.ext
      intro i
      change reindexC0 e f i - reindexC0 e g i = reindexC0 e (f - g) i
      rw [reindexC0_apply, reindexC0_apply, reindexC0_apply]
      rfl
    rw [heq, reindexC0_norm]

end Papers.ComplexityPolishSubgroups20261115.BanachTree
