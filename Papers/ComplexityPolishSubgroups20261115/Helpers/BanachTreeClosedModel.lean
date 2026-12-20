module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeC0
public import Mathlib.Analysis.Normed.Group.Submodule

/-!
# The concrete closed linear coordinate model of a weighted tree stage

The two factors are precisely the printed c0 row family and crossing family.
Compatibility is imposed by actual closed linear equations. No closedness,
linearity, completeness or range identification is taken as a structure field.
The all-earlier-stage leaf-range equivalence and separability remain separate
obligations; the current-stage projection alone does not clear treeSpace.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology
open scoped Ordinal OnePoint ZeroAtInfty
open SequenceGroups

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

/-- The actual product of the two c0 factors, carrying its standard max norm. -/
abbrev CoordinateModel (γ : Ordinal) :=
  DiscreteC0 (LevelNode s (α := α) γ) C(OnePoint ℕ, Z) ×
    DiscreteC0 (Crossing s (α := α) γ) Z

/-- A child of a modeled node is another modeled node. -/
def childLevelNode {γ : Ordinal} (u : LevelNode s (α := α) γ)
    (hu : (s.level u.val).val ≠ 0) (n : ℕ) : LevelNode s (α := α) γ :=
  ⟨s.child u.val hu n, (s.child_lt u.val hu n).le.trans u.property⟩

/-- A crossing's child has strictly smaller rank than the modeled stage. -/
def crossingChild {γ : Ordinal} (p : Crossing s (α := α) γ) :
    LevelNode s (α := α) γ :=
  ⟨s.child p.val.1 (crossing_parent_positive s p) p.val.2,
    by rw [s.level_child]; exact p.property.1.le⟩

/-- The three literal compatibility families in the two-factor model. -/
def Compatible {γ : Ordinal} (z : CoordinateModel s (Z := Z) (α := α) γ) : Prop :=
  (∀ u : LevelNode s (α := α) γ, (s.level u.val).val = 0 →
    ∀ t : OnePoint ℕ, z.1 u t = z.1 u ∞) ∧
  (∀ u : LevelNode s (α := α) γ, ∀ hu : (s.level u.val).val ≠ 0, ∀ n : ℕ,
    z.1 u n = weight n • z.1 (childLevelNode s u hu n) ∞) ∧
  ∀ p : Crossing s (α := α) γ,
    z.2 p = weight p.val.2 • z.1 (crossingChild s p) ∞

/-- These exact equations form a linear subspace of the actual c0 product. -/
def compatibleSubmodule (γ : Ordinal) :
    Submodule ℝ (CoordinateModel s (Z := Z) (α := α) γ) where
  carrier := {z | Compatible s z}
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu t
      rfl
    · intro u hu n
      simp
    · intro p
      simp
  add_mem' := by
    intro z w hz hw
    refine ⟨?_, ?_, ?_⟩
    · intro u hu t
      change z.1 u t + w.1 u t = z.1 u ∞ + w.1 u ∞
      rw [hz.1 u hu t, hw.1 u hu t]
    · intro u hu n
      change z.1 u n + w.1 u n =
        weight n • (z.1 (childLevelNode s u hu n) ∞ + w.1 (childLevelNode s u hu n) ∞)
      rw [hz.2.1 u hu n, hw.2.1 u hu n, smul_add]
    · intro p
      change z.2 p + w.2 p =
        weight p.val.2 • (z.1 (crossingChild s p) ∞ + w.1 (crossingChild s p) ∞)
      rw [hz.2.2 p, hw.2.2 p, smul_add]
  smul_mem' := by
    intro c z hz
    refine ⟨?_, ?_, ?_⟩
    · intro u hu t
      change c • z.1 u t = c • z.1 u ∞
      rw [hz.1 u hu t]
    · intro u hu n
      change c • z.1 u n = weight n • (c • z.1 (childLevelNode s u hu n) ∞)
      rw [hz.2.1 u hu n]
      simp only [smul_smul, mul_comm]
    · intro p
      change c • z.2 p = weight p.val.2 • (c • z.1 (crossingChild s p) ∞)
      rw [hz.2.2 p]
      simp only [smul_smul, mul_comm]

omit [NormedSpace ℝ Z] in
theorem continuous_modelRow {γ : Ordinal} (u : LevelNode s (α := α) γ)
    (t : OnePoint ℕ) :
    Continuous (fun z : CoordinateModel s (Z := Z) (α := α) γ ↦ z.1 u t) :=
  (continuous_eval_const t).comp ((continuous_discreteC0_eval u).comp continuous_fst)

omit [NormedSpace ℝ Z] in
theorem continuous_modelCrossing {γ : Ordinal} (p : Crossing s (α := α) γ) :
    Continuous (fun z : CoordinateModel s (Z := Z) (α := α) γ ↦ z.2 p) :=
  (continuous_discreteC0_eval p).comp continuous_snd

/-- All compatibility equations are closed in the genuine sup-norm topology. -/
theorem isClosed_compatible (γ : Ordinal) :
    IsClosed {z : CoordinateModel s (Z := Z) (α := α) γ | Compatible s z} := by
  simp only [Compatible, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun u ↦ isClosed_iInter fun hu ↦ isClosed_iInter fun t ↦ ?_
    exact isClosed_eq (continuous_modelRow s u t) (continuous_modelRow s u ∞)
  · refine isClosed_iInter fun u ↦ isClosed_iInter fun hu ↦ isClosed_iInter fun n ↦ ?_
    exact isClosed_eq (continuous_modelRow s u n)
      ((continuous_modelRow s (childLevelNode s u hu n) ∞).const_smul (weight n))
  · refine isClosed_iInter fun p ↦ ?_
    exact isClosed_eq (continuous_modelCrossing s p)
      ((continuous_modelRow s (crossingChild s p) ∞).const_smul (weight p.val.2))

/-- Completeness is inherited from the actual closed normed coordinate subspace. -/
instance compatibleModelComplete [CompleteSpace Z] (γ : Ordinal) :
    CompleteSpace (compatibleSubmodule s (Z := Z) (α := α) γ) :=
  (isClosed_compatible s γ).completeSpace_coe

/-- The leaf map evaluates the actual leaf rows at their common value. -/
def modelLeafLinear (γ : Ordinal) :
    CoordinateModel s (Z := Z) (α := α) γ →ₗ[ℝ] s.Ambient α Z where
  toFun z u := z.1 ⟨u.val, by simpa only [u.property] using (zero_le : (0 : Ordinal) ≤ γ)⟩ ∞
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Model values coincide with the manuscript's recursive weighted node values. -/
theorem nodeValue_modelLeaf {γ : Ordinal}
    (z : compatibleSubmodule s (Z := Z) (α := α) γ)
    (u : s.Node α) (hu : (s.level u).val ≤ γ) :
    nodeValue s (modelLeafLinear s γ z.val) u = z.val.1 ⟨u, hu⟩ ∞ := by
  revert hu
  refine (s.node_wellFounded α).induction
    (C := fun v ↦ ∀ hv : (s.level v).val ≤ γ,
      nodeValue s (modelLeafLinear s γ z.val) v = z.val.1 ⟨v, hv⟩ ∞) u ?_
  intro u ih hu
  by_cases hz : (s.level u).val = 0
  · rw [nodeValue_eq, valueStep, dif_pos hz]
    rfl
  · rw [nodeValue_positive s _ u hz]
    have hr : row s (modelLeafLinear s γ z.val) u =
        fun n : ℕ ↦ z.val.1 ⟨u, hu⟩ n := by
      funext n
      rw [row_positive s _ u hz n,
        ih (s.child u hz n) (s.child_lt u hz n) ((s.child_lt u hz n).le.trans hu)]
      exact (z.property.2.1 ⟨u, hu⟩ hz n).symm
    rw [hr]
    exact ((OnePoint.continuous_iff_from_nat (z.val.1 ⟨u, hu⟩)).1
      (z.val.1 ⟨u, hu⟩).continuous).limUnder_eq

/-- The complete continuous model row is exactly the actual weighted source row. -/
theorem modelRow_eq_rowFunction {γ : Ordinal}
    (z : compatibleSubmodule s (Z := Z) (α := α) γ)
    (u : LevelNode s (α := α) γ) (t : OnePoint ℕ) :
    z.val.1 u t = rowFunction s (modelLeafLinear s γ z.val) u.val t := by
  refine OnePoint.rec ?_ (fun n ↦ ?_) t
  · exact (nodeValue_modelLeaf s z u.val u.property).symm
  · change z.val.1 u n = row s (modelLeafLinear s γ z.val) u.val n
    by_cases hz : (s.level u.val).val = 0
    · rw [row, dif_pos hz]
      exact z.property.1 u hz n
    · rw [row_positive s _ u.val hz n,
        nodeValue_modelLeaf s z (s.child u.val hz n)
          ((s.child_lt u.val hz n).le.trans u.property)]
      exact z.property.2.1 u hz n

/-- The leaf image satisfies both printed conditions at the current modeled rank.
The conditions at every earlier rank remain a separate finite-fiber proof. -/
theorem currentConditions_modelLeaf {γ : Ordinal}
    (z : compatibleSubmodule s (Z := Z) (α := α) γ) :
    RowCondition s γ (modelLeafLinear s γ z.val) ∧
      CrossingCondition s γ (modelLeafLinear s γ z.val) := by
  refine ⟨⟨z.val.1, modelRow_eq_rowFunction s z⟩, z.val.2, ?_⟩
  intro p
  rw [crossingValue, nodeValue_modelLeaf s z
    (s.child p.val.1 (crossing_parent_positive s p) p.val.2)
    (by rw [s.level_child]; exact p.property.1.le)]
  exact z.property.2.2 p

end Papers.ComplexityPolishSubgroups20261115.BanachTree
