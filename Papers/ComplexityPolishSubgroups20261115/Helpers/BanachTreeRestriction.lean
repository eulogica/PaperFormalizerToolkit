module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeClosedModel
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeCofinal

/-!
# The literal lower-stage crossing split

A lower crossing has either a parent through the modeled rank, controlled by the
c0 family of uniform rows with finite child fibers, or a parent above that rank,
where it is an injective restriction of the modeled crossing family. These are
actual index maps, not finiteness or vanishing assumptions on the tree model.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology
open scoped Ordinal OnePoint ZeroAtInfty
open SequenceGroups

/-- Two complementary subtype restrictions being c0 implies the original family is c0. -/
theorem hasC0Representative_of_parts {E V : Type*} [NormedAddCommGroup V]
    (P : E → Prop) (f : E → V)
    (h₁ : HasC0Representative (fun e : {e // P e} ↦ f e.val))
    (h₂ : HasC0Representative (fun e : {e // ¬ P e} ↦ f e.val)) :
    HasC0Representative f := by
  classical
  apply (hasC0Representative_iff_tendsto_cofinite f).2
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have h₁f := Filter.eventually_cofinite.1
    (Metric.tendsto_nhds.1 ((hasC0Representative_iff_tendsto_cofinite _).1 h₁) ε hε)
  have h₂f := Filter.eventually_cofinite.1
    (Metric.tendsto_nhds.1 ((hasC0Representative_iff_tendsto_cofinite _).1 h₂) ε hε)
  apply Filter.eventually_cofinite.2
  refine ((h₁f.image Subtype.val).union (h₂f.image Subtype.val)).subset ?_
  intro e he
  by_cases hp : P e
  · exact Or.inl ⟨⟨e, hp⟩, he, rfl⟩
  · exact Or.inr ⟨⟨e, hp⟩, he, rfl⟩

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

/-- Lower crossings whose parent already occurs in the modeled row family. -/
abbrev LowCrossing (ξ γ : Ordinal) :=
  {p : Crossing s (α := α) ξ // (s.level p.val.1).val ≤ γ}

/-- The actual parent coordinate in the modeled c0 row family. -/
def lowCrossingParent {ξ γ : Ordinal} (p : LowCrossing s (α := α) ξ γ) :
    LevelNode s (α := α) γ := ⟨p.val.val.1, p.property⟩

/-- A fixed modeled parent has only finitely many lower crossing children. -/
theorem finite_lowCrossingParent_fiber (ξ γ : Ordinal)
    (u : LevelNode s (α := α) γ) :
    Set.Finite (lowCrossingParent s (ξ := ξ) ⁻¹' {u}) := by
  classical
  let E := lowCrossingParent s (ξ := ξ) ⁻¹' {u}
  have hp (q : E) : q.val.val.val.1 = u.val :=
    congrArg Subtype.val (Set.mem_singleton_iff.1 q.property)
  by_cases hu : ξ < (s.level u.val).val
  · let J := {n : ℕ // (s.childLevel (s.level u.val) n).val < ξ}
    have : Finite J := (finite_childLevel_lt s (s.level u.val) hu).to_subtype
    let j : E → J := fun q ↦ ⟨q.val.val.val.2,
      by simpa only [hp q] using q.val.val.property.1⟩
    have hj : Function.Injective j := by
      intro q r h
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext ((hp q).trans (hp r).symm) (congrArg Subtype.val h)
    have : Finite E := Finite.of_injective j hj
    exact Set.finite_coe_iff.mp this
  · have : IsEmpty E := ⟨fun q ↦ hu (by simpa only [hp q] using q.val.val.property.2)⟩
    exact Set.finite_coe_iff.mp (inferInstance : Finite E)

/-- Above the modeled parent rank, a lower crossing is a current crossing. -/
def highCrossingInclusion {ξ γ : Ordinal} (hξγ : ξ < γ)
    (p : {p : Crossing s (α := α) ξ // ¬ (s.level p.val.1).val ≤ γ}) :
    Crossing s (α := α) γ :=
  ⟨p.val.val, p.val.property.1.trans hξγ, lt_of_not_ge p.property⟩

theorem highCrossingInclusion_injective {ξ γ : Ordinal} (hξγ : ξ < γ) :
    Function.Injective (highCrossingInclusion s (α := α) hξγ) := by
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun r : Crossing s (α := α) γ ↦ r.val) h

/-- Low-parent crossing coordinates are entries of actual modeled uniform rows. -/
theorem lowCrossingValue_eq_modelRow {ξ γ : Ordinal} (hξγ : ξ < γ)
    (z : compatibleSubmodule s (Z := Z) (α := α) γ)
    (p : LowCrossing s (α := α) ξ γ) :
    crossingValue s (γ := ξ) (modelLeafLinear s γ z.val) p.val =
      z.val.1 (lowCrossingParent s p) p.val.val.2 := by
  rw [crossingValue, nodeValue_modelLeaf s z
    (s.child p.val.val.1 (crossing_parent_positive s p.val) p.val.val.2)
    (by rw [s.level_child]; exact p.val.property.1.le.trans hξγ.le)]
  exact (z.property.2.1 (lowCrossingParent s p)
    (crossing_parent_positive s p.val) p.val.val.2).symm

/-- The low-parent part is c0 by genuine finite fibers and row sup-norm control. -/
theorem low_crossings_c0 {ξ γ : Ordinal} (hξγ : ξ < γ)
    (z : compatibleSubmodule s (Z := Z) (α := α) γ) :
    HasC0Representative (fun p : LowCrossing s (α := α) ξ γ ↦
      crossingValue s (γ := ξ) (modelLeafLinear s γ z.val) p.val) := by
  refine hasC0Representative_of_norm_le_finite_fibers
    (g := fun u : LevelNode s (α := α) γ ↦ z.val.1 u) ⟨z.val.1, fun _ ↦ rfl⟩
    (lowCrossingParent s) (finite_lowCrossingParent_fiber s ξ γ) _ ?_
  intro p
  rw [lowCrossingValue_eq_modelRow s hξγ z p]
  exact (z.val.1 (lowCrossingParent s p)).norm_coe_le_norm p.val.val.2

/-- The high-parent part is exactly an injective restriction of the current c0 family. -/
theorem high_crossings_c0 {ξ γ : Ordinal} (hξγ : ξ < γ)
    (z : compatibleSubmodule s (Z := Z) (α := α) γ) :
    HasC0Representative
      (fun p : {p : Crossing s (α := α) ξ // ¬ (s.level p.val.1).val ≤ γ} ↦
        crossingValue s (γ := ξ) (modelLeafLinear s γ z.val) p.val) := by
  convert hasC0Representative_restrict (currentConditions_modelLeaf s z).2
    (highCrossingInclusion s hξγ) (highCrossingInclusion_injective s hξγ) using 1
  funext p
  rfl

/-- The literal lower crossing condition, with both parent-rank cases retained. -/
theorem lower_crossingCondition_modelLeaf {ξ γ : Ordinal} (hξγ : ξ < γ)
    (z : compatibleSubmodule s (Z := Z) (α := α) γ) :
    CrossingCondition s ξ (modelLeafLinear s γ z.val) := by
  exact hasC0Representative_of_parts (fun p ↦ (s.level p.val.1).val ≤ γ)
    (crossingValue s (γ := ξ) (modelLeafLinear s γ z.val))
    (low_crossings_c0 s hξγ z) (high_crossings_c0 s hξγ z)

/-- Lower row families are literal injective restrictions of the modeled c0 family. -/
theorem lower_rowCondition_modelLeaf {ξ γ : Ordinal} (hξγ : ξ ≤ γ)
    (z : compatibleSubmodule s (Z := Z) (α := α) γ) :
    RowCondition s ξ (modelLeafLinear s γ z.val) := by
  let e : LevelNode s (α := α) ξ → LevelNode s (α := α) γ :=
    fun u ↦ ⟨u.val, u.property.trans hξγ⟩
  have he : Function.Injective e := by
    intro u v h
    exact Subtype.ext (congrArg (fun r : LevelNode s (α := α) γ ↦ r.val) h)
  obtain ⟨f, hf⟩ := hasC0Representative_restrict
    (g := fun u : LevelNode s (α := α) γ ↦ z.val.1 u)
    ⟨z.val.1, fun _ ↦ rfl⟩ e he
  refine ⟨f, fun u t ↦ ?_⟩
  rw [hf u]
  exact modelRow_eq_rowFunction s z (e u) t

/-- Even the rank-zero leaf family has its actual c0 representative. -/
theorem leaf_c0_modelLeaf {γ : Ordinal}
    (z : compatibleSubmodule s (Z := Z) (α := α) γ) :
    HasC0Representative (modelLeafLinear s γ z.val) := by
  let e : s.Leaf α → LevelNode s (α := α) γ :=
    fun u ↦ ⟨u.val, by simpa only [u.property] using (zero_le : (0 : Ordinal) ≤ γ)⟩
  have he : Function.Injective e := by
    intro u v h
    exact Subtype.ext (congrArg (fun r : LevelNode s (α := α) γ ↦ r.val) h)
  refine hasC0Representative_of_norm_le_finite_fibers
    (g := fun u : LevelNode s (α := α) γ ↦ z.val.1 u)
    ⟨z.val.1, fun _ ↦ rfl⟩ e
    (fun u ↦ (Set.finite_singleton u).preimage he.injOn) _ ?_
  intro u
  exact (z.val.1 (e u)).norm_coe_le_norm ∞

/-- The model leaf image satisfies every earlier condition, not only the current one. -/
theorem modelLeaf_mem_treeCarrier {γ : Ordinal}
    (z : compatibleSubmodule s (Z := Z) (α := α) γ) :
    modelLeafLinear s γ z.val ∈ treeCarrier s γ := by
  intro ξ hξ
  by_cases hz : ξ = 0
  · subst ξ
    simpa [CurrentCondition] using leaf_c0_modelLeaf s z
  · rcases hξ.eq_or_lt with rfl | hlt
    · simpa only [CurrentCondition, if_neg hz] using currentConditions_modelLeaf s z
    · simpa only [CurrentCondition, if_neg hz] using
        And.intro (lower_rowCondition_modelLeaf s hlt.le z)
          (lower_crossingCondition_modelLeaf s hlt z)

/-- The actual closed-model leaf map into the literal recursively defined carrier. -/
def compatibleToTree {γ : Ordinal}
    (z : compatibleSubmodule s (Z := Z) (α := α) γ) :
    treeSpace s (Z := Z) (α := α) γ :=
  ⟨modelLeafLinear s γ z.val, modelLeaf_mem_treeCarrier s z⟩

end Papers.ComplexityPolishSubgroups20261115.BanachTree
