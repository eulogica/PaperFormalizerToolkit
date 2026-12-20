module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRowModel
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Order

/-!
# Weighted Banach-tree carriers and their prescribed coordinate norms

This module implements the definitions at manuscript lines3570–3611. The natural
index n encodes the positive source index n+1, including its scalar weight. Node
values are computed by well-founded recursion from the actual leaf assignment.
A row is represented on OnePoint Nat, with its genuine uniform/sup topology.

Both global c0 conditions are retained at every positive stage, including limits.
The definition by all lower current-stage conditions is the literal recursive
intersection definition, as the membership equivalence below proves. No Banach,
separability, linearity, or norm-monotonicity conclusion is assumed here. Those
are separate proof obligations for the architecture gate and Lemma printed-banach.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology
open scoped Ordinal OnePoint ZeroAtInfty
open SequenceGroups

/-- The usual c0 space on a discrete index set, using Mathlib's actual sup norm. -/
abbrev DiscreteC0 (I V : Type*) [TopologicalSpace V] [Zero V] :=
  @ZeroAtInftyContinuousMap I V ⊥ inferInstance inferInstance

/-- A function belongs to the actual c0 space, without postulating a witness. -/
def HasC0Representative {I V : Type*} [TopologicalSpace V] [Zero V] (f : I → V) : Prop :=
  ∃ g : DiscreteC0 I V, ∀ i, g i = f i

/-- Select the uniquely determined c0 representative of a function known to belong. -/
noncomputable def c0Representative {I V : Type*} [TopologicalSpace V] [Zero V]
    {f : I → V} (h : HasC0Representative f) : DiscreteC0 I V := h.choose

@[simp] theorem c0Representative_apply {I V : Type*} [TopologicalSpace V] [Zero V]
    {f : I → V} (h : HasC0Representative f) (i : I) : c0Representative h i = f i :=
  h.choose_spec i

/-- Choice of the representative introduces no extra coordinate or norm data. -/
theorem c0Representative_unique {I V : Type*} [TopologicalSpace V] [Zero V]
    {f : I → V} (h : HasC0Representative f) (g : DiscreteC0 I V)
    (hg : ∀ i, g i = f i) : c0Representative h = g := by
  exact DFunLike.ext _ _ (fun i ↦ (c0Representative_apply h i).trans (hg i).symm)

theorem norm_discreteC0_apply_le {I V : Type*} [NormedAddCommGroup V]
    (g : DiscreteC0 I V) (i : I) : ‖g i‖ ≤ ‖g‖ := by
  let : TopologicalSpace I := ⊥
  change ‖g.toBCF i‖ ≤ ‖g.toBCF‖
  exact g.toBCF.norm_coe_le_norm i

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

/-- Source k ranges over positive integers; Lean n is its predecessor. -/
def weight (n : ℕ) : ℝ := (n + 1 : ℕ)

@[simp] theorem weight_zero : weight 0 = 1 := by norm_num [weight]

theorem weight_pos (n : ℕ) : 0 < weight n := by
  dsimp [weight]
  positivity

/-- One weighted evaluation step, using only strictly lower-rank node values. -/
noncomputable def valueStep (x : s.Ambient α Z) (u : s.Node α)
    (v : ∀ w : s.Node α, (s.level w).val < (s.level u).val → Z) : Z :=
  if hu : (s.level u).val = 0 then x ⟨u, hu⟩
  else limUnder atTop (fun n ↦ weight n • v (s.child u hu n) (s.child_lt u hu n))

/-- Weighted recursive values of an actual leaf assignment. -/
noncomputable def nodeValue (x : s.Ambient α Z) : s.Node α → Z :=
  (s.node_wellFounded α).fix (valueStep s x)

theorem nodeValue_eq (x : s.Ambient α Z) (u : s.Node α) :
    nodeValue s x u = valueStep s x u (fun w _ ↦ nodeValue s x w) :=
  (s.node_wellFounded α).fix_eq (valueStep s x) u

@[simp] theorem nodeValue_leaf (x : s.Ambient α Z) (u : s.Leaf α) :
    nodeValue s x u.val = x u := by
  rw [nodeValue_eq, valueStep, dif_pos u.property]

/-- A leaf has a constant row; a nonleaf has the source's weighted child row. -/
noncomputable def row (x : s.Ambient α Z) (u : s.Node α) : ℕ → Z :=
  if hu : (s.level u).val = 0 then fun _ ↦ x ⟨u, hu⟩
  else fun n ↦ weight n • nodeValue s x (s.child u hu n)

@[simp] theorem row_leaf (x : s.Ambient α Z) (u : s.Leaf α) (n : ℕ) :
    row s x u.val n = x u := by simp [row, u.property]

theorem row_positive (x : s.Ambient α Z) (u : s.Node α)
    (hu : (s.level u).val ≠ 0) (n : ℕ) :
    row s x u n = weight n • nodeValue s x (s.child u hu n) := by
  simp only [row, dif_neg hu]

theorem nodeValue_positive (x : s.Ambient α Z) (u : s.Node α)
    (hu : (s.level u).val ≠ 0) : nodeValue s x u = limUnder atTop (row s x u) := by
  rw [nodeValue_eq, valueStep, dif_neg hu]
  simp only [row, dif_neg hu]

/-- The node's row together with its recursively computed limit at infinity. -/
noncomputable def rowFunction (x : s.Ambient α Z) (u : s.Node α) : OnePoint ℕ → Z :=
  OnePoint.rec (nodeValue s x u) (row s x u)

@[simp] theorem rowFunction_nat (x : s.Ambient α Z) (u : s.Node α) (n : ℕ) :
    rowFunction s x u n = row s x u n := rfl

@[simp] theorem rowFunction_infty (x : s.Ambient α Z) (u : s.Node α) :
    rowFunction s x u ∞ = nodeValue s x u := rfl

/-- All nodes, including leaves, through the specified rank. -/
abbrev LevelNode (γ : Ordinal) := {u : s.Node α // (s.level u).val ≤ γ}

/-- The literal crossing coordinates r(v[k]) < gamma < r(v). -/
abbrev Crossing (γ : Ordinal) :=
  {p : s.Node α × ℕ //
    (s.childLevel (s.level p.1) p.2).val < γ ∧ γ < (s.level p.1).val}

/-- A crossing parent is necessarily a nonleaf. -/
theorem crossing_parent_positive {γ : Ordinal} (p : Crossing s (α := α) γ) :
    (s.level p.val.1).val ≠ 0 := ne_of_gt (zero_le.trans_lt p.property.2)

/-- The weighted child value at an actual crossing coordinate. -/
noncomputable def crossingValue {γ : Ordinal} (x : s.Ambient α Z)
    (p : Crossing s (α := α) γ) : Z :=
  weight p.val.2 • nodeValue s x
    (s.child p.val.1 (crossing_parent_positive s p) p.val.2)

/-- The first global c0 condition, with continuous convergent rows as its values. -/
def RowCondition (γ : Ordinal) (x : s.Ambient α Z) : Prop :=
  ∃ f : DiscreteC0 (LevelNode s (α := α) γ) C(OnePoint ℕ, Z),
    ∀ u t, f u t = rowFunction s x u.val t

/-- The second, independently retained global c0 condition. -/
def CrossingCondition (γ : Ordinal) (x : s.Ambient α Z) : Prop :=
  HasC0Representative (crossingValue s (γ := γ) x)

/-- The rank-zero c0 condition and the two printed positive-stage conditions. -/
def CurrentCondition (γ : Ordinal) (x : s.Ambient α Z) : Prop :=
  if γ = 0 then HasC0Representative x else RowCondition s γ x ∧ CrossingCondition s γ x

/-- The actual recursively defined carrier, retaining every earlier-stage condition. -/
def treeCarrier (γ : Ordinal) : Set (s.Ambient α Z) :=
  {x | ∀ δ ≤ γ, CurrentCondition s δ x}

/-- The literal intersection of all strictly earlier carriers. -/
def beforeCarrier (γ : Ordinal) : Set (s.Ambient α Z) :=
  {x | ∀ δ < γ, x ∈ treeCarrier s δ}

/-- The manuscript's X_gamma, as an actual subtype of leaf assignments. -/
abbrev treeSpace (γ : Ordinal) := {x : s.Ambient α Z // x ∈ treeCarrier s γ}

/-- The manuscript's X_<gamma, on the same ambient leaf-coordinate space. -/
abbrev beforeSpace (γ : Ordinal) := {x : s.Ambient α Z // x ∈ beforeCarrier s γ}

theorem mem_treeCarrier_zero (x : s.Ambient α Z) :
    x ∈ treeCarrier s 0 ↔ HasC0Representative x := by
  constructor
  · intro h
    simpa [CurrentCondition] using h 0 le_rfl
  · intro h δ hδ
    have : δ = 0 := le_antisymm hδ zero_le
    subst δ
    simpa [CurrentCondition] using h

/-- This is the printed recursive definition, including every limit stage. -/
theorem mem_treeCarrier_iff (γ : Ordinal) (x : s.Ambient α Z) :
    x ∈ treeCarrier s γ ↔ x ∈ beforeCarrier s γ ∧ CurrentCondition s γ x := by
  constructor
  · intro h
    exact ⟨fun δ hδ ξ hξ ↦ h ξ (hξ.trans hδ.le), h γ le_rfl⟩
  · rintro ⟨h, hγ⟩ δ hδ
    rcases hδ.eq_or_lt with rfl | hlt
    · exact hγ
    · exact h δ hlt δ le_rfl

theorem treeCarrier_antitone : Antitone (treeCarrier s (Z := Z) (α := α)) := by
  intro γ δ h x hx ξ hξ
  exact hx ξ (hξ.trans h)

/-- Membership supplies an actual c0 leaf vector, not an added parameter. -/
noncomputable def leafRepresentative {γ : Ordinal} (x : treeSpace s (Z := Z) (α := α) γ) :
    DiscreteC0 (s.Leaf α) Z :=
  c0Representative (f := x.val) (by simpa [CurrentCondition] using x.property 0 zero_le)

/-- The actual first c0 coordinate at a positive stage. -/
noncomputable def rowRepresentative {γ : Ordinal} (hγ : γ ≠ 0)
    (x : treeSpace s (Z := Z) (α := α) γ) :
    DiscreteC0 (LevelNode s (α := α) γ) C(OnePoint ℕ, Z) :=
  ((show RowCondition s γ x.val ∧ CrossingCondition s γ x.val from
    by simpa [CurrentCondition, hγ] using x.property γ le_rfl).1).choose

theorem rowRepresentative_apply {γ : Ordinal} (hγ : γ ≠ 0)
    (x : treeSpace s (Z := Z) (α := α) γ) (u : LevelNode s (α := α) γ) (t : OnePoint ℕ) :
    rowRepresentative s hγ x u t = rowFunction s x.val u.val t :=
  ((show RowCondition s γ x.val ∧ CrossingCondition s γ x.val from
    by simpa [CurrentCondition, hγ] using x.property γ le_rfl).1).choose_spec u t

/-- The actual second c0 coordinate at a positive stage. -/
noncomputable def crossingRepresentative {γ : Ordinal} (hγ : γ ≠ 0)
    (x : treeSpace s (Z := Z) (α := α) γ) : DiscreteC0 (Crossing s (α := α) γ) Z :=
  c0Representative ((show RowCondition s γ x.val ∧ CrossingCondition s γ x.val from
    by simpa [CurrentCondition, hγ] using x.property γ le_rfl).2)

/-- Exactly the printed norm formula; norm axioms remain a separate obligation. -/
noncomputable def prescribedNorm {γ : Ordinal} (x : treeSpace s (Z := Z) (α := α) γ) : ℝ :=
  if hγ : γ = 0 then ‖leafRepresentative s x‖
  else max ‖rowRepresentative s hγ x‖ ‖crossingRepresentative s hγ x‖

theorem prescribedNorm_nonneg {γ : Ordinal} (x : treeSpace s (Z := Z) (α := α) γ) :
    0 ≤ prescribedNorm s x := by
  unfold prescribedNorm
  split_ifs
  · exact norm_nonneg _
  · exact le_trans (norm_nonneg _) (le_max_left _ _)

/-- The topology induced by the two actual c0 coordinates with their sup norms. -/
@[instance_reducible] noncomputable def treeTopology (γ : Ordinal) :
    TopologicalSpace (treeSpace s (Z := Z) (α := α) γ) :=
  if hγ : γ = 0 then TopologicalSpace.induced (leafRepresentative s) inferInstance
  else TopologicalSpace.induced
    (fun x ↦ (rowRepresentative s hγ x, crossingRepresentative s hγ x)) inferInstance

/-- Inclusion in each earlier stage, defined on the literal intersection carrier. -/
def beforeInclusion {γ : Ordinal} (δ : {δ : Ordinal // δ < γ})
    (x : beforeSpace s (Z := Z) (α := α) γ) : treeSpace s (Z := Z) (α := α) δ.val :=
  ⟨x.val, x.property δ.val δ.property⟩

/-- The exact projective topology of the earlier-stage coordinate maps. -/
@[instance_reducible] noncomputable def beforeTopology (γ : Ordinal) :
    TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ) :=
  ⨅ δ : {δ : Ordinal // δ < γ},
    TopologicalSpace.induced (beforeInclusion s δ) (treeTopology s δ.val)

end Papers.ComplexityPolishSubgroups20261115.BanachTree
