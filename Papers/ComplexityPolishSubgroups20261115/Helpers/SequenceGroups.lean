module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.FractionalOrdinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Concrete ranked paths and node values for the recursive sequence groups

This is the first construction layer of manuscript lines2579–2675 and2698–2730.
Paths are written root first; reversing the path and its successive ranks gives the
paper's leaf-first tuple notation. The fixed cofinal sequences are definition data,
not a substitute for any group, topology or classification theorem.

Node values are computed by well-founded recursion from the actual leaf assignment.
Outside convergence carriers `limUnder` has its usual total default value; no property
of that default is asserted. Stage membership requires genuine convergence.

The initial uniform-row topology below is an actual topology, not an assumed field.
Its Polishness, group structure, exact length-basis correspondence and the tuple
encoding bridge are still obligations. This partial module does not satisfy the
`recursiveSequencePolishSubgroups` architecture gate.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Filter Topology
open scoped Ordinal ENNReal

/-- The manuscript's fixed predecessor/cofinal-sequence convention. -/
structure CofinalSystem where
  childLevel : CountableOrdinal → ℕ → CountableOrdinal
  childLevel_lt (α : CountableOrdinal) : α.val ≠ 0 → ∀ n, (childLevel α n).val < α.val
  child_succ (α : CountableOrdinal) (n : ℕ) : childLevel (CountableOrdinal.succ α) n = α
  increasing (α : CountableOrdinal) : Order.IsSuccLimit α.val → StrictMono (childLevel α)
  cofinal (α : CountableOrdinal) : Order.IsSuccLimit α.val →
    ∀ β : Ordinal, β < α.val → ∃ n, β ≤ (childLevel α n).val

namespace CofinalSystem

variable (s : CofinalSystem)

/-- The rank reached by following a finite root-first path. -/
def pathLevel : CountableOrdinal → List ℕ → CountableOrdinal
  | α, [] => α
  | α, n :: p => pathLevel (s.childLevel α n) p

/-- A path is valid precisely when it never descends below a level-zero leaf. -/
def Valid : CountableOrdinal → List ℕ → Prop
  | _, [] => True
  | α, n :: p => α.val ≠ 0 ∧ Valid (s.childLevel α n) p

@[simp] theorem pathLevel_nil (α : CountableOrdinal) : s.pathLevel α [] = α := rfl

@[simp] theorem pathLevel_cons (α : CountableOrdinal) (n : ℕ) (p : List ℕ) :
    s.pathLevel α (n :: p) = s.pathLevel (s.childLevel α n) p := rfl

theorem pathLevel_append (α : CountableOrdinal) (p q : List ℕ) :
    s.pathLevel α (p ++ q) = s.pathLevel (s.pathLevel α p) q := by
  induction p generalizing α with
  | nil => rfl
  | cons n p ih => exact ih (s.childLevel α n)

theorem valid_append (α : CountableOrdinal) (p q : List ℕ) :
    s.Valid α (p ++ q) ↔ s.Valid α p ∧ s.Valid (s.pathLevel α p) q := by
  induction p generalizing α with
  | nil => simp [Valid, pathLevel]
  | cons n p ih => simp only [List.cons_append, Valid, pathLevel, ih, and_assoc]

/-- The actual countable node set of the rooted ordinal tree. -/
abbrev Node (α : CountableOrdinal) := {p : List ℕ // s.Valid α p}

/-- The rank of an actual node. -/
def level {α : CountableOrdinal} (u : s.Node α) : CountableOrdinal := s.pathLevel α u.val

/-- The empty path is the root. -/
def root (α : CountableOrdinal) : s.Node α := ⟨[], trivial⟩

@[simp] theorem level_root (α : CountableOrdinal) : s.level (s.root α) = α := rfl

/-- Append a child index to a positive-rank node. -/
def child {α : CountableOrdinal} (u : s.Node α) (hu : (s.level u).val ≠ 0)
    (n : ℕ) : s.Node α :=
  ⟨u.val ++ [n], (s.valid_append α u.val [n]).2 ⟨u.property, hu, trivial⟩⟩

@[simp] theorem level_child {α : CountableOrdinal} (u : s.Node α)
    (hu : (s.level u).val ≠ 0) (n : ℕ) :
    s.level (s.child u hu n) = s.childLevel (s.level u) n := by
  exact s.pathLevel_append α u.val [n]

theorem child_lt {α : CountableOrdinal} (u : s.Node α)
    (hu : (s.level u).val ≠ 0) (n : ℕ) :
    (s.level (s.child u hu n)).val < (s.level u).val := by
  rw [s.level_child]
  exact s.childLevel_lt (s.level u) hu n

/-- Strict rank descent makes recursive node evaluation well founded. -/
theorem node_wellFounded (α : CountableOrdinal) :
    WellFounded (fun u v : s.Node α ↦ (s.level u).val < (s.level v).val) :=
  InvImage.wf (fun u : s.Node α ↦ (s.level u).val) Ordinal.lt_wf

/-- Leaves are precisely the nodes of level zero. -/
abbrev Leaf (α : CountableOrdinal) := {u : s.Node α // (s.level u).val = 0}

/-- The ambient space consists of unrestricted assignments at actual leaves. -/
abbrev Ambient (α : CountableOrdinal) (G : Type*) := s.Leaf α → G

/-- The successive child ranks, in root-first order and excluding the root. -/
def pathRanks : CountableOrdinal → List ℕ → List CountableOrdinal
  | _, [] => []
  | α, n :: p => s.childLevel α n :: pathRanks (s.childLevel α n) p

/-- The source's leaf-first tuple recursion, recorded without changing its indices. -/
inductive TupleAt : CountableOrdinal → CountableOrdinal → List ℕ →
    List CountableOrdinal → Prop
  | root (α : CountableOrdinal) : TupleAt α α [] []
  | extend {α γ : CountableOrdinal} (hα : α.val ≠ 0) (n : ℕ)
      {ns : List ℕ} {bs : List CountableOrdinal}
      (h : TupleAt (s.childLevel α n) γ ns bs) :
      TupleAt α γ (ns ++ [n]) (bs ++ [s.childLevel α n])

theorem tupleAt_of_path (α : CountableOrdinal) (p : List ℕ) (hp : s.Valid α p) :
    s.TupleAt α (s.pathLevel α p) p.reverse (s.pathRanks α p).reverse := by
  induction p generalizing α with
  | nil => exact .root α
  | cons n p ih =>
    simpa only [pathLevel, pathRanks, List.reverse_cons] using
      (TupleAt.extend hp.1 n (ih (s.childLevel α n) hp.2))

theorem exists_path_of_tupleAt {α γ : CountableOrdinal} {ns : List ℕ}
    {bs : List CountableOrdinal} (h : s.TupleAt α γ ns bs) :
    ∃ p : List ℕ, s.Valid α p ∧ s.pathLevel α p = γ ∧
      p.reverse = ns ∧ (s.pathRanks α p).reverse = bs := by
  induction h with
  | root α => exact ⟨[], trivial, rfl, rfl, rfl⟩
  | extend hα n h ih =>
    obtain ⟨p, hp, hr, hn, hb⟩ := ih
    refine ⟨n :: p, ⟨hα, hp⟩, hr, ?_, ?_⟩
    · simp only [List.reverse_cons, hn]
    · simp only [pathRanks, List.reverse_cons, hb]

theorem tupleAt_iff_path {α γ : CountableOrdinal} {ns : List ℕ}
    {bs : List CountableOrdinal} :
    s.TupleAt α γ ns bs ↔ ∃ p : List ℕ, s.Valid α p ∧ s.pathLevel α p = γ ∧
      p.reverse = ns ∧ (s.pathRanks α p).reverse = bs := by
  constructor
  · exact s.exists_path_of_tupleAt
  · rintro ⟨p, hp, rfl, rfl, rfl⟩
    exact s.tupleAt_of_path _ p hp

theorem tupleAt_lengths {α γ : CountableOrdinal} {ns : List ℕ}
    {bs : List CountableOrdinal} (h : s.TupleAt α γ ns bs) : ns.length = bs.length := by
  induction h with
  | root => rfl
  | extend _ _ _ ih =>
    simpa only [List.length_append, List.length_singleton] using congrArg (fun n ↦ n + 1) ih

/-- Source tuple indices and concrete finite ranked paths define exactly the same layer. -/
theorem mem_source_layer_iff (α γ : CountableOrdinal) (p : List ℕ) :
    s.Valid α p ∧ s.pathLevel α p = γ ↔
      s.TupleAt α γ p.reverse (s.pathRanks α p).reverse := by
  constructor
  · rintro ⟨hp, rfl⟩
    exact s.tupleAt_of_path α p hp
  · intro h
    obtain ⟨q, hq, hr, heq, _⟩ := s.exists_path_of_tupleAt h
    have hqp : q = p := List.reverse_injective heq
    exact hqp ▸ ⟨hq, hr⟩

instance nodeCountable (α : CountableOrdinal) : Countable (s.Node α) := inferInstance

instance leafCountable (α : CountableOrdinal) : Countable (s.Leaf α) := inferInstance
section Values

variable {G : Type*} [Group G] [TopologicalSpace G] {α : CountableOrdinal}

/-- One recursive evaluation step, with only strictly lower node values available. -/
noncomputable def valueStep (x : s.Ambient α G) (u : s.Node α)
    (v : ∀ w : s.Node α, (s.level w).val < (s.level u).val → G) : G :=
  if hu : (s.level u).val = 0 then x ⟨u, hu⟩
  else Filter.limUnder atTop (fun n ↦ v (s.child u hu n) (s.child_lt u hu n))

/-- The actual recursively computed value of a leaf assignment at any node. -/
noncomputable def nodeValue (x : s.Ambient α G) : s.Node α → G :=
  (s.node_wellFounded α).fix (s.valueStep x)

theorem nodeValue_eq (x : s.Ambient α G) (u : s.Node α) :
    s.nodeValue x u = s.valueStep x u (fun w _ ↦ s.nodeValue x w) :=
  (s.node_wellFounded α).fix_eq (s.valueStep x) u

@[simp] theorem nodeValue_leaf (x : s.Ambient α G) (u : s.Leaf α) :
    s.nodeValue x u.val = x u := by
  rw [s.nodeValue_eq, valueStep, dif_pos u.property]

/-- A positive node's child sequence, before taking its limit. -/
noncomputable def row (x : s.Ambient α G) (u : s.Node α)
    (hu : (s.level u).val ≠ 0) : ℕ → G :=
  fun n ↦ s.nodeValue x (s.child u hu n)

theorem nodeValue_positive (x : s.Ambient α G) (u : s.Node α)
    (hu : (s.level u).val ≠ 0) :
    s.nodeValue x u = Filter.limUnder atTop (s.row x u hu) := by
  rw [s.nodeValue_eq, valueStep, dif_neg hu]
  rfl

/-- Genuine convergence at a specified positive node. -/
def RowConverges (x : s.Ambient α G) (u : s.Node α)
    (hu : (s.level u).val ≠ 0) : Prop :=
  ∃ g : G, Tendsto (s.row x u hu) atTop (𝓝 g)

/-- The actual stage carrier: all rows through the given rank converge. -/
def stageCarrier (γ : Ordinal) : Set (s.Ambient α G) :=
  {x | ∀ u : s.Node α, ∀ hu : (s.level u).val ≠ 0,
    (s.level u).val ≤ γ → s.RowConverges x u hu}

/-- The actual pre-stage carrier: convergence at every strictly lower rank. -/
def beforeCarrier (γ : Ordinal) : Set (s.Ambient α G) :=
  {x | ∀ u : s.Node α, ∀ hu : (s.level u).val ≠ 0,
    (s.level u).val < γ → s.RowConverges x u hu}

@[simp] theorem stageCarrier_zero : s.stageCarrier (G := G) (α := α) 0 = Set.univ := by
  ext x
  simp only [stageCarrier, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro u hu hle
  exact (hu (le_antisymm hle zero_le)).elim

theorem stageCarrier_antitone : Antitone (s.stageCarrier (G := G) (α := α)) := by
  intro γ δ h x hx u hu hγ
  exact hx u hu (hγ.trans h)

theorem stageCarrier_subset_before (γ : Ordinal) :
    s.stageCarrier (G := G) (α := α) γ ⊆ s.beforeCarrier γ := by
  intro x hx u hu h
  exact hx u hu h.le

theorem mem_beforeCarrier_iff (x : s.Ambient α G) (γ : Ordinal) :
    x ∈ s.beforeCarrier γ ↔ ∀ δ < γ, x ∈ s.stageCarrier δ := by
  constructor
  · intro hx δ hδ u hu h
    exact hx u hu (h.trans_lt hδ)
  · intro hx u hu h
    exact hx (s.level u).val h u hu le_rfl

theorem mem_stageCarrier_iff (x : s.Ambient α G) (γ : Ordinal) :
    x ∈ s.stageCarrier γ ↔ x ∈ s.beforeCarrier γ ∧
      ∀ u : s.Node α, ∀ hu : (s.level u).val ≠ 0,
        (s.level u).val = γ → s.RowConverges x u hu := by
  constructor
  · intro hx
    exact ⟨s.stageCarrier_subset_before γ hx, fun u hu h ↦ hx u hu h.le⟩
  · rintro ⟨hx, hrow⟩ u hu h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact hx u hu hlt
    · exact hrow u hu heq

theorem row_tendsto_nodeValue (x : s.Ambient α G) (u : s.Node α)
    (hu : (s.level u).val ≠ 0) (hx : s.RowConverges x u hu) :
    Tendsto (s.row x u hu) atTop (𝓝 (s.nodeValue x u)) := by
  rw [s.nodeValue_positive x u hu]
  exact tendsto_nhds_limUnder hx

end Values

section Algebra

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] {α : CountableOrdinal} {γ : Ordinal}

omit [IsTopologicalGroup G] in
theorem nodeValue_one (u : s.Node α) : s.nodeValue (1 : s.Ambient α G) u = 1 := by
  induction u using (s.node_wellFounded α).induction with
  | h u ih =>
    by_cases hu : (s.level u).val = 0
    · rw [s.nodeValue_eq, valueStep, dif_pos hu]
      rfl
    · rw [s.nodeValue_positive _ u hu]
      have hrow : s.row (1 : s.Ambient α G) u hu = fun _ ↦ 1 :=
        funext fun n ↦ ih (s.child u hu n) (s.child_lt u hu n)
      rw [hrow]
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : G)) atTop (𝓝 1)).limUnder_eq

theorem nodeValue_mul_of_mem_stage (x y : s.Ambient α G)
    (hx : x ∈ s.stageCarrier γ) (hy : y ∈ s.stageCarrier γ) (u : s.Node α)
    (hu : (s.level u).val ≤ γ) :
    s.nodeValue (x * y) u = s.nodeValue x u * s.nodeValue y u := by
  induction u using (s.node_wellFounded α).induction with
  | h u ih =>
    by_cases hzero : (s.level u).val = 0
    · rw [s.nodeValue_eq, valueStep, dif_pos hzero,
        s.nodeValue_eq x, valueStep, dif_pos hzero,
        s.nodeValue_eq y, valueStep, dif_pos hzero]
      rfl
    · rw [s.nodeValue_positive _ u hzero]
      have hrow : s.row (x * y) u hzero = fun n ↦
          s.row x u hzero n * s.row y u hzero n := by
        funext n
        exact ih (s.child u hzero n) (s.child_lt u hzero n)
          ((s.child_lt u hzero n).le.trans hu)
      rw [hrow]
      exact ((s.row_tendsto_nodeValue x u hzero (hx u hzero hu)).mul
        (s.row_tendsto_nodeValue y u hzero (hy u hzero hu))).limUnder_eq

theorem nodeValue_inv_of_mem_stage (x : s.Ambient α G)
    (hx : x ∈ s.stageCarrier γ) (u : s.Node α) (hu : (s.level u).val ≤ γ) :
    s.nodeValue x⁻¹ u = (s.nodeValue x u)⁻¹ := by
  induction u using (s.node_wellFounded α).induction with
  | h u ih =>
    by_cases hzero : (s.level u).val = 0
    · rw [s.nodeValue_eq, valueStep, dif_pos hzero,
        s.nodeValue_eq x, valueStep, dif_pos hzero]
      rfl
    · rw [s.nodeValue_positive _ u hzero]
      have hrow : s.row x⁻¹ u hzero = fun n ↦ (s.row x u hzero n)⁻¹ := by
        funext n
        exact ih (s.child u hzero n) (s.child_lt u hzero n)
          ((s.child_lt u hzero n).le.trans hu)
      rw [hrow]
      exact (s.row_tendsto_nodeValue x u hzero (hx u hzero hu)).inv.limUnder_eq

/-- Stage carriers are actual subgroups, proved from convergence of child rows. -/
noncomputable def stageSubgroup (γ : Ordinal) : Subgroup (s.Ambient α G) where
  carrier := s.stageCarrier γ
  one_mem' := by
    intro u hu _
    refine ⟨1, ?_⟩
    have hrow : s.row (1 : s.Ambient α G) u hu = fun _ ↦ 1 :=
      funext fun n ↦ s.nodeValue_one (s.child u hu n)
    rw [hrow]
    exact tendsto_const_nhds
  mul_mem' := by
    intro x y hx hy u hu hγ
    refine ⟨s.nodeValue x u * s.nodeValue y u, ?_⟩
    have hrow : s.row (x * y) u hu = fun n ↦ s.row x u hu n * s.row y u hu n := by
      funext n
      exact s.nodeValue_mul_of_mem_stage x y hx hy (s.child u hu n)
        ((s.child_lt u hu n).le.trans hγ)
    rw [hrow]
    exact (s.row_tendsto_nodeValue x u hu (hx u hu hγ)).mul
      (s.row_tendsto_nodeValue y u hu (hy u hu hγ))
  inv_mem' := by
    intro x hx u hu hγ
    refine ⟨(s.nodeValue x u)⁻¹, ?_⟩
    have hrow : s.row x⁻¹ u hu = fun n ↦ (s.row x u hu n)⁻¹ := by
      funext n
      exact s.nodeValue_inv_of_mem_stage x hx (s.child u hu n)
        ((s.child_lt u hu n).le.trans hγ)
    rw [hrow]
    exact (s.row_tendsto_nodeValue x u hu (hx u hu hγ)).inv

@[simp] theorem mem_stageSubgroup (x : s.Ambient α G) (γ : Ordinal) :
    x ∈ s.stageSubgroup γ ↔ x ∈ s.stageCarrier γ := Iff.rfl

/-- The pre-stage is the literal intersection of all earlier subgroups. -/
noncomputable def beforeSubgroup (γ : Ordinal) : Subgroup (s.Ambient α G) :=
  ⨅ δ : Ordinal, ⨅ (_ : δ < γ), s.stageSubgroup δ

@[simp] theorem mem_beforeSubgroup (x : s.Ambient α G) (γ : Ordinal) :
    x ∈ s.beforeSubgroup γ ↔ x ∈ s.beforeCarrier γ := by
  simp only [beforeSubgroup, Subgroup.mem_iInf, mem_stageSubgroup]
  exact (s.mem_beforeCarrier_iff x γ).symm

end Algebra
section RootConditions

variable {G : Type*} [Group G] [TopologicalSpace G] {α : CountableOrdinal}

/-- The actual root row, defined for the positive heights used by S and D. -/
noncomputable def rootRow (x : s.Ambient α G) (hα : α.val ≠ 0) : ℕ → G :=
  s.row x (s.root α) hα

/-- The literal summable-root-row carrier S_alpha. The length sum is extended-real,
so nonsummability is not confused with the total real-tsum default value zero. -/
def summableCarrier (L : G → ℝ≥0∞) (hα : α.val ≠ 0) : Set (s.Ambient α G) :=
  {x | x ∈ s.stageCarrier α.val ∧ (∑' n : ℕ, L (s.rootRow x hα n)) < ⊤}

/-- The literal vanishing bounded-variation root-row carrier D_alpha. -/
def variationCarrier (L : G → ℝ≥0∞) (hα : α.val ≠ 0) : Set (s.Ambient α G) :=
  {x | x ∈ s.stageCarrier α.val ∧
    Tendsto (s.rootRow x hα) atTop (𝓝 1) ∧
    (∑' n : ℕ, L ((s.rootRow x hα (n + 1))⁻¹ * s.rootRow x hα n)) < ⊤}

theorem summableCarrier_subset_stage (L : G → ℝ≥0∞) (hα : α.val ≠ 0) :
    s.summableCarrier L hα ⊆ s.stageCarrier α.val := fun _ hx ↦ hx.1

theorem variationCarrier_subset_stage (L : G → ℝ≥0∞) (hα : α.val ≠ 0) :
    s.variationCarrier L hα ⊆ s.stageCarrier α.val := fun _ hx ↦ hx.1

end RootConditions
section InitialTopology

variable {G : Type*} [Group G] [UniformSpace G] {α : CountableOrdinal}

/-- The literal projective topology: pointwise leaf values and uniform child rows.
No Polishness or completeness conclusion is included in this definition. -/
@[instance_reducible]
noncomputable def stageTopology (γ : Ordinal) :
    TopologicalSpace {x : s.Ambient α G // x ∈ s.stageCarrier γ} :=
  (⨅ z : s.Leaf α, TopologicalSpace.induced (fun x ↦ x.val z) inferInstance) ⊓
    ⨅ u : {u : s.Node α // (s.level u).val ≠ 0 ∧ (s.level u).val ≤ γ},
      TopologicalSpace.induced
        (fun x ↦ UniformFun.ofFun (s.row x.val u.val u.property.1)) inferInstance

end InitialTopology

end CofinalSystem
end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
