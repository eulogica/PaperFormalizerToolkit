module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRangeHomeomorph
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeBeforeFrechet
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeDensityBalls

/-!
# Literal weighted-tree stages as intrinsic Polish subgroups

All ranges are in the actual zero-stage Banach space. The range homeomorphisms
are the leaf-vector inclusions and transport the given source topologies.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

noncomputable section

open Set Function Topology TopologicalSpace
open SequenceGroups

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α γ : CountableOrdinal}

/-- The literal stage carrier with the prescribed norm instances. -/
def NormedTreeStage (δ : Ordinal) := treeSpace s (Z := Z) (α := α) δ

instance (δ : Ordinal) : NormedAddCommGroup (NormedTreeStage s (Z := Z) (α := α) δ) :=
  allStageNormedAddCommGroup s δ

instance [CompleteSpace Z] (δ : Ordinal) :
    CompleteSpace (NormedTreeStage s (Z := Z) (α := α) δ) :=
  allStage_complete s δ

instance [SeparableSpace Z] (δ : Ordinal) :
    SeparableSpace (NormedTreeStage s (Z := Z) (α := α) δ) :=
  allStage_separable s δ

instance [CompleteSpace Z] [SeparableSpace Z] (δ : Ordinal) :
    PolishSpace (Multiplicative (NormedTreeStage s (Z := Z) (α := α) δ)) :=
  inferInstanceAs (PolishSpace (NormedTreeStage s (Z := Z) (α := α) δ))

/-- The common ambient group is the additive group of the actual zero stage. -/
abbrev TreeAmbient := Multiplicative (NormedTreeStage s (Z := Z) (α := α) 0)

/-- The homomorphism of an actual normed stage into the zero stage. -/
noncomputable def treeZeroHom (δ : Ordinal) :
    Multiplicative (NormedTreeStage s (Z := Z) (α := α) δ) →*
      TreeAmbient s (Z := Z) (α := α) :=
  (show NormedTreeStage s (Z := Z) (α := α) δ →+ NormedTreeStage s (Z := Z) (α := α) 0 from
    { toFun := treeInclusion s zero_le
      map_zero' := by
        apply Subtype.ext
        exact (allStage_zero_val s (Z := Z) (α := α) δ).trans
          (allStage_zero_val s (Z := Z) (α := α) 0).symm
      map_add' := fun x y ↦ by
        apply Subtype.ext
        exact (allStage_add_val s δ x y).trans
          (allStage_add_val s 0 (treeInclusion s zero_le x)
            (treeInclusion s zero_le y)).symm }).toMultiplicative

/-- The tree homomorphism leaves the underlying leaf vector unchanged. -/
theorem treeZeroHom_val (δ : Ordinal)
    (x : Multiplicative (NormedTreeStage s (Z := Z) (α := α) δ)) :
    (show treeSpace s 0 from Multiplicative.toAdd (treeZeroHom s δ x)).val =
      (show treeSpace s δ from Multiplicative.toAdd x).val := rfl

theorem normedTreeStage_topology (δ : Ordinal) :
    (inferInstance : TopologicalSpace (NormedTreeStage s (Z := Z) (α := α) δ)) =
      treeTopology s δ :=
  allStage_topology s δ

theorem continuous_treeZeroHom (δ : Ordinal) :
    Continuous (treeZeroHom s (Z := Z) (α := α) δ) := by
  change @Continuous (NormedTreeStage s (Z := Z) (α := α) δ)
    (NormedTreeStage s (Z := Z) (α := α) 0) inferInstance inferInstance (treeInclusion s zero_le)
  rw [normedTreeStage_topology, normedTreeStage_topology]
  exact continuous_treeInclusion s zero_le

theorem injective_treeZeroHom (δ : Ordinal) :
    Injective (treeZeroHom s (Z := Z) (α := α) δ) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun x : TreeAmbient s (Z := Z) (α := α) ↦
    (show treeSpace s 0 from Multiplicative.toAdd x).val) h)

section Before

variable (hγ : γ.val ≠ 0)

/-- The literal positive strict-before carrier with its projective topology instances. -/
def ProjectiveTreeStage (_ : γ.val ≠ 0) := beforeSpace s (Z := Z) (α := α) γ.val

instance : AddCommGroup (ProjectiveTreeStage s (Z := Z) (α := α) hγ) :=
  beforeAddCommGroup s hγ

instance : TopologicalSpace (ProjectiveTreeStage s (Z := Z) (α := α) hγ) :=
  beforeTopology s γ.val

instance : IsTopologicalAddGroup (ProjectiveTreeStage s (Z := Z) (α := α) hγ) :=
  before_topologicalAddGroup s hγ

instance [CompleteSpace Z] [SeparableSpace Z] :
    PolishSpace (ProjectiveTreeStage s (Z := Z) (α := α) hγ) :=
  beforeTopology_polish s hγ

instance [CompleteSpace Z] [SeparableSpace Z] :
    PolishSpace (Multiplicative (ProjectiveTreeStage s (Z := Z) (α := α) hγ)) :=
  inferInstanceAs (PolishSpace (ProjectiveTreeStage s (Z := Z) (α := α) hγ))

/-- The homomorphism of the actual strict-before stage into the zero stage. -/
noncomputable def beforeZeroHom :
    Multiplicative (ProjectiveTreeStage s (Z := Z) (α := α) hγ) →*
      TreeAmbient s (Z := Z) (α := α) :=
  (show ProjectiveTreeStage s (Z := Z) (α := α) hγ →+ NormedTreeStage s (Z := Z) (α := α) 0 from
    { toFun := beforeZeroStage s hγ
      map_zero' := by
        apply Subtype.ext
        exact (before_zero_val s hγ).trans (allStage_zero_val s 0).symm
      map_add' := fun x y ↦ by
        apply Subtype.ext
        exact (before_add_val s hγ x y).trans
          (allStage_add_val s 0 (beforeZeroStage s hγ x) (beforeZeroStage s hγ y)).symm
    }).toMultiplicative

/-- The strict-before homomorphism leaves the underlying leaf vector unchanged. -/
theorem beforeZeroHom_val
    (x : Multiplicative (ProjectiveTreeStage s (Z := Z) (α := α) hγ)) :
    (show treeSpace s 0 from Multiplicative.toAdd (beforeZeroHom s hγ x)).val =
      (show beforeSpace s γ.val from Multiplicative.toAdd x).val := rfl

theorem continuous_beforeZeroHom :
    Continuous (beforeZeroHom s (Z := Z) (α := α) hγ) := by
  change @Continuous (ProjectiveTreeStage s (Z := Z) (α := α) hγ)
    (NormedTreeStage s (Z := Z) (α := α) 0) (beforeTopology s γ.val) inferInstance
    (beforeZeroStage s hγ)
  rw [normedTreeStage_topology]
  exact continuous_beforeZeroStage s hγ

theorem injective_beforeZeroHom :
    Injective (beforeZeroHom s (Z := Z) (α := α) hγ) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun x : TreeAmbient s (Z := Z) (α := α) ↦
    (show treeSpace s 0 from Multiplicative.toAdd x).val) h)

variable [CompleteSpace Z] [SeparableSpace Z]

/-- A stage endowed with the intrinsic Polish topology of its prescribed norm. -/
noncomputable def treePolishStage (δ : Ordinal) : PolishSubgroup (TreeAmbient s (Z := Z) (α := α)) :=
  PolishSubgroup.ofContinuousInjectiveHom (treeZeroHom s δ)
    (continuous_treeZeroHom s δ) (injective_treeZeroHom s δ)

/-- A positive strict-before stage with its intrinsic projective topology. -/
noncomputable def treePolishBefore : PolishSubgroup (TreeAmbient s (Z := Z) (α := α)) :=
  PolishSubgroup.ofContinuousInjectiveHom (beforeZeroHom s hγ)
    (continuous_beforeZeroHom s hγ) (injective_beforeZeroHom s hγ)

@[simp]
theorem mem_treePolishStage (δ : Ordinal) (x : TreeAmbient s (Z := Z) (α := α)) :
    x ∈ (treePolishStage s δ).subgroup ↔
      (show treeSpace s 0 from Multiplicative.toAdd x).val ∈ treeCarrier s δ := by
  change (∃ y : Multiplicative (NormedTreeStage s (Z := Z) (α := α) δ),
    treeZeroHom s δ y = x) ↔ _
  constructor
  · rintro ⟨y, rfl⟩
    exact (show treeSpace s δ from Multiplicative.toAdd y).property
  · intro hx
    exact ⟨Multiplicative.ofAdd (show treeSpace s δ from ⟨_, hx⟩), Subtype.ext rfl⟩

@[simp]
theorem mem_treePolishBefore (x : TreeAmbient s (Z := Z) (α := α)) :
    x ∈ (treePolishBefore s hγ).subgroup ↔
      (show treeSpace s 0 from Multiplicative.toAdd x).val ∈ beforeCarrier s γ.val := by
  change (∃ y : Multiplicative (ProjectiveTreeStage s (Z := Z) (α := α) hγ),
    beforeZeroHom s hγ y = x) ↔ _
  constructor
  · rintro ⟨y, rfl⟩
    exact (show beforeSpace s γ.val from Multiplicative.toAdd y).property
  · intro hx
    exact ⟨Multiplicative.ofAdd (show beforeSpace s γ.val from ⟨_, hx⟩), Subtype.ext rfl⟩

/-- The intrinsic subgroup topology agrees with the independently specified norm topology. -/
noncomputable def treePolishStageHomeomorph (δ : Ordinal) :
    @Homeomorph (NormedTreeStage s (Z := Z) (α := α) δ)
      (treePolishStage s (Z := Z) (α := α) δ).subgroup
      inferInstance (treePolishStage s δ).topology :=
  PolishSubgroup.rangeHomeomorph (treeZeroHom s δ)
    (continuous_treeZeroHom s δ) (injective_treeZeroHom s δ)

/-- The intrinsic subgroup topology agrees with the specified strict-before topology. -/
noncomputable def treePolishBeforeHomeomorph :
    @Homeomorph (beforeSpace s (Z := Z) (α := α) γ.val)
      (treePolishBefore s (Z := Z) (α := α) hγ).subgroup
      (beforeTopology s γ.val) (treePolishBefore s hγ).topology :=
  PolishSubgroup.rangeHomeomorph (beforeZeroHom s hγ)
    (continuous_beforeZeroHom s hγ) (injective_beforeZeroHom s hγ)

@[simp]
theorem treePolishStageHomeomorph_val (δ : Ordinal)
    (x : treeSpace s (Z := Z) (α := α) δ) :
    (show treeSpace s 0 from Multiplicative.toAdd (treePolishStageHomeomorph s δ x).val).val =
      x.val :=
  congrArg (fun y : TreeAmbient s (Z := Z) (α := α) ↦
      (show treeSpace s 0 from Multiplicative.toAdd y).val)
    (PolishSubgroup.coe_rangeHomeomorph_apply _ _ _
      (Multiplicative.ofAdd (show NormedTreeStage s (Z := Z) (α := α) δ from x)))

@[simp]
theorem treePolishBeforeHomeomorph_val (x : beforeSpace s (Z := Z) (α := α) γ.val) :
    (show treeSpace s 0 from Multiplicative.toAdd (treePolishBeforeHomeomorph s hγ x).val).val =
      x.val :=
  congrArg (fun y : TreeAmbient s (Z := Z) (α := α) ↦
      (show treeSpace s 0 from Multiplicative.toAdd y).val)
    (PolishSubgroup.coe_rangeHomeomorph_apply _ _ _
      (Multiplicative.ofAdd (show ProjectiveTreeStage s (Z := Z) (α := α) hγ from x)))

end Before

end

end Papers.ComplexityPolishSubgroups20261115.BanachTree
