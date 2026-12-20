module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeSeparability
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforeModel

/-!
# A concrete closed projective coordinate model of the weighted before space

The zero stage is the actual c0 leaf factor; every positive lower stage is its
actual closed two-c0 model. The shared leaf equations are proved closed/linear.
Exact inverse, projective-topology transfer and Frechet packaging remain separate
obligations. No completeness or compatibility conclusion is a caller premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set TopologicalSpace
open scoped Ordinal OnePoint ZeroAtInfty
open SequenceGroups

/-- All positive lower ranks, a subtype of the already countable full ordinal interval. -/
abbrev PositiveLowerRank (γ : CountableOrdinal) :=
  {δ : CofinalSystem.LowerRank γ // δ.val ≠ 0}

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

/-- The actual rank-zero factor and every actual positive lower coordinate model. -/
abbrev BeforeCoordinates (γ : CountableOrdinal) :=
  DiscreteC0 (s.Leaf α) Z ×
    ((δ : PositiveLowerRank γ) → compatibleSubmodule s (Z := Z) (α := α) δ.val.val)

/-- Literal equality of all leaf coordinates, rather than an assumed range condition. -/
def BeforeCompatible {γ : CountableOrdinal}
    (z : BeforeCoordinates s (Z := Z) (α := α) γ) : Prop :=
  ∀ δ : PositiveLowerRank γ, ∀ u : s.Leaf α,
    modelLeafLinear s δ.val.val (z.2 δ).val u = z.1 u

/-- Node-row evaluation makes every modeled leaf coordinate continuous. -/
theorem continuous_modelLeaf_at (δ : Ordinal) (u : s.Leaf α) :
    Continuous (fun z : compatibleSubmodule s (Z := Z) (α := α) δ ↦
      modelLeafLinear s δ z.val u) := by
  change Continuous (fun z : compatibleSubmodule s (Z := Z) (α := α) δ ↦
    z.val.1 ⟨u.val, by simpa only [u.property] using (zero_le : (0 : Ordinal) ≤ δ)⟩ ∞)
  exact (continuous_modelRow s _ ∞).comp continuous_subtype_val

/-- The concrete common-leaf equations form a real linear subspace. -/
def beforeCompatibleSubmodule (γ : CountableOrdinal) :
    Submodule ℝ (BeforeCoordinates s (Z := Z) (α := α) γ) where
  carrier := {z | BeforeCompatible s z}
  zero_mem' := by intro δ u; rfl
  add_mem' := by
    intro z w hz hw δ u
    change modelLeafLinear s δ.val.val ((z.2 δ).val + (w.2 δ).val) u = z.1 u + w.1 u
    rw [(modelLeafLinear s δ.val.val).map_add]
    exact congrArg₂ (· + ·) (hz δ u) (hw δ u)
  smul_mem' := by
    intro c z hz δ u
    change modelLeafLinear s δ.val.val (c • (z.2 δ).val) u = c • z.1 u
    rw [(modelLeafLinear s δ.val.val).map_smul]
    exact congrArg (c • ·) (hz δ u)

/-- Closedness is proved in the actual product of norm-uniform topologies. -/
theorem isClosed_beforeCompatible (γ : CountableOrdinal) :
    IsClosed {z : BeforeCoordinates s (Z := Z) (α := α) γ | BeforeCompatible s z} := by
  simp only [BeforeCompatible, Set.ofPred_forall]
  refine isClosed_iInter fun δ ↦ isClosed_iInter fun u ↦ ?_
  exact isClosed_eq
    ((continuous_modelLeaf_at s δ.val.val u).comp
      ((continuous_apply δ).comp continuous_snd))
    ((continuous_discreteC0_eval u).comp continuous_fst)

/-- Completeness uses the inherited closed-subspace product uniformity. -/
instance beforeCompatibleComplete [CompleteSpace Z] (γ : CountableOrdinal) :
    CompleteSpace (beforeCompatibleSubmodule s (Z := Z) (α := α) γ) := by
  change CompleteSpace {z : BeforeCoordinates s (Z := Z) (α := α) γ // BeforeCompatible s z}
  exact (isClosed_beforeCompatible s γ).completeSpace_coe

/-- Actual countable-product second countability gives subspace separability. -/
noncomputable instance beforeCompatibleSeparable [SeparableSpace Z] (γ : CountableOrdinal) :
    SeparableSpace (beforeCompatibleSubmodule s (Z := Z) (α := α) γ) := by
  have : Countable (PositiveLowerRank γ) := inferInstance
  have hParent : SecondCountableTopology
      (BeforeCoordinates s (Z := Z) (α := α) γ) := inferInstance
  change SeparableSpace
    {z : BeforeCoordinates s (Z := Z) (α := α) γ // BeforeCompatible s z}
  have hSubtype : SecondCountableTopology
      {z : BeforeCoordinates s (Z := Z) (α := α) γ // BeforeCompatible s z} :=
    @TopologicalSpace.Subtype.secondCountableTopology
      (BeforeCoordinates s (Z := Z) (α := α) γ) inferInstance
      {z | BeforeCompatible s z} hParent
  exact @SecondCountableTopology.to_separableSpace _ _ hSubtype

/-- The actual linear leaf map from the closed projective coordinate model. -/
def beforeLeafLinear (γ : CountableOrdinal) :
    beforeCompatibleSubmodule s (Z := Z) (α := α) γ →ₗ[ℝ] s.Ambient α Z where
  toFun z := z.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The forward image satisfies every literal lower-stage condition. -/
theorem beforeLeaf_mem_beforeCarrier {γ : CountableOrdinal}
    (z : beforeCompatibleSubmodule s (Z := Z) (α := α) γ) :
    beforeLeafLinear s γ z ∈ beforeCarrier s γ.val := by
  intro δ hδ
  by_cases hzero : δ = 0
  · subst δ
    apply (mem_treeCarrier_zero s _).2
    exact ⟨z.val.1, fun _ ↦ rfl⟩
  · let d : PositiveLowerRank γ := ⟨⟨δ, hδ⟩, hzero⟩
    have heq : modelLeafLinear s δ (z.val.2 d).val = beforeLeafLinear s γ z := by
      funext u
      exact z.property d u
    rw [← heq]
    exact modelLeaf_mem_treeCarrier s (z.val.2 d)

end Papers.ComplexityPolishSubgroups20261115.BanachTree
