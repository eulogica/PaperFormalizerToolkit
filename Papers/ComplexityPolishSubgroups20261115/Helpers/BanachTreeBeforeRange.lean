module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeBeforeModel
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeNormMonotone

/-!
# The literal projective leaf range with its actual inverse

The zero c0 coordinate is extracted from the literal before carrier when gamma>0.
Every positive lower coordinate is the already constructed exact stage model.
Both inverse identities are proved from actual leaf evaluations. No range or
Frechet conclusion is assumed. Topology transfer remains a separate obligation.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set
open scoped Ordinal OnePoint ZeroAtInfty
open SequenceGroups

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α γ : CountableOrdinal}

/-- The actual zero-stage inclusion; gamma>0 is precisely the source projective case. -/
def beforeZeroStage (hγ : γ.val ≠ 0)
    (x : beforeSpace s (Z := Z) (α := α) γ.val) :
    treeSpace s (Z := Z) (α := α) 0 :=
  ⟨x.val, x.property 0 (lt_of_le_of_ne zero_le hγ.symm)⟩

/-- Construct all compatible lower coordinates from a literal intersection element. -/
noncomputable def beforeToCompatible (hγ : γ.val ≠ 0)
    (x : beforeSpace s (Z := Z) (α := α) γ.val) :
    beforeCompatibleSubmodule s (Z := Z) (α := α) γ := by
  refine ⟨(leafRepresentative s (beforeZeroStage s hγ x),
    fun δ ↦ treeToCompatible s δ.property
      ⟨x.val, x.property δ.val.val δ.val.property⟩), ?_⟩
  intro δ u
  exact (congrFun
    (modelLeaf_treeToCompatible s δ.property
      ⟨x.val, x.property δ.val.val δ.val.property⟩) u).trans
    (leafRepresentative_eval s (beforeZeroStage s hγ x) u).symm

/-- The concrete inverse preserves exactly the original leaf assignment. -/
theorem beforeLeaf_beforeToCompatible (hγ : γ.val ≠ 0)
    (x : beforeSpace s (Z := Z) (α := α) γ.val) :
    beforeLeafLinear s γ (beforeToCompatible s hγ x) = x.val := by
  funext u
  exact leafRepresentative_eval s (beforeZeroStage s hγ x) u

/-- The model contains no coordinates in addition to those determined by the leaves. -/
theorem beforeLeafLinear_injective (γ : CountableOrdinal) :
    Function.Injective (beforeLeafLinear s (Z := Z) (α := α) γ) := by
  intro z w h
  have hzero : z.val.1 = w.val.1 := by
    apply DFunLike.ext
    intro u
    exact congrFun h u
  have hpositive : z.val.2 = w.val.2 := by
    funext δ
    apply modelLeafLinear_injective s δ.val.val
    funext u
    exact (z.property δ u).trans
      ((congrArg (fun f : DiscreteC0 (s.Leaf α) Z ↦ f u) hzero).trans
        (w.property δ u).symm)
  exact Subtype.ext (Prod.ext hzero hpositive)

/-- The forward leaf map into the literal projective carrier. -/
def compatibleToBefore
    (z : beforeCompatibleSubmodule s (Z := Z) (α := α) γ) :
    beforeSpace s (Z := Z) (α := α) γ.val :=
  ⟨beforeLeafLinear s γ z, beforeLeaf_mem_beforeCarrier s z⟩

/-- Exact projective range, proved without a range premise or a chosen ambient topology. -/
theorem range_beforeLeafLinear (hγ : γ.val ≠ 0) :
    Set.range (beforeLeafLinear s (Z := Z) (α := α) γ) = beforeCarrier s γ.val := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact beforeLeaf_mem_beforeCarrier s z
  · intro hx
    exact ⟨beforeToCompatible s hγ ⟨x, hx⟩,
      beforeLeaf_beforeToCompatible s hγ ⟨x, hx⟩⟩

/-- The actual projective carrier equivalence, with both inverse identities. -/
noncomputable def beforeCoordinateEquiv (hγ : γ.val ≠ 0) :
    beforeSpace s (Z := Z) (α := α) γ.val ≃
      beforeCompatibleSubmodule s (Z := Z) (α := α) γ where
  toFun := beforeToCompatible s hγ
  invFun := compatibleToBefore s
  left_inv x := Subtype.ext (beforeLeaf_beforeToCompatible s hγ x)
  right_inv z := by
    apply beforeLeafLinear_injective s γ
    exact beforeLeaf_beforeToCompatible s hγ (compatibleToBefore s z)

end Papers.ComplexityPolishSubgroups20261115.BanachTree
