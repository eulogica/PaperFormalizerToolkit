module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeNormed
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Category.LightProfinite.Sequence

/-!
# Actual sup-norm separability of the tree coordinate spaces

Discrete C0 is embedded isometrically by zero extension into continuous maps on
its one-point compactification. For a countable discrete index the compactification
is explicitly embedded into OnePoint Nat. This supplies the actual norm-topology
separability input; separability of a tree/model space is not a caller premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology TopologicalSpace
open scoped Ordinal OnePoint ZeroAtInfty
open SequenceGroups

/-- The actual continuous-map space over the discrete one-point compactification. -/
abbrev DiscreteCompactMap (I V : Type*) [TopologicalSpace V] :=
  letI : TopologicalSpace I := ⊥
  C(OnePoint I, V)

/-- Countability gives a genuine compactification embedding, also for finite/empty indices. -/
theorem discreteOnePoint_secondCountable (I : Type*) [Countable I] :
    letI : TopologicalSpace I := ⊥
    SecondCountableTopology (OnePoint I) := by
  classical
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  let : Encodable I := Encodable.ofCountable I
  have ht : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) cofinite (𝓝 ∞) := by
    rw [Nat.cofinite_eq_atTop]
    exact (OnePoint.continuous_iff_from_nat (fun t : OnePoint ℕ ↦ t)).1 continuous_id
  let g : C(OnePoint I, OnePoint ℕ) :=
    OnePoint.continuousMapMkDiscrete (fun i ↦ (Encodable.encode i : OnePoint ℕ)) ∞
      (ht.comp Encodable.encode_injective.tendsto_cofinite)
  have hg : Function.Injective g := by
    intro x
    refine OnePoint.rec ?_ (fun i ↦ ?_) x
    · intro y
      refine OnePoint.rec ?_ (fun j ↦ ?_) y
      · intro _
        rfl
      · intro h
        change (∞ : OnePoint ℕ) = (Encodable.encode j : OnePoint ℕ) at h
        exact (OnePoint.infty_ne_coe _ h).elim
    · intro y
      refine OnePoint.rec ?_ (fun j ↦ ?_) y
      · intro h
        change (Encodable.encode i : OnePoint ℕ) = ∞ at h
        exact (OnePoint.infty_ne_coe _ h.symm).elim
      · intro h
        change (Encodable.encode i : OnePoint ℕ) = (Encodable.encode j : OnePoint ℕ) at h
        have hij : Encodable.encode i = Encodable.encode j := by
          simpa only [OnePoint.some_eq_iff] using h
        exact congrArg OnePoint.some (Encodable.encode_injective hij)
  have : MetrizableSpace (OnePoint I) := (g.continuous.isClosedEmbedding hg).metrizableSpace
  have : Countable (OnePoint I) := (inferInstance : Countable (Option I))
  infer_instance

/-- The actual zero extension of a C0 function is continuous on the compactification. -/
noncomputable def extendC0 {I V : Type*} [NormedAddCommGroup V]
    (f : DiscreteC0 I V) : DiscreteCompactMap I V := by
  letI : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  exact OnePoint.continuousMapMkDiscrete f 0
    ((hasC0Representative_iff_tendsto_cofinite (fun i ↦ f i)).1 ⟨f, fun _ ↦ rfl⟩)

@[simp] theorem extendC0_apply {I V : Type*} [NormedAddCommGroup V]
    (f : DiscreteC0 I V) (i : I) : extendC0 f i = f i := rfl

@[simp] theorem extendC0_infty {I V : Type*} [NormedAddCommGroup V]
    (f : DiscreteC0 I V) : extendC0 f ∞ = 0 := rfl

/-- Zero extension preserves the exact uniform/sup metric in both directions. -/
theorem isometry_extendC0 {I V : Type*} [NormedAddCommGroup V] :
    Isometry (extendC0 (I := I) (V := V)) := by
  let : TopologicalSpace I := ⊥
  refine isometry_iff_dist_eq.2 fun f g ↦ le_antisymm ?_ ?_
  · apply (ContinuousMap.dist_le (dist_nonneg : 0 ≤ dist f g)).2
    intro t
    refine OnePoint.rec ?_ (fun i ↦ ?_) t
    · simpa only [extendC0_infty, dist_self] using (dist_nonneg : 0 ≤ dist f g)
    · change dist (f.toBCF i) (g.toBCF i) ≤ dist f.toBCF g.toBCF
      exact BoundedContinuousFunction.dist_coe_le_dist i
  · change dist f.toBCF g.toBCF ≤ dist (extendC0 f) (extendC0 g)
    apply (BoundedContinuousFunction.dist_le dist_nonneg).2
    intro i
    exact ContinuousMap.dist_apply_le_dist (f := extendC0 f) (g := extendC0 g) i

/-- Actual discrete C0 with its sup norm is separable for countable index and separable values. -/
noncomputable instance discreteC0_separable {I V : Type*} [Countable I]
    [NormedAddCommGroup V] [SeparableSpace V] : SeparableSpace (DiscreteC0 I V) := by
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have : SecondCountableTopology (OnePoint I) := discreteOnePoint_secondCountable I
  have : SecondCountableTopology V := inferInstance
  have : SecondCountableTopology (DiscreteCompactMap I V) := by
    change SecondCountableTopology C(OnePoint I, V)
    infer_instance
  exact isometry_extendC0.isEmbedding.separableSpace

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

/-- Both genuine c0 factors, hence their actual closed compatible subspace, are separable. -/
noncomputable instance compatibleModel_separable [SeparableSpace Z] (γ : Ordinal) :
    SeparableSpace (compatibleSubmodule s (Z := Z) (α := α) γ) := by
  have : SecondCountableTopology Z := inferInstance
  have : SeparableSpace C(OnePoint ℕ, Z) := inferInstance
  have : SeparableSpace (CoordinateModel s (Z := Z) (α := α) γ) := inferInstance
  have : SecondCountableTopology (CoordinateModel s (Z := Z) (α := α) γ) := inferInstance
  infer_instance

/-- Separability transfers to the literal positive-stage carrier in its exact norm metric. -/
theorem treeNormedAddCommGroup_separable [SeparableSpace Z] {γ : Ordinal} (hγ : γ ≠ 0) :
    let m := (treeNormedAddCommGroup s (Z := Z) (α := α) hγ).toMetricSpace
    @SeparableSpace (treeSpace s (Z := Z) (α := α) γ) m.toUniformSpace.toTopologicalSpace := by
  let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
  let metric := (treeNormedAddCommGroup s (Z := Z) (α := α) hγ).toMetricSpace
  let : TopologicalSpace (treeSpace s (Z := Z) (α := α) γ) :=
    metric.toUniformSpace.toTopologicalSpace
  have hi : Isometry (treeCoordinateEquiv s (Z := Z) (α := α) hγ) := by
    intro x y
    rfl
  exact hi.isEmbedding.separableSpace

end Papers.ComplexityPolishSubgroups20261115.BanachTree
