module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceGroups
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRange
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Category.LightProfinite.Sequence
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.MetricSpace.Polish

/-!
# The closed compatible-row model of the recursive stages

A row is a continuous map on the one-point compactification of the natural numbers.
It therefore has its actual uniform/sup topology, not the topology of pointwise
convergence of arbitrary sequences. Its limit is continuous evaluation at infinity.
Compatibility with child-node values is imposed by closed equalities in a countable
product of these row spaces and the leaf-coordinate space.

This module builds the closed model. Identification with the actual stage carrier,
transport of its topology to the paper's pseudolength topology, and the stronger S/D
root-row topologies are separate obligations. No Polishness conclusion is assumed.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology
open scoped OnePoint

variable (s : CofinalSystem)

/-- Positive nodes whose rows are required at the specified stage. -/
abbrev ActiveNode (α : CountableOrdinal) (γ : Ordinal) :=
  {u : s.Node α // (s.level u).val ≠ 0 ∧ (s.level u).val ≤ γ}

instance activeNodeCountable (α : CountableOrdinal) (γ : Ordinal) :
    Countable (s.ActiveNode α γ) := inferInstance

/-- Actual leaf assignments and genuinely convergent rows with their uniform topology. -/
abbrev RowModel (α : CountableOrdinal) (γ : Ordinal) (G : Type*) [TopologicalSpace G] :=
  s.Ambient α G × (s.ActiveNode α γ → C(OnePoint ℕ, G))

section Topological

variable {G : Type*} [TopologicalSpace G] {α : CountableOrdinal} {γ : Ordinal}

/-- A node value in the row model is a leaf coordinate or a continuous row limit. -/
noncomputable def modelValue (z : s.RowModel α γ G) (u : s.Node α)
    (hu : (s.level u).val ≤ γ) : G :=
  if hz : (s.level u).val = 0 then z.1 ⟨u, hz⟩ else z.2 ⟨u, hz, hu⟩ ∞

/-- Parent row entries agree with the actual child leaf/limit value. -/
def Compatible (z : s.RowModel α γ G) : Prop :=
  ∀ u : s.ActiveNode α γ, ∀ n : ℕ,
    z.2 u n = s.modelValue z (s.child u.val u.property.1 n)
      ((s.child_lt u.val u.property.1 n).le.trans u.property.2)

theorem continuous_modelValue (u : s.Node α) (hu : (s.level u).val ≤ γ) :
    Continuous (fun z : s.RowModel α γ G ↦ s.modelValue z u hu) := by
  by_cases hz : (s.level u).val = 0
  · simp only [modelValue, dif_pos hz]
    exact (continuous_apply (⟨u, hz⟩ : s.Leaf α)).comp continuous_fst
  · simp only [modelValue, dif_neg hz]
    exact (continuous_eval_const ∞).comp
      ((continuous_apply (⟨u, hz, hu⟩ : s.ActiveNode α γ)).comp continuous_snd)

variable [T2Space G]

theorem isClosed_compatible : IsClosed {z : s.RowModel α γ G | s.Compatible z} := by
  simp only [Compatible, Set.ofPred_forall]
  refine isClosed_iInter fun u ↦ isClosed_iInter fun n ↦ ?_
  exact isClosed_eq
    ((continuous_eval_const (n : OnePoint ℕ)).comp ((continuous_apply u).comp continuous_snd))
    (s.continuous_modelValue (s.child u.val u.property.1 n)
      ((s.child_lt u.val u.property.1 n).le.trans u.property.2))

end Topological

section CompleteMetric

variable {G : Type*} [MetricSpace G] [CompleteSpace G]
  {α : CountableOrdinal} {γ : Ordinal}

instance convergentRowsComplete : CompleteSpace C(OnePoint ℕ, G) := inferInstance

instance compatibleRowsComplete :
    CompleteSpace {z : s.RowModel α γ G // s.Compatible z} :=
  (s.isClosed_compatible (G := G) (α := α) (γ := γ)).completeSpace_coe

variable [SecondCountableTopology G]

instance convergentRowsPolish : PolishSpace C(OnePoint ℕ, G) := inferInstance

instance rowModelPolish : PolishSpace (s.RowModel α γ G) := inferInstance

instance compatibleRowsPolish : PolishSpace {z : s.RowModel α γ G // s.Compatible z} :=
  (s.isClosed_compatible (G := G) (α := α) (γ := γ)).polishSpace

end CompleteMetric

section Group

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  {α : CountableOrdinal} {γ : Ordinal}

omit [IsTopologicalGroup G] in
theorem modelValue_one (u : s.Node α) (hu : (s.level u).val ≤ γ) :
    s.modelValue (1 : s.RowModel α γ G) u hu = 1 := by
  unfold modelValue
  split_ifs <;> rfl

theorem modelValue_mul (z w : s.RowModel α γ G) (u : s.Node α)
    (hu : (s.level u).val ≤ γ) :
    s.modelValue (z * w) u hu = s.modelValue z u hu * s.modelValue w u hu := by
  unfold modelValue
  split_ifs <;> rfl

theorem modelValue_inv (z : s.RowModel α γ G) (u : s.Node α)
    (hu : (s.level u).val ≤ γ) :
    s.modelValue z⁻¹ u hu = (s.modelValue z u hu)⁻¹ := by
  unfold modelValue
  split_ifs <;> rfl

/-- The actual closed compatibility equations define a subgroup of the row product. -/
noncomputable def compatibleSubgroup : Subgroup (s.RowModel α γ G) where
  carrier := {z | s.Compatible z}
  one_mem' := by
    intro u n
    exact (s.modelValue_one (s.child u.val u.property.1 n)
      ((s.child_lt u.val u.property.1 n).le.trans u.property.2)).symm
  mul_mem' := by
    intro z w hz hw u n
    change z.2 u n * w.2 u n = _
    rw [hz u n, hw u n]
    exact (s.modelValue_mul z w (s.child u.val u.property.1 n)
      ((s.child_lt u.val u.property.1 n).le.trans u.property.2)).symm
  inv_mem' := by
    intro z hz u n
    change (z.2 u n)⁻¹ = _
    rw [hz u n]
    exact (s.modelValue_inv z (s.child u.val u.property.1 n)
      ((s.child_lt u.val u.property.1 n).le.trans u.property.2)).symm

/-- The homomorphism to the original ambient leaf-coordinate product. -/
def leafProjection : s.compatibleSubgroup (G := G) (α := α) (γ := γ) →*
    s.Ambient α G where
  toFun z := z.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_leafProjection : Continuous (s.leafProjection (G := G) (α := α) (γ := γ)) :=
  continuous_fst.comp continuous_subtype_val

end Group

section CarrierBridge

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] {α : CountableOrdinal} {γ : Ordinal}

omit [IsTopologicalGroup G] in
/-- Compatibility forces each model value to equal the recursively computed leaf value. -/
theorem modelValue_eq_nodeValue (z : s.RowModel α γ G) (hz : s.Compatible z)
    (u : s.Node α) (hu : (s.level u).val ≤ γ) :
    s.modelValue z u hu = s.nodeValue z.1 u := by
  induction u using (s.node_wellFounded α).induction with
  | h u ih =>
    by_cases hzero : (s.level u).val = 0
    · rw [modelValue, dif_pos hzero]
      exact (s.nodeValue_leaf z.1 ⟨u, hzero⟩).symm
    · rw [modelValue, dif_neg hzero, s.nodeValue_positive z.1 u hzero]
      let a : s.ActiveNode α γ := ⟨u, hzero, hu⟩
      have hrow : s.row z.1 u hzero = fun (n : ℕ) ↦ z.2 a (n : OnePoint ℕ) := by
        funext n
        exact (ih (s.child u hzero n) (s.child_lt u hzero n)
          ((s.child_lt u hzero n).le.trans hu)).symm.trans (hz a n).symm
      rw [hrow]
      exact ((OnePoint.continuous_iff_from_nat (z.2 a)).1 (z.2 a).continuous).limUnder_eq.symm

omit [IsTopologicalGroup G] in
theorem row_eq_modelRow (z : s.RowModel α γ G) (hz : s.Compatible z)
    (u : s.ActiveNode α γ) :
    s.row z.1 u.val u.property.1 = fun (n : ℕ) ↦ z.2 u (n : OnePoint ℕ) := by
  funext n
  exact (s.modelValue_eq_nodeValue z hz (s.child u.val u.property.1 n)
    ((s.child_lt u.val u.property.1 n).le.trans u.property.2)).symm.trans (hz u n).symm

theorem leafProjection_mem_stage (z : s.compatibleSubgroup (G := G) (α := α) (γ := γ)) :
    s.leafProjection z ∈ s.stageCarrier γ := by
  intro u hu hγ
  let a : s.ActiveNode α γ := ⟨u, hu, hγ⟩
  refine ⟨z.val.2 a ∞, ?_⟩
  change Tendsto (s.row z.val.1 u hu) atTop (𝓝 _)
  rw [s.row_eq_modelRow z.val z.property a]
  exact (OnePoint.continuous_iff_from_nat (z.val.2 a)).1 (z.val.2 a).continuous

/-- The closed model has no extra coordinates beyond those determined by its leaves. -/
theorem leafProjection_injective :
    Function.Injective (s.leafProjection (G := G) (α := α) (γ := γ)) := by
  intro z w hleaf
  have hleaf' : z.val.1 = w.val.1 := hleaf
  have hv (u : s.Node α) (hu : (s.level u).val ≤ γ) :
      s.modelValue z.val u hu = s.modelValue w.val u hu := by
    rw [s.modelValue_eq_nodeValue z.val z.property,
      s.modelValue_eq_nodeValue w.val w.property, hleaf']
  apply Subtype.ext
  refine Prod.ext hleaf' ?_
  funext u
  apply ContinuousMap.ext
  intro a
  refine OnePoint.rec ?_ (fun n ↦ ?_) a
  · simpa only [modelValue, dif_neg u.property.1] using hv u.val u.property.2
  · exact (z.property u n).trans ((hv (s.child u.val u.property.1 n)
      ((s.child_lt u.val u.property.1 n).le.trans u.property.2)).trans (w.property u n).symm)

/-- Every actual recursive-stage point supplies its concrete compatible convergent rows. -/
noncomputable def stageToCompatible
    (x : s.stageSubgroup (G := G) (α := α) γ) :
    s.compatibleSubgroup (G := G) (α := α) (γ := γ) := by
  let z : s.RowModel α γ G :=
    (x.val, fun u ↦ OnePoint.continuousMapMkNat
      (s.row x.val u.val u.property.1) (s.nodeValue x.val u.val)
      (s.row_tendsto_nodeValue x.val u.val u.property.1
        (x.property u.val u.property.1 u.property.2)))
  refine ⟨z, ?_⟩
  intro u n
  let v := s.child u.val u.property.1 n
  have hv : (s.level v).val ≤ γ := (s.child_lt u.val u.property.1 n).le.trans u.property.2
  change s.nodeValue x.val v = s.modelValue z v hv
  by_cases hzero : (s.level v).val = 0
  · rw [modelValue, dif_pos hzero]
    exact s.nodeValue_leaf x.val ⟨v, hzero⟩
  · rw [modelValue, dif_neg hzero]
    rfl

/-- The leaf projection's range is exactly the original recursive convergence carrier. -/
theorem range_leafProjection :
    Set.range (s.leafProjection (G := G) (α := α) (γ := γ)) = s.stageCarrier γ := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact s.leafProjection_mem_stage z
  · intro hx
    exact ⟨s.stageToCompatible ⟨x, hx⟩, rfl⟩

end CarrierBridge
section PolishRealization

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G]
  [CompleteSpace G] [SecondCountableTopology G] {α : CountableOrdinal} {γ : Ordinal}

instance compatibleSubgroupPolish :
    PolishSpace (s.compatibleSubgroup (G := G) (α := α) (γ := γ)) := by
  change PolishSpace {z : s.RowModel α γ G // s.Compatible z}
  infer_instance

/-- A real compatible Polish subgroup whose carrier is the recursive stage, constructed
from the closed convergent-row graph and its injective continuous leaf projection.
The transported topology's equality with stageTopology is not asserted here. -/
noncomputable def stagePolishSubgroup : PolishSubgroup (s.Ambient α G) :=
  PolishSubgroup.ofContinuousInjectiveHom
    (s.leafProjection (G := G) (α := α) (γ := γ)) s.continuous_leafProjection
    s.leafProjection_injective

theorem stagePolishSubgroup_carrier :
    ((s.stagePolishSubgroup (G := G) (α := α) (γ := γ)).subgroup : Set (s.Ambient α G)) =
      s.stageCarrier γ := by
  change Set.range (s.leafProjection (G := G) (α := α) (γ := γ)) = s.stageCarrier γ
  exact s.range_leafProjection

end PolishRealization
end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
