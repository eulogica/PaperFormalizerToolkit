module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionValues
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforePseudolengthTopology

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Topology TopologicalSpace

variable (s : CofinalSystem) {α γ : CountableOrdinal} {G : Type*}
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G]

/-- The source insertion into the literal intersection of all lower stages. -/
noncomputable def interiorInsertion (hγ : 0 < γ.val) :
    (s.InteriorInsertionIndex α γ → G) →* s.beforeSubgroup (G := G) (α := α) γ.val where
  toFun z := ⟨s.interiorInsertionLeaves hγ z,
    (s.mem_beforeSubgroup _ _).mpr (s.interiorInsertionLeaves_mem_before hγ z)⟩
  map_one' := Subtype.ext (s.interiorInsertionLeaves (G := G) (α := α) hγ).map_one
  map_mul' z w := Subtype.ext ((s.interiorInsertionLeaves hγ).map_mul z w)

/-- The insertion is continuous for the actual lower-stage projective topology.
Each leaf is a coordinate projection or a constant, and each active uniform
row is a constant sequence of one such value. -/
theorem continuous_interiorInsertion (hγ : 0 < γ.val) :
    @Continuous (s.InteriorInsertionIndex α γ → G)
      (s.beforeSubgroup (G := G) (α := α) γ.val) inferInstance
      s.beforeProjectiveTopology (s.interiorInsertion hγ) := by
  have hConst : Continuous (fun a : G ↦ UniformFun.ofFun (fun _ : ℕ ↦ a)) :=
    (rowRestriction_isUniformInducing (G := G)).uniformContinuous.continuous.comp
      (ContinuousMap.continuous_const' (X := OnePoint ℕ))
  rw [← s.beforeUniformRowTopology_eq_projective]
  unfold beforeUniformRowTopology
  apply continuous_iff_coinduced_le.2
  apply le_inf
  · apply le_iInf
    intro l
    apply continuous_iff_coinduced_le.1
    apply continuous_induced_rng.2
    exact s.continuous_interiorInsertionValue hγ l.val
  · apply le_iInf
    intro u
    apply continuous_iff_coinduced_le.1
    apply continuous_induced_rng.2
    have hRow : (fun z : s.InteriorInsertionIndex α γ → G ↦
        UniformFun.ofFun (s.row (s.interiorInsertionLeaves hγ z) u.val u.property.1)) =
        fun z ↦ UniformFun.ofFun (fun _ : ℕ ↦ s.interiorInsertionValue hγ z u.val) :=
      funext fun z ↦ congrArg UniformFun.ofFun
        (s.row_interiorInsertionLeaves_of_lt hγ z u.val u.property.1 u.property.2)
    change Continuous (fun z : s.InteriorInsertionIndex α γ → G ↦
      UniformFun.ofFun (s.row (s.interiorInsertionLeaves hγ z) u.val u.property.1))
    rw [hRow]
    exact hConst.comp (s.continuous_interiorInsertionValue hγ u.val)

theorem nodeValue_interiorInsertion (hγ : 0 < γ.val)
    (z : s.InteriorInsertionIndex α γ → G) (u : s.Node α) (hu : (s.level u).val = γ.val) (i : ℕ) :
    s.nodeValue (s.interiorInsertion hγ z).val (s.interiorInsertionChild hγ u hu i).val =
      z (s.interiorInsertionChild hγ u hu i) :=
  s.nodeValue_interiorInsertionChild hγ z u hu i

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
