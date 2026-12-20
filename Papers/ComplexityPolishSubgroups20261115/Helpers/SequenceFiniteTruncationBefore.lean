module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFiniteTruncation
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforePseudolengthTopology

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] {α γ : CountableOrdinal}

/-- The carrier inclusion of the stage through gamma into the strict-before stage. -/
def stagePointToBefore (x : s.stageSubgroup (G := G) (α := α) γ.val) :
    s.beforeSubgroup (G := G) (α := α) γ.val :=
  ⟨x.val, (s.mem_beforeSubgroup _ _).2 (s.stageCarrier_subset_before γ.val x.property)⟩

/-- The actual strict-rank finite-subset net of leaf truncations. -/
noncomputable def finiteTruncationStagePoint (x : s.stageSubgroup (G := G) (α := α) γ.val)
    (F : Finset {u : s.Node α // (s.level u).val < γ.val}) :
    s.stageSubgroup (G := G) (α := α) γ.val := by
  let E : Set (s.Node α) :=
    Subtype.val '' (F : Set {u : s.Node α // (s.level u).val < γ.val})
  have hE : E.Finite := F.finite_toSet.image Subtype.val
  have hLevels : ∀ u ∈ E, (s.level u).val ≤ γ.val := by
    rintro _ ⟨u, _, rfl⟩
    exact u.property.le
  exact ⟨s.finiteTruncation E x.val,
    s.finiteTruncation_mem_stageCarrier x.val x.property E hE hLevels γ.val⟩

/-- Each strict-rank row is eventually identical to the original one.
Thus the net converges in the actual projective topology on P_<gamma. -/
theorem tendsto_finiteTruncationStagePoint_before (hγ : 0 < γ.val)
    (x : s.stageSubgroup (G := G) (α := α) γ.val) :
    Tendsto (fun F : Finset {u : s.Node α // (s.level u).val < γ.val} ↦
      s.stagePointToBefore (s.finiteTruncationStagePoint x F)) atTop
      (@nhds _ s.beforeProjectiveTopology (s.stagePointToBefore x)) := by
  classical
  let I := {u : s.Node α // (s.level u).val < γ.val}
  have hEventually (u : s.Node α) (hu : (s.level u).val < γ.val) :
      ∀ᶠ F : Finset I in atTop, s.selectedDescendant (Subtype.val '' (F : Set I)) u := by
    let v : I := ⟨u, hu⟩
    refine eventually_atTop.mpr ⟨{v}, fun F hF ↦ ?_⟩
    exact s.selectedDescendant_of_mem ⟨v, hF (Finset.mem_singleton_self v), rfl⟩
  rw [← s.beforeUniformRowTopology_eq_projective]
  let X := s.beforeSubgroup (G := G) (α := α) γ.val
  let tLeaf : TopologicalSpace X :=
    ⨅ z : s.Leaf α, TopologicalSpace.induced (fun x : X ↦ x.val z) inferInstance
  let tRow : TopologicalSpace X :=
    ⨅ u : s.BeforeActiveNode α γ, TopologicalSpace.induced
      (fun x : X ↦ UniformFun.ofFun (s.row x.val u.val u.property.1)) inferInstance
  change Tendsto _ atTop (@nhds X (tLeaf ⊓ tRow) (s.stagePointToBefore x))
  rw [@_root_.nhds_inf X tLeaf tRow (s.stagePointToBefore x)]
  simp only [tLeaf, tRow, _root_.nhds_iInf, _root_.nhds_induced]
  apply tendsto_inf.mpr
  constructor
  · apply tendsto_iInf.mpr
    intro z
    apply tendsto_comap_iff.mpr
    apply tendsto_const_nhds.congr'
    refine (hEventually z.val (z.property.trans_lt hγ)).mono fun F hRet ↦ ?_
    change x.val z = s.finiteTruncation (Subtype.val '' (F : Set I)) x.val z
    simp [finiteTruncation, hRet]
  · apply tendsto_iInf.mpr
    intro u
    apply tendsto_comap_iff.mpr
    apply tendsto_const_nhds.congr'
    refine (hEventually u.val u.property.2).mono fun F hRet ↦ ?_
    have hRows := s.row_finiteTruncation_eq_of_selectedDescendant
      x.val x.property (Subtype.val '' (F : Set I)) (F.finite_toSet.image Subtype.val)
      (by rintro _ ⟨v, _, rfl⟩; exact v.property.le) u.val hRet u.property.1
    exact congrArg UniformFun.ofFun hRows.symm

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
