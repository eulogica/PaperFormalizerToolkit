module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFiniteTruncation
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootSubgroups

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology
open scoped OnePoint ENNReal

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] {α : CountableOrdinal}

/-- Finite truncations converge in the actual intrinsic topology of
the stage. Each fixed leaf coordinate and each fixed whole row is
eventually unchanged. -/
theorem dense_summableCarrier_in_stage {σ : Ordinal.{0}} (hσα : σ < α.val)
    (hα : α.val ≠ 0) (L : G → ℝ≥0∞) (hLone : L 1 = 0) (hLfinite : ∀ g, L g < ⊤) :
    @Dense (s.stageSubgroup (G := G) (α := α) σ) (s.stageTopology σ)
      {x | x.val ∈ s.summableCarrier L hα} := by
  classical
  let A := s.stageSubgroup (G := G) (α := α) σ
  let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) σ) := s.stageTopology σ
  let I := {u : s.Node α // (s.level u).val ≤ σ}
  let chosen (F : Finset I) : Set (s.Node α) := Subtype.val '' (F : Set I)
  have hFinite (F : Finset I) : (chosen F).Finite := F.finite_toSet.image Subtype.val
  have hLevels (F : Finset I) : ∀ v ∈ chosen F, (s.level v).val ≤ σ := by
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  have hEventually (v : I) :
      ∀ᶠ F in (atTop : Filter (Finset I)), s.selectedDescendant (chosen F) v.val := by
    refine eventually_atTop.mpr ⟨{v}, fun F hF ↦ ?_⟩
    have hv : v ∈ F := hF (Finset.mem_singleton_self v)
    exact s.selectedDescendant_of_mem ⟨v, hv, rfl⟩
  intro x
  let z (F : Finset I) : A :=
    ⟨s.finiteTruncation (chosen F) x.val,
      s.finiteTruncation_mem_stageCarrier x.val x.property (chosen F) (hFinite F) (hLevels F) σ⟩
  let e (a : A) := s.stageToCompatible a
  have hLeaf : Tendsto (fun F : Finset I ↦ (e (z F)).val.1) atTop (𝓝 (e x).val.1) := by
    apply tendsto_pi_nhds.mpr
    intro u
    let v : I := ⟨u.val, by rw [u.property]; exact zero_le⟩
    apply tendsto_const_nhds.congr'
    refine (hEventually v).mono fun F hRet ↦ ?_
    change x.val u = s.finiteTruncation (chosen F) x.val u
    simp [finiteTruncation, show s.selectedDescendant (chosen F) u.val from hRet]
  have hRow : Tendsto (fun F : Finset I ↦ (e (z F)).val.2) atTop (𝓝 (e x).val.2) := by
    apply tendsto_pi_nhds.mpr
    intro u
    let v : I := ⟨u.val, u.property.2⟩
    apply tendsto_const_nhds.congr'
    refine (hEventually v).mono fun F hRet ↦ ?_
    have hRows := s.row_finiteTruncation_eq_of_selectedDescendant
      x.val x.property (chosen F) (hFinite F) (hLevels F) u.val hRet u.property.1
    have hValue := (s.finiteTruncation_nodeValues
      x.val x.property (chosen F) (hFinite F) (hLevels F) u.val).1 hRet
    symm
    apply ContinuousMap.ext
    intro t
    refine OnePoint.rec ?_ (fun n ↦ ?_) t
    · exact hValue
    · exact congrFun hRows n
  have hModel : Tendsto (fun F : Finset I ↦ (e (z F)).val) atTop (𝓝 (e x).val) :=
    hLeaf.prodMk_nhds hRow
  have hSubtype : Tendsto (fun F : Finset I ↦ e (z F)) atTop (𝓝 (e x)) :=
    IsInducing.subtypeVal.tendsto_nhds_iff.mpr hModel
  have hLimit : Tendsto z atTop (𝓝 x) :=
    s.stageRowHomeomorph.isInducing.tendsto_nhds_iff.mpr hSubtype
  exact mem_closure_of_tendsto hLimit (Eventually.of_forall fun F ↦
    s.finiteTruncation_mem_summableCarrier hσα hα x.val x.property
      (chosen F) (hFinite F) (hLevels F) L hLone hLfinite)

theorem dense_summableStageCarrier_in_stage {σ : Ordinal.{0}} (hσα : σ < α.val)
    (hα : α.val ≠ 0) (L : GroupNorm G) :
    @Dense (s.stageSubgroup (G := G) (α := α) σ) (s.stageTopology σ)
      {x | x.val ∈ s.summableCarrier (extendedLength L) hα} :=
  s.dense_summableCarrier_in_stage hσα hα _ (extendedLength_one L) fun _ ↦ ENNReal.ofReal_lt_top

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
