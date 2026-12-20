module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionSummable
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorStagePointclass
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceL1Rows

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Filter Set Topology
open scoped ENNReal

variable (s : CofinalSystem) {H : Type*} [NormedCommGroup H]
  {α : CountableOrdinal} (hα : α.val ≠ 0)

/-- Read the root row as a homomorphism on the strict-before subgroup. -/
noncomputable def beforeRootRowHom :
    s.beforeSubgroup (G := H) (α := α) α.val →* (ℕ → H) where
  toFun x := s.rootRow x.val hα
  map_one' := by
    funext n
    exact s.nodeValue_one (s.child (s.root α) hα n)
  map_mul' x y := by
    funext n
    let v := s.child (s.root α) hα n
    have hv : (s.level v).val < α.val := s.child_lt (s.root α) hα n
    have hStage (z : s.beforeSubgroup (G := H) (α := α) α.val) :
        z.val ∈ s.stageCarrier (s.level v).val :=
      (s.mem_beforeCarrier_iff z.val α.val).mp ((s.mem_beforeSubgroup _ _).mp z.property) _ hv
    exact s.nodeValue_mul_of_mem_stage x.val y.val (hStage x) (hStage y) v le_rfl

/-- In the intrinsic strict-before topology, all child values at the root
can be read continuously in their native product topology. -/
theorem continuous_rootRow_before :
    @Continuous (s.beforeSubgroup (G := H) (α := α) α.val) (ℕ → H)
      s.beforeProjectiveTopology inferInstance (fun x ↦ s.rootRow x.val hα) := by
  let : TopologicalSpace (s.beforeSubgroup (G := H) (α := α) α.val) :=
    s.beforeProjectiveTopology
  apply continuous_pi
  intro n
  let u : s.ActiveNode α α.val := ⟨s.root α, hα, le_rfl⟩
  exact (s.continuous_rowCoordinate_before (G := H) u n).comp s.continuous_beforeToProjective

/-- The actual root case of the manuscript's insertion, now on all
normed abelian base groups and the exact intrinsic strict-before carrier. -/
noncomputable def rootRowInsertion (r : ℕ → H) :
    s.beforeSubgroup (G := H) (α := α) α.val :=
  s.isolatedInteriorRow (pos_of_ne_zero hα) (s.root α) rfl r

theorem continuous_rootRowInsertion :
    @Continuous (ℕ → H) (s.beforeSubgroup (G := H) (α := α) α.val)
      inferInstance s.beforeProjectiveTopology (s.rootRowInsertion hα) :=
  s.continuous_isolatedInteriorRow (pos_of_ne_zero hα) (s.root α) rfl

theorem rootRow_rootRowInsertion (r : ℕ → H) :
    s.rootRow (s.rootRowInsertion hα r).val hα = r :=
  s.row_isolatedInteriorRow_self (pos_of_ne_zero hα) (s.root α) rfl r

theorem mem_stageCarrier_iff_rootRow_converges
    (x : s.beforeSubgroup (G := H) (α := α) α.val) :
    x.val ∈ s.stageCarrier α.val ↔ ∃ a, Tendsto (s.rootRow x.val hα) atTop (𝓝 a) := by
  refine (s.mem_stageCarrier_height_iff hα x.val).trans ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  exact (s.mem_beforeSubgroup x.val α.val).mp x.property

theorem mem_summableCarrier_iff_rootRow_finiteLength
    (x : s.beforeSubgroup (G := H) (α := α) α.val) :
    x.val ∈ s.summableCarrier (extendedLength (normGroupNorm H)) hα ↔
      s.rootRow x.val hα ∈ finiteLengthRows (normGroupNorm H) := by
  constructor
  · exact And.right
  · intro h
    have hRange : s.rootRow x.val hα ∈ range (l1RowHom H) := by
      rw [l1RowHom_range_fixedLength H (normGroupNorm H) fun _ ↦ rfl]
      exact h
    obtain ⟨r, hr⟩ := hRange
    have hT : Tendsto (s.rootRow x.val hα) atTop (𝓝 (1 : H)) :=
      hr ▸ l1Row_tendsto_one H r
    exact ⟨(s.mem_stageCarrier_iff_rootRow_converges hα x).mpr ⟨1, hT⟩, h⟩

theorem mem_variationCarrier_iff_rootRow_finiteVariation
    (x : s.beforeSubgroup (G := H) (α := α) α.val) :
    x.val ∈ s.variationCarrier (extendedLength (normGroupNorm H)) hα ↔
      s.rootRow x.val hα ∈ finiteVariationRows (normGroupNorm H) := by
  constructor
  · exact And.right
  · intro h
    have hOne : Tendsto (s.rootRow x.val hα) atTop (𝓝 (1 : H)) := h.1
    exact ⟨(s.mem_stageCarrier_iff_rootRow_converges hα x).mpr ⟨1, hOne⟩, h.1, h.2⟩

/-- Continuous reductions in both directions for each of the three
terminal carriers, using the same reading and insertion maps. -/
theorem rootRowInsertion_preimages :
    {r : ℕ → H | (s.rootRowInsertion hα r).val ∈ s.stageCarrier α.val} =
      {r : ℕ → H | ∃ a, Tendsto r atTop (𝓝 a)} ∧
    {r : ℕ → H | (s.rootRowInsertion hα r).val ∈
      s.summableCarrier (extendedLength (normGroupNorm H)) hα} =
      (finiteLengthRows (normGroupNorm H) : Set (ℕ → H)) ∧
    {r : ℕ → H | (s.rootRowInsertion hα r).val ∈
      s.variationCarrier (extendedLength (normGroupNorm H)) hα} =
      (finiteVariationRows (normGroupNorm H) : Set (ℕ → H)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext r
    have h := s.mem_stageCarrier_iff_rootRow_converges hα (s.rootRowInsertion hα r)
    rw [s.rootRow_rootRowInsertion hα r] at h
    exact h
  · ext r
    have h := s.mem_summableCarrier_iff_rootRow_finiteLength hα (s.rootRowInsertion hα r)
    rw [s.rootRow_rootRowInsertion hα r] at h
    exact h
  · ext r
    have h := s.mem_variationCarrier_iff_rootRow_finiteVariation hα (s.rootRowInsertion hα r)
    rw [s.rootRow_rootRowInsertion hα r] at h
    exact h

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
