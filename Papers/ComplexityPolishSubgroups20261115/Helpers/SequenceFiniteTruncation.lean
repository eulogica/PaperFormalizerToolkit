module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFiniteTruncationTree
public import Mathlib.Data.ENNReal.BigOperators

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology
open scoped ENNReal

variable (s : CofinalSystem) {G : Type*} [Group G] [TopologicalSpace G] {α : CountableOrdinal}

/-- Keep the original leaf values precisely below selected nodes. -/
noncomputable def finiteTruncation (F : Set (s.Node α)) (x : s.Ambient α G) :
    s.Ambient α G := by
  classical
  exact fun u ↦ if s.selectedDescendant F u.val then x u else 1

variable [T2Space G]

/-- The actual recursive node values are retained on selected descendants and
equal the identity elsewhere. Every positive child row converges. -/
theorem finiteTruncation_nodeValues {σ : Ordinal.{0}} (x : s.Ambient α G)
    (hx : x ∈ s.stageCarrier σ) (F : Set (s.Node α)) (hF : F.Finite)
    (hLevels : ∀ v ∈ F, (s.level v).val ≤ σ) (u : s.Node α) :
    (s.selectedDescendant F u →
      s.nodeValue (s.finiteTruncation F x) u = s.nodeValue x u) ∧
    (¬ s.selectedDescendant F u → s.nodeValue (s.finiteTruncation F x) u = 1) ∧
    (∀ hu : (s.level u).val ≠ 0, s.RowConverges (s.finiteTruncation F x) u hu) := by
  classical
  let z := s.finiteTruncation F x
  induction u using (s.node_wellFounded α).induction with
  | h u ih =>
    by_cases hzero : (s.level u).val = 0
    · let leaf : s.Leaf α := ⟨u, hzero⟩
      have hLeafZ : s.nodeValue z u = z leaf := s.nodeValue_leaf z leaf
      have hLeafX : s.nodeValue x u = x leaf := s.nodeValue_leaf x leaf
      refine ⟨fun hu ↦ ?_, fun hu ↦ ?_, fun hu ↦ (hu hzero).elim⟩
      · change s.nodeValue z u = s.nodeValue x u
        rw [hLeafZ, hLeafX]
        simp [z, leaf, finiteTruncation, hu]
      · change s.nodeValue z u = 1
        rw [hLeafZ]
        simp [z, leaf, finiteTruncation, hu]
    · by_cases hRet : s.selectedDescendant F u
      · have hRow : s.row z u hzero = s.row x u hzero := by
          funext n
          exact (ih (s.child u hzero n) (s.child_lt u hzero n)).1
            (s.selectedDescendant_child hRet hzero n)
        have hLimit : Tendsto (s.row z u hzero) atTop (𝓝 (s.nodeValue x u)) := by
          rw [hRow]
          exact s.row_tendsto_nodeValue x u hzero
            (hx u hzero (s.level_le_of_selectedDescendant hLevels hRet))
        have hVal : s.nodeValue z u = s.nodeValue x u := by
          rw [s.nodeValue_positive z u hzero]
          exact hLimit.limUnder_eq
        exact ⟨fun _ ↦ hVal, fun h ↦ (h hRet).elim, fun _ ↦ ⟨_, hLimit⟩⟩
      · have hTail : (fun _ : ℕ ↦ (1 : G)) =ᶠ[atTop] s.row z u hzero :=
          (s.eventually_child_not_selectedDescendant hF hRet hzero).mono fun n hn ↦
            ((ih (s.child u hzero n) (s.child_lt u hzero n)).2.1 hn).symm
        have hLimit : Tendsto (s.row z u hzero) atTop (𝓝 (1 : G)) :=
          tendsto_const_nhds.congr' hTail
        have hVal : s.nodeValue z u = 1 := by
          rw [s.nodeValue_positive z u hzero]
          exact hLimit.limUnder_eq
        exact ⟨fun h ↦ (hRet h).elim, fun _ ↦ hVal, fun _ ↦ ⟨1, hLimit⟩⟩

theorem finiteTruncation_mem_stageCarrier {σ : Ordinal.{0}} (x : s.Ambient α G)
    (hx : x ∈ s.stageCarrier σ) (F : Set (s.Node α)) (hF : F.Finite)
    (hLevels : ∀ v ∈ F, (s.level v).val ≤ σ) (γ : Ordinal.{0}) :
    s.finiteTruncation F x ∈ s.stageCarrier γ :=
  fun u hu _ ↦ (s.finiteTruncation_nodeValues x hx F hF hLevels u).2.2 hu

theorem row_finiteTruncation_eq_of_selectedDescendant {σ : Ordinal.{0}} (x : s.Ambient α G)
    (hx : x ∈ s.stageCarrier σ) (F : Set (s.Node α)) (hF : F.Finite)
    (hLevels : ∀ v ∈ F, (s.level v).val ≤ σ) (u : s.Node α)
    (hRet : s.selectedDescendant F u) (hu : (s.level u).val ≠ 0) :
    s.row (s.finiteTruncation F x) u hu = s.row x u hu := by
  funext n
  exact (s.finiteTruncation_nodeValues x hx F hF hLevels (s.child u hu n)).1
    (s.selectedDescendant_child hRet hu n)

theorem eventually_rootRow_finiteTruncation_eq_one {σ : Ordinal.{0}} (hσα : σ < α.val)
    (hα : α.val ≠ 0) (x : s.Ambient α G) (hx : x ∈ s.stageCarrier σ)
    (F : Set (s.Node α)) (hF : F.Finite) (hLevels : ∀ v ∈ F, (s.level v).val ≤ σ) :
    ∀ᶠ n : ℕ in atTop, s.rootRow (s.finiteTruncation F x) hα n = 1 := by
  have hRoot : ¬ s.selectedDescendant F (s.root α) := by
    intro h
    exact (not_le_of_gt hσα) (by
      simpa only [s.level_root] using s.level_le_of_selectedDescendant hLevels h)
  exact (s.eventually_child_not_selectedDescendant hF hRoot hα).mono fun n hn ↦
    (s.finiteTruncation_nodeValues x hx F hF hLevels (s.child (s.root α) hα n)).2.1 hn

/-- With a finite-valued length vanishing at the identity, the truncated
assignment lies in the actual summable-root carrier. -/
theorem finiteTruncation_mem_summableCarrier {σ : Ordinal.{0}} (hσα : σ < α.val)
    (hα : α.val ≠ 0) (x : s.Ambient α G) (hx : x ∈ s.stageCarrier σ)
    (F : Set (s.Node α)) (hF : F.Finite) (hLevels : ∀ v ∈ F, (s.level v).val ≤ σ)
    (L : G → ℝ≥0∞) (hLone : L 1 = 0) (hLfinite : ∀ g, L g < ⊤) :
    s.finiteTruncation F x ∈ s.summableCarrier L hα := by
  refine ⟨s.finiteTruncation_mem_stageCarrier x hx F hF hLevels α.val, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (s.eventually_rootRow_finiteTruncation_eq_one hσα hα x hx F hF hLevels)
  have hSum :
      (∑' n : ℕ, L (s.rootRow (s.finiteTruncation F x) hα n)) =
        ∑ n ∈ Finset.range N, L (s.rootRow (s.finiteTruncation F x) hα n) := by
    apply tsum_eq_sum
    intro n hn
    rw [hN n (le_of_not_gt fun h ↦ hn (Finset.mem_range.mpr h)), hLone]
  rw [hSum]
  exact ENNReal.sum_lt_top.mpr fun n _ ↦ hLfinite _

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
