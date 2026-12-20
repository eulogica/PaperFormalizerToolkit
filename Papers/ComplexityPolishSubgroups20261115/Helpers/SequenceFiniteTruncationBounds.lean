module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFiniteTruncation
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootSubgroups
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeCofinal

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology
open scoped ENNReal

variable (s : CofinalSystem) {α : CountableOrdinal}

theorem finite_rootCrossingIndices (hα : α.val ≠ 0) {σ : Ordinal.{0}} (hσα : σ < α.val) :
    {n : ℕ | (s.level (s.child (s.root α) hα n)).val < σ}.Finite := by
  apply (BanachTree.finite_childLevel_lt s α hσα).subset
  intro n hn
  change (s.level (s.child (s.root α) hα n)).val < σ at hn
  change (s.childLevel α n).val < σ
  have heq : s.level (s.child (s.root α) hα n) = s.childLevel α n :=
    s.level_child (s.root α) hα n
  rwa [← heq]

variable {G : Type*} [CommGroup G] [MetricSpace G]

theorem nodeValue_finiteTruncation_eq_one_above_cut {σ : Ordinal.{0}} (x : s.Ambient α G)
    (hx : x ∈ s.stageCarrier σ) (F : Set (s.Node α)) (hF : F.Finite)
    (hCut : ∀ v ∈ F, (s.level v).val < σ) (u : s.Node α) (hu : σ ≤ (s.level u).val) :
    s.nodeValue (s.finiteTruncation F x) u = 1 := by
  apply (s.finiteTruncation_nodeValues x hx F hF (fun v hv ↦ (hCut v hv).le) u).2.1
  rintro ⟨v, hv, hPrefix⟩
  exact (not_lt_of_ge hu) ((s.level_le_of_path_prefix hPrefix).trans_lt (hCut v hv))

private theorem truncatedNodeLength_le {σ : Ordinal.{0}} (x : s.Ambient α G)
    (hx : x ∈ s.stageCarrier σ) (F : Set (s.Node α)) (hF : F.Finite)
    (hLevels : ∀ v ∈ F, (s.level v).val ≤ σ) (L : GroupNorm G) (u : s.Node α) :
    extendedLength L (s.nodeValue (s.finiteTruncation F x) u) ≤
      extendedLength L (s.nodeValue x u) := by
  have hValues := s.finiteTruncation_nodeValues x hx F hF hLevels u
  by_cases hu : s.selectedDescendant F u
  · rw [hValues.1 hu]
  · rw [hValues.2.1 hu, extendedLength_one]
    exact zero_le

/-- Deleting leaf or child values cannot increase the node pseudolength. -/
theorem nodePseudolength_finiteTruncation_le {σ : Ordinal.{0}} (x : s.Ambient α G)
    (hx : x ∈ s.stageCarrier σ) (F : Set (s.Node α)) (hF : F.Finite)
    (hLevels : ∀ v ∈ F, (s.level v).val ≤ σ) (L : GroupNorm G) (u : s.Node α) :
    s.nodePseudolength L (s.finiteTruncation F x) u ≤ s.nodePseudolength L x u := by
  by_cases hzero : (s.level u).val = 0
  · simpa only [nodePseudolength, dif_pos hzero, extendedLength] using
      truncatedNodeLength_le s x hx F hF hLevels L u
  · rw [s.nodePseudolength_positive _ _ _ hzero, s.nodePseudolength_positive _ _ _ hzero]
    exact iSup_mono fun n ↦ truncatedNodeLength_le s x hx F hF hLevels L (s.child u hzero n)

/-- At a positive node, only children strictly below the cutoff can
contribute to the pseudolength of the truncated assignment. -/
theorem nodePseudolength_finiteTruncation_le_crossing {σ : Ordinal.{0}} (x : s.Ambient α G)
    (hx : x ∈ s.stageCarrier σ) (F : Set (s.Node α)) (hF : F.Finite)
    (hCut : ∀ v ∈ F, (s.level v).val < σ) (L : GroupNorm G)
    (u : s.Node α) (hu : (s.level u).val ≠ 0) :
    s.nodePseudolength L (s.finiteTruncation F x) u ≤
      ⨆ n : {i : ℕ // (s.level (s.child u hu i)).val < σ},
        extendedLength L (s.row x u hu n.val) := by
  rw [s.nodePseudolength_positive _ _ _ hu]
  apply iSup_le
  intro n
  change extendedLength L (s.nodeValue (s.finiteTruncation F x) (s.child u hu n)) ≤ _
  by_cases hn : (s.level (s.child u hu n)).val < σ
  · refine (truncatedNodeLength_le s x hx F hF (fun v hv ↦ (hCut v hv).le)
      L (s.child u hu n)).trans ?_
    exact le_iSup (fun i : {j : ℕ // (s.level (s.child u hu j)).val < σ} ↦
      extendedLength L (s.row x u hu i.val)) ⟨n, hn⟩
  · rw [s.nodeValue_finiteTruncation_eq_one_above_cut x hx F hF hCut _ (le_of_not_gt hn),
      extendedLength_one]
    exact zero_le

/-- The truncated summable-root norm is bounded by the finite sum over
the children that cross below the cutoff. -/
theorem tsum_rootLength_finiteTruncation_le_crossingSum {σ : Ordinal.{0}} (hσα : σ < α.val)
    (hα : α.val ≠ 0) (x : s.Ambient α G) (hx : x ∈ s.stageCarrier σ)
    (F : Set (s.Node α)) (hF : F.Finite) (hCut : ∀ v ∈ F, (s.level v).val < σ)
    (L : GroupNorm G) :
    (∑' n : ℕ, extendedLength L (s.rootRow (s.finiteTruncation F x) hα n)) ≤
      ∑ n ∈ (s.finite_rootCrossingIndices hα hσα).toFinset, extendedLength L (s.rootRow x hα n) := by
  classical
  let I := (s.finite_rootCrossingIndices hα hσα).toFinset
  have hSum :
      (∑' n : ℕ, extendedLength L (s.rootRow (s.finiteTruncation F x) hα n)) =
        ∑ n ∈ I, extendedLength L (s.rootRow (s.finiteTruncation F x) hα n) := by
    apply tsum_eq_sum
    intro n hn
    have hn' : σ ≤ (s.level (s.child (s.root α) hα n)).val := le_of_not_gt fun h ↦
      hn ((Set.Finite.mem_toFinset (s.finite_rootCrossingIndices hα hσα)).2 h)
    change extendedLength L (s.nodeValue (s.finiteTruncation F x) (s.child (s.root α) hα n)) = 0
    rw [s.nodeValue_finiteTruncation_eq_one_above_cut x hx F hF hCut _ hn', extendedLength_one]
  rw [hSum]
  exact Finset.sum_le_sum fun n _ ↦ truncatedNodeLength_le s x hx F hF
    (fun v hv ↦ (hCut v hv).le) L (s.child (s.root α) hα n)

/-- The length of a node value is bounded by the source pseudolength,
using convergence of the corresponding row at positive nodes. -/
theorem nodeLength_le_nodePseudolength {σ : Ordinal.{0}} (x : s.Ambient α G)
    (hx : x ∈ s.stageCarrier σ) (L : GroupNorm G)
    (hL : ∀ a b : G, dist a b = L (a⁻¹ * b)) (u : s.Node α) (hu : (s.level u).val ≤ σ) :
    extendedLength L (s.nodeValue x u) ≤ s.nodePseudolength L x u := by
  by_cases hzero : (s.level u).val = 0
  · rw [nodePseudolength, dif_pos hzero]
    exact le_rfl
  · rw [s.nodePseudolength_positive _ _ _ hzero, extendedLength, length_eq_edist_one L hL]
    have hT : Tendsto (fun n : ℕ ↦ edist (s.row x u hzero n) (1 : G)) atTop
        (𝓝 (edist (s.nodeValue x u) 1)) :=
      (s.row_tendsto_nodeValue x u hzero (hx u hzero hu)).edist tendsto_const_nhds
    refine le_of_tendsto hT (Eventually.of_forall fun n ↦ ?_)
    rw [← length_eq_edist_one L hL]
    exact le_iSup (fun i : ℕ ↦ ENNReal.ofReal (L (s.row x u hzero i))) n

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
