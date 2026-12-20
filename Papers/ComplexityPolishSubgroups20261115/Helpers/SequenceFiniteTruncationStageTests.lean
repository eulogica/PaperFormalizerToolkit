module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFiniteTruncationBounds

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Filter Set Topology
open scoped ENNReal OnePoint

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] {α : CountableOrdinal} {σ : Ordinal.{0}}

/-- At every active stage node, the recursive value is continuous
for the genuine intrinsic stage topology. -/
theorem continuous_stageNodeValue (u : s.Node α) (hu : (s.level u).val ≤ σ) :
    @Continuous (s.stageSubgroup (G := G) (α := α) σ) G (s.stageTopology σ)
      inferInstance (fun x ↦ s.nodeValue x.val u) := by
  let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) σ) := s.stageTopology σ
  by_cases hzero : (s.level u).val = 0
  · let z : s.Leaf α := ⟨u, hzero⟩
    simpa only [← s.nodeValue_leaf] using s.continuous_stageLeaf (γ := σ) (G := G) z
  · let a : s.ActiveNode α σ := ⟨u, hzero, hu⟩
    have hc : Continuous (fun x : s.stageSubgroup (G := G) (α := α) σ ↦
        (s.stageToCompatible x).val.2 a (∞ : OnePoint ℕ)) :=
      (continuous_eval_const (∞ : OnePoint ℕ)).comp ((continuous_apply a).comp
        (continuous_snd.comp (continuous_subtype_val.comp s.continuous_stageToCompatible)))
    exact hc

/-- Each active pseudolength is continuous as an extended nonnegative real on the stage. -/
theorem continuous_stageNodePseudolength (L : GroupNorm G)
    (hL : ∀ a b : G, dist a b = L (a⁻¹ * b)) (u : s.Node α) (hu : (s.level u).val ≤ σ) :
    @Continuous (s.stageSubgroup (G := G) (α := α) σ) ℝ≥0∞ (s.stageTopology σ)
      inferInstance (fun x ↦ s.nodePseudolength L x.val u) := by
  let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) σ) := s.stageTopology σ
  by_cases hzero : (s.level u).val = 0
  · have hc := (s.continuous_stageNodeValue (G := G) u hu).edist
      (continuous_const (y := (1 : G)))
    have hEq (x : s.stageSubgroup (G := G) (α := α) σ) :
        s.nodePseudolength L x.val u = edist (s.nodeValue x.val u) 1 := by
      rw [nodePseudolength, dif_pos hzero, length_eq_edist_one L hL]
    simpa only [← hEq] using hc
  · let a : s.ActiveNode α σ := ⟨u, hzero, hu⟩
    have hc := (s.continuous_stageRow (G := G) a).edist
      (continuous_const (y := UniformFun.ofFun (fun _ : ℕ ↦ (1 : G))))
    exact (by
      change Continuous (fun x : s.stageSubgroup (G := G) (α := α) σ ↦
        s.nodePseudolength L x.val u)
      simp_rw [s.rowPseudolength_eq_edist L hL _ u hzero]
      exact hc)

/-- The finite root sum through children below the cutoff is continuous on P_sigma. -/
theorem continuous_stageRootCrossingSum (hσα : σ < α.val) (hα : α.val ≠ 0)
    (L : GroupNorm G) (hL : ∀ a b : G, dist a b = L (a⁻¹ * b)) :
    @Continuous (s.stageSubgroup (G := G) (α := α) σ) ℝ≥0∞ (s.stageTopology σ)
      inferInstance (fun x ↦ ∑ n ∈ (s.finite_rootCrossingIndices hα hσα).toFinset,
        extendedLength L (s.rootRow x.val hα n)) := by
  classical
  let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) σ) := s.stageTopology σ
  apply continuous_finsetSum
  intro n hn
  have hChild : (s.level (s.child (s.root α) hα n)).val < σ :=
    (Set.Finite.mem_toFinset (s.finite_rootCrossingIndices hα hσα)).mp hn
  have hc := (s.continuous_stageNodeValue (G := G) (s.child (s.root α) hα n)
    hChild.le).edist (continuous_const (y := (1 : G)))
  have hEq (x : s.stageSubgroup (G := G) (α := α) σ) :
      extendedLength L (s.rootRow x.val hα n) =
        edist (s.nodeValue x.val (s.child (s.root α) hα n)) 1 :=
    length_eq_edist_one L hL _
  simpa only [hEq] using hc

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
