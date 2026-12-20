module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFiniteTruncationBefore
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFiniteTruncationStageTests
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFiniteTruncationTests

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Filter Set Topology
open scoped ENNReal

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] {α γ : CountableOrdinal}

omit [IsTopologicalGroup G] in
private theorem nodePseudolength_identity (L : GroupNorm G) (u : s.Node α) :
    s.nodePseudolength L (1 : s.Ambient α G) u = 0 := by
  by_cases hzero : (s.level u).val = 0
  · simp [nodePseudolength, hzero, s.nodeValue_one, map_one_eq_zero]
  · rw [s.nodePseudolength_positive _ _ _ hzero]
    simp [row, s.nodeValue_one, map_one_eq_zero]

/-- Every finite neighborhood test family at the summable root contains
truncations approaching all points in a genuine open neighborhood of P_gamma. -/
theorem exists_open_subset_closure_of_finiteTruncation_tests (hγ : 0 < γ.val)
    (hγα : γ.val < α.val) (hα : α.val ≠ 0)
    (L : GroupNorm G) (hL : ∀ a b : G, dist a b = L (a⁻¹ * b))
    (F : Finset (s.Node α)) {ε : ℝ≥0∞} (hε : 0 < ε)
    (V : Set (s.beforeSubgroup (G := G) (α := α) γ.val))
    (hV : ∀ z : s.beforeSubgroup (G := G) (α := α) γ.val,
      z.val ∈ s.summableCarrier (extendedLength L) hα →
      (∑' n : ℕ, extendedLength L (s.rootRow z.val hα n)) < ε →
      (∀ u ∈ F, s.nodePseudolength L z.val u < ε) → z ∈ V) :
    ∃ W : Set (s.stageSubgroup (G := G) (α := α) γ.val),
      @IsOpen _ (s.stageTopology γ.val) W ∧ 1 ∈ W ∧
        ∀ x ∈ W, s.stagePointToBefore x ∈ @closure _ s.beforeProjectiveTopology V := by
  classical
  let P := s.stageSubgroup (G := G) (α := α) γ.val
  let : TopologicalSpace P := s.stageTopology γ.val
  let I := {u : s.Node α // u ∈ F ∧ (s.level u).val ≤ γ.val}
  let J := {u : s.Node α // u ∈ F ∧ γ.val < (s.level u).val}
  let hPositive (u : J) : (s.level u.val).val ≠ 0 := ne_of_gt (zero_le.trans_lt u.property.2)
  let K (u : J) := {n : ℕ // (s.level (s.child u.val (hPositive u) n)).val < γ.val}
  let rootTest (x : P) :=
    ∑ n ∈ (s.finite_rootCrossingIndices hα hγα).toFinset, extendedLength L (s.rootRow x.val hα n)
  let lowTests (u : I) : Set P := {x | s.nodePseudolength L x.val u.val < ε}
  let crossingTests (u : J) (n : K u) : Set P :=
    {x | s.nodePseudolength L x.val (s.child u.val (hPositive u) n.val) < ε}
  refine ⟨{x | rootTest x < ε} ∩ ((⋂ u, lowTests u) ∩ (⋂ u, ⋂ n, crossingTests u n)), ?_, ?_, ?_⟩
  · let : Finite I := (F.finite_toSet.subset (by intro u hu; exact hu.1)).to_subtype
    let : Finite J := (F.finite_toSet.subset (by intro u hu; exact hu.1)).to_subtype
    refine IsOpen.inter (X := P) (isOpen_lt (β := P)
      (s.continuous_stageRootCrossingSum hγα hα L hL) continuous_const)
      (IsOpen.inter (X := P) ?_ ?_)
    · exact isOpen_iInter_of_finite (X := P) fun u ↦ isOpen_lt (β := P)
        (s.continuous_stageNodePseudolength L hL u.val u.property.2) continuous_const
    · apply isOpen_iInter_of_finite (X := P)
      intro u
      let : Finite (K u) := (BanachTree.finite_crossing_child_indices s u.val u.property.2).to_subtype
      exact isOpen_iInter_of_finite (X := P) fun n ↦ isOpen_lt (β := P)
        (s.continuous_stageNodePseudolength L hL (s.child u.val (hPositive u) n.val)
          n.property.le) continuous_const
  · have hRoot : rootTest (1 : P) = 0 := by
      change (∑ n ∈ (s.finite_rootCrossingIndices hα hγα).toFinset,
        extendedLength L (s.nodeValue (1 : s.Ambient α G) (s.child (s.root α) hα n))) = 0
      simp only [s.nodeValue_one, extendedLength_one, Finset.sum_const_zero]
    have hr : rootTest (1 : P) < ε := hRoot.symm ▸ hε
    refine ⟨hr, ⟨mem_iInter.mpr ?_, mem_iInter.mpr ?_⟩⟩
    · intro u
      change s.nodePseudolength L (1 : s.Ambient α G) u.val < ε
      rwa [s.nodePseudolength_identity]
    · intro u
      apply mem_iInter.mpr
      intro n
      change s.nodePseudolength L (1 : s.Ambient α G)
        (s.child u.val (hPositive u) n.val) < ε
      rwa [s.nodePseudolength_identity]
  · intro x hx
    let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
      s.beforeProjectiveTopology
    apply mem_closure_of_tendsto (s.tendsto_finiteTruncationStagePoint_before hγ x)
    apply Eventually.of_forall
    intro E
    let Q : Set (s.Node α) := Subtype.val '' (E : Set {u : s.Node α // (s.level u).val < γ.val})
    have hQ : Q.Finite := E.finite_toSet.image Subtype.val
    have hCut : ∀ u ∈ Q, (s.level u).val < γ.val := by
      rintro _ ⟨u, _, rfl⟩
      exact u.property
    have hTests := s.finiteTruncation_passes_neighborhood_tests hγα hα x.val x.property
      Q hQ hCut (F : Set (s.Node α)) L hL hε hx.1
      (fun u hu hr ↦ mem_iInter.mp hx.2.1 (⟨u, hu, hr⟩ : I))
      (fun u hu hr n hn ↦ mem_iInter.mp (mem_iInter.mp hx.2.2 (⟨u, hu, hr⟩ : J)) ⟨n, hn⟩)
    exact hV (s.stagePointToBefore (s.finiteTruncationStagePoint x E))
      (s.finiteTruncation_mem_summableCarrier hγα hα x.val x.property Q hQ
        (fun u hu ↦ (hCut u hu).le) (extendedLength L) (extendedLength_one L)
        fun _ ↦ ENNReal.ofReal_lt_top) hTests.1 hTests.2

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
