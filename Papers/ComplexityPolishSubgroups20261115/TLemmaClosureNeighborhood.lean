module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFiniteTruncationClosure
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFiniteTruncationRootBasis
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLengthStagePolish

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Filter Set Topology SequenceGroups

variable (s : CofinalSystem) {G : Type*} [NormedCommGroup G]
  [CompleteSpace G] [SecondCountableTopology G] {α γ : CountableOrdinal}

namespace SequenceGroups.CofinalSystem

theorem summableRoot_subgroup_le_before (hγα : γ.val < α.val) (hα : α.val ≠ 0) :
    (s.summableRootPolishSubgroup (G := G) hα).subgroup ≤ s.beforeSubgroup γ.val := by
  intro x hx
  have hx' : x ∈ ((s.summableRootPolishSubgroup (G := G) hα).subgroup : Set (s.Ambient α G)) := hx
  rw [s.summableRootPolishSubgroup_carrier] at hx'
  exact (s.mem_beforeSubgroup x γ.val).mpr
    (s.stageCarrier_subset_before γ.val (s.stageCarrier_antitone hγα.le hx'.1))

omit [CompleteSpace G] [SecondCountableTopology G] in
theorem stage_subgroup_le_before :
    s.stageSubgroup (G := G) (α := α) γ.val ≤ s.beforeSubgroup γ.val :=
  fun x hx ↦ (s.stagePointToBefore (⟨x, hx⟩ : s.stageSubgroup γ.val)).property

end SequenceGroups.CofinalSystem

/-- Every intrinsic identity neighborhood of the summable subgroup has
closure, in the genuine strict-before stage, containing a genuine
identity neighborhood of the next stage. -/
-- @node: lem:lemma-closure-neighborhood
lemma closure_neighborhood (hγ : 0 < γ.val) (hγα : γ.val < α.val) :
    let hα : α.val ≠ 0 := ne_of_gt (zero_le.trans_lt hγα)
    let S := s.summableRootPolishSubgroup (G := G) hα
    let P := s.exactStagePolishSubgroup (G := G) (α := α) (γ := γ.val)
    let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)
    ∀ V : Set S.subgroup, @IsOpen _ S.topology V → 1 ∈ V →
      ∃ W : Set P.subgroup, @IsOpen _ P.topology W ∧ 1 ∈ W ∧
        ∀ x ∈ W, PolishSubgroup.inclusion
          (s.stage_subgroup_le_before (G := G) (α := α) (γ := γ)) x ∈
            @closure _ B.topology
              (PolishSubgroup.inclusion (s.summableRoot_subgroup_le_before hγα hα) '' V) := by
  dsimp only
  let hα : α.val ≠ 0 := ne_of_gt (zero_le.trans_lt hγα)
  let S := s.summableRootPolishSubgroup (G := G) hα
  let B := s.beforeSubgroup (G := G) (α := α) γ.val
  let f : S.subgroup →* B :=
    PolishSubgroup.inclusion (H := S)
      (K := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ))
      (s.summableRoot_subgroup_le_before hγα hα)
  intro V hV hOne
  have hVnhds : V ∈ @nhds _ S.topology 1 := @IsOpen.mem_nhds _ S.topology 1 V hV hOne
  obtain ⟨F, ε, hε, hTests⟩ := s.exists_finite_summableRootTests_subset_nhds_one hα V hVnhds
  apply s.exists_open_subset_closure_of_finiteTruncation_tests hγ hγα hα
    (normGroupNorm G) dist_eq_norm_inv_mul F hε (f '' V)
  intro z hz hLen hNodes
  have hzS : z.val ∈ S.subgroup := by
    change z.val ∈ ((s.summableRootPolishSubgroup (G := G) hα).subgroup : Set (s.Ambient α G))
    rw [s.summableRootPolishSubgroup_carrier (G := G) hα]
    exact hz
  let w : S.subgroup := ⟨z.val, hzS⟩
  exact ⟨w, hTests w hLen hNodes, Subtype.ext rfl⟩

end Papers.ComplexityPolishSubgroups20261115
