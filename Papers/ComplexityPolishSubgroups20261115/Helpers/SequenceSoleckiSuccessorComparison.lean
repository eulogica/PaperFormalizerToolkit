module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiIntermediateCriterion
public import Papers.ComplexityPolishSubgroups20261115.TLemmaClosureNeighborhood
public import Papers.ComplexityPolishSubgroups20261115.TLemmaConstructElement

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology BorelHierarchy
open scoped Ordinal

variable {G : Type*} [NormedCommGroup G] [CompleteSpace G] [SecondCountableTopology G]
  (s : CofinalSystem) {α γ : CountableOrdinal}

/-- The relative Pi₃ bound in the intrinsic topology on the literal
strict-before subgroup, transported from its closed projective model. -/
theorem isPi_three_stage_in_exactBefore :
    @IsPi (s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)).subgroup
      (s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)).topology 3
      {x | (x : s.Ambient α G) ∈ s.stageSubgroup γ.val} := by
  let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)
  let _ : TopologicalSpace B.subgroup := B.topology
  let P := s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)
  let e : B.subgroup ≃ₜ P := s.beforeProjectiveHomeomorph
  have h := (s.isPi_three_stageCarrier_in_beforeProjective
      (G := G) (α := α) (γ := γ)).preimage e.continuous
  have heq : e ⁻¹' {z : P | s.beforeProjection z ∈ s.stageCarrier γ.val} =
      {x : B.subgroup | (x : s.Ambient α G) ∈ s.stageSubgroup γ.val} := by
    ext x
    exact (s.mem_stageSubgroup (x : s.Ambient α G) γ.val).symm
  rwa [heq] at h

/-- Inside a positive interior level, the exact first stage is the inclusive
level for any Polish source between the summable subgroup and a later
strict-before subgroup. The smaller source supplies the density and closure. -/
theorem firstInIntermediate_eq_inclusive_of_summable_sandwich
    {δ : Ordinal.{0}} (hγ : 0 < γ.val) (hγα : γ.val < α.val) (hγδ : γ.val < δ) (hα : α.val ≠ 0)
    (N : PolishSubgroup (s.Ambient α G))
    (hSN : (s.summableRootPolishSubgroup (G := G) hα).subgroup ≤ N.subgroup)
    (hNb : N.subgroup ≤ s.beforeSubgroup δ)
    (hNB : N.subgroup ≤ (s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)).subgroup) :
    firstInIntermediate N (s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)) hNB =
      s.stageSubgroup γ.val := by
  let S := s.summableRootPolishSubgroup (G := G) hα
  let P := s.exactStagePolishSubgroup (G := G) (α := α) (γ := γ.val)
  let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)
  let _ : TopologicalSpace S.subgroup := S.topology
  let _ : TopologicalSpace N.subgroup := N.topology
  let _ : TopologicalSpace P.subgroup := P.topology
  let _ : TopologicalSpace B.subgroup := B.topology
  have hPB : P.subgroup ≤ B.subgroup := s.stage_subgroup_le_before
  have hNP : N.subgroup ≤ P.subgroup := by
    intro x hx
    apply (s.mem_stageSubgroup x γ.val).2
    exact (s.mem_beforeCarrier_iff x δ).1 ((s.mem_beforeSubgroup x δ).1 (hNb hx)) γ.val hγδ
  have hDense : Dense {x : P.subgroup | (x : s.Ambient α G) ∈ N.subgroup} := by
    exact ((construct_element (G := G) s hγα).2).mono fun _ hx ↦ hSN hx
  have hClosure (V : Set N.subgroup) (hV : IsOpen V) (hOne : 1 ∈ V) :
      ∃ W : Set P.subgroup, IsOpen W ∧ 1 ∈ W ∧
        ∀ x ∈ W, PolishSubgroup.inclusion hPB x ∈ closure (PolishSubgroup.inclusion hNB '' V) := by
    let U : Set S.subgroup := PolishSubgroup.inclusion hSN ⁻¹' V
    have hU : IsOpen U := hV.preimage (PolishSubgroup.continuous_subgroup_inclusion hSN)
    have hUOne : 1 ∈ U := by
      change PolishSubgroup.inclusion hSN 1 ∈ V
      rwa [map_one]
    obtain ⟨W, hW, hWOne, hWcl⟩ := closure_neighborhood (G := G) s hγ hγα U hU hUOne
    refine ⟨W, hW, hWOne, fun x hx ↦ ?_⟩
    apply closure_mono ?_ (hWcl x hx)
    rintro _ ⟨z, hz, hzEq⟩
    refine ⟨PolishSubgroup.inclusion hSN z, hz, ?_⟩
    exact (Subtype.ext rfl).trans hzEq
  exact firstInIntermediate_eq_of_closure_neighborhoods N P B hNP hPB hDense hClosure
    s.isPi_three_stage_in_exactBefore

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
