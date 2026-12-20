module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SuccessorBanachRange

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open TopologicalSpace CanonicalModels LimitDifference
open scoped Uniformity

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [BanachTree.FrechetSpace F] [SeparableSpace F]

local instance : PolishSpace (Multiplicative F) := by
  let : (𝓤 F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact inferInstanceAs (PolishSpace F)

/-- Proposition 11.1. The actual successor stage of a Banach subspace of a
separable real Fréchet space has a separable Banach range presentation. -/
-- @node: prop:prop-banachable-successors
lemma banachable_successors (H : PolishSubgroup (Multiplicative F))
    (hH : Nonempty (BanachRangePresentation F (H.subgroup : Set (Multiplicative F))))
    (a : CountableOrdinal) :
    Nonempty (BanachRangePresentation F ((soleckiStage H a.succ).subgroup : Set (Multiplicative F))) := by
  obtain ⟨P⟩ := hH
  let : NormedAddCommGroup P.Carrier := P.instNormedAddCommGroup
  let : NormedSpace ℝ P.Carrier := P.instNormedSpace
  let : CompleteSpace P.Carrier := P.instCompleteSpace
  let : SeparableSpace P.Carrier := P.instSeparableSpace
  have hRange : operatorPolishRange P.embed P.injective = H :=
    PolishSubgroup.eq_of_subgroup_eq _ _ (SetLike.coe_injective P.range_eq)
  rw [← hRange]
  let : NormedAddCommGroup (operatorSuccessorModel P.embed P.injective a) :=
    operatorSuccessorModelNormedGroup P.embed P.injective a
  let : NormedSpace ℝ (operatorSuccessorModel P.embed P.injective a) :=
    operatorSuccessorModelNormedSpace P.embed P.injective a
  let : CompleteSpace (operatorSuccessorModel P.embed P.injective a) :=
    operatorSuccessorModel_complete P.embed P.injective a
  let : SeparableSpace (operatorSuccessorModel P.embed P.injective a) :=
    operatorSuccessorModel_separable P.embed P.injective a
  refine ⟨⟨operatorSuccessorModel P.embed P.injective a,
    operatorSuccessorModelInclusion P.embed P.injective a,
    operatorSuccessorModelInclusion_injective P.embed P.injective a, ?_⟩⟩
  exact congrArg (fun K : PolishSubgroup (Multiplicative F) ↦ (K.subgroup : Set (Multiplicative F)))
    (operatorSuccessorModel_range P.embed P.injective a)

end Papers.ComplexityPolishSubgroups20261115
