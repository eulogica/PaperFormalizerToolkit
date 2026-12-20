module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetIntrinsicLinearRanges
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiIntermediateSubgroups
public import Papers.ComplexityPolishSubgroups20261115.TLemmaFrechetableSolecki

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalGroup (Multiplicative X)] [PolishSpace (Multiplicative X)]

/-- At a successor, apply the first-stage Fréchet theorem inside the preceding
intrinsic Fréchet stage. Both embeddings used in the recursion are real linear,
so the actual range homeomorphisms transport the vector topology. -/
theorem soleckiStage_succ_isIntrinsicFrechet (H : PolishSubgroup (Multiplicative X))
    (hH : H.IsIntrinsicFrechet) (a : CountableOrdinal)
    (ha : (soleckiStage H a).IsIntrinsicFrechet) : (soleckiStage H a.succ).IsIntrinsicFrechet := by
  let B := soleckiStage H a
  let hHB : H.subgroup ≤ B.subgroup := soleckiStage_contains H a
  obtain ⟨stableH, hFH⟩ := hH
  obtain ⟨stableB, hFB⟩ := ha
  let U := realSubmoduleOfStable H.subgroup stableH
  let F := realSubmoduleOfStable B.subgroup stableB
  let : TopologicalSpace U := H.intrinsicRealTopology stableH
  let : PolishSpace U := H.intrinsicRealTopology_polish stableH
  let : IsTopologicalAddGroup U := H.intrinsicRealTopology_addGroup stableH
  let : ContinuousSMul ℝ U := hFH.toContinuousSMul
  let : LocallyConvexSpace ℝ U := hFH.toLocallyConvexSpace
  let : TopologicalSpace F := B.intrinsicRealTopology stableB
  let : PolishSpace (Multiplicative F) := B.intrinsicRealTopology_polish stableB
  let : IsTopologicalAddGroup F := B.intrinsicRealTopology_addGroup stableB
  let : ContinuousSMul ℝ F := hFB.toContinuousSMul
  let f : U →ₗ[ℝ] F :=
    { toFun := fun x ↦ PolishSubgroup.inclusion hHB x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf : Continuous f := PolishSubgroup.continuous_subgroup_inclusion hHB
  have hfi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : F ↦ (z : X)) he)
  let H' : PolishSubgroup (Multiplicative F) := H.inIntermediate B hHB
  let Q := PolishSubgroup.ofContinuousInjectiveLinearMap f hf hfi
  have hQ : H' = Q := by
    apply PolishSubgroup.eq_of_subgroup_eq
    rfl
  have hHF : H'.IsIntrinsicFrechet := hQ.symm ▸ PolishSubgroup.ofContinuousInjectiveLinearMap_isIntrinsicFrechet f hf hfi
  let K := soleckiFirstPolishSubgroup H'
  obtain ⟨stableK, hFK⟩ := isIntrinsicFrechet_soleckiFirst H' hHF
  let V := realSubmoduleOfStable K.subgroup stableK
  let : TopologicalSpace V := K.intrinsicRealTopology stableK
  let : PolishSpace V := K.intrinsicRealTopology_polish stableK
  let : IsTopologicalAddGroup V := K.intrinsicRealTopology_addGroup stableK
  let : ContinuousSMul ℝ V := hFK.toContinuousSMul
  let : LocallyConvexSpace ℝ V := hFK.toLocallyConvexSpace
  let g : V →ₗ[ℝ] X := F.subtype.comp V.subtype
  have hg : Continuous g := by
    have hF : Continuous (fun x : F ↦ (x : X)) := B.continuous_inclusion
    have hV : Continuous (fun x : V ↦ (x : F)) := K.continuous_inclusion
    exact hF.comp hV
  have hgi : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
  let S := PolishSubgroup.ofContinuousInjectiveLinearMap g hg hgi
  have hS : soleckiStage H a.succ = S := by
    apply PolishSubgroup.eq_of_subgroup_eq
    rw [soleckiStage_succ_subgroup_eq_firstInIntermediate H a hHB]
    ext x
    change (∃ y : B.subgroup, y ∈ K.subgroup ∧ (y : Multiplicative X) = x) ↔
      ∃ y : V, Multiplicative.ofAdd (g y) = x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
  rw [hS]
  exact PolishSubgroup.ofContinuousInjectiveLinearMap_isIntrinsicFrechet g hg hgi

end Papers.ComplexityPolishSubgroups20261115
