module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetIntrinsicConvexity
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetSubspaceOpenBorel

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Filter Topology TopologicalSpace
open scoped Uniformity

namespace PolishSubgroup

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [ContinuousSMul ℝ X]
  [IsTopologicalGroup (Multiplicative X)] [PolishSpace (Multiplicative X)]

/-- The intrinsic additive uniformity is Fréchet exactly when its original Polish topology
has an absolutely convex neighborhood basis at zero. -/
theorem intrinsicReal_frechet_iff_absConvexBasis
    (H : PolishSubgroup (Multiplicative X)) (stable : RealScalarStable H.subgroup) :
    let M := realSubmoduleOfStable H.subgroup stable
    let : TopologicalSpace M := H.intrinsicRealTopology stable
    @BanachTree.FrechetSpace M inferInstance inferInstance (H.intrinsicRealUniformity stable) ↔
      (𝓝 (0 : M)).HasBasis (fun U : Set M ↦ U ∈ 𝓝 (0 : M) ∧ AbsConvex ℝ U) id := by
  dsimp only
  let M := realSubmoduleOfStable H.subgroup stable
  let : UniformSpace M := H.intrinsicRealUniformity stable
  let : TopologicalSpace M := H.intrinsicRealTopology stable
  constructor
  · intro hF
    let : LocallyConvexSpace ℝ M := hF.toLocallyConvexSpace
    let : ContinuousSMul ℝ M := hF.toContinuousSMul
    exact nhds_hasBasis_absConvex ℝ M
  · exact H.intrinsicReal_frechet_of_absConvexBasis stable

end PolishSubgroup

section SeparableFrechetAmbient

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X]
  [BanachTree.FrechetSpace X] [SeparableSpace X]

local instance : PolishSpace (Multiplicative X) := by
  let : (𝓤 X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact inferInstanceAs (PolishSpace X)

/-- A real submodule is a Fréchet subspace precisely when its actual additive carrier is a
Polish subgroup with an absolutely convex intrinsic neighborhood basis. -/
-- @node: lem:frechet-absolutely-convex-characterization
theorem frechetSubspace_iff_exists_polishSubgroup_absConvexBasis (Y : Submodule ℝ X) :
    FrechetSubspace Y ↔
      ∃ H : PolishSubgroup (Multiplicative X),
        H.subgroup = Y.toAddSubgroup.toSubgroup ∧
        ∃ stable : RealScalarStable H.subgroup,
          let M := realSubmoduleOfStable H.subgroup stable
          let : TopologicalSpace M := H.intrinsicRealTopology stable
          (𝓝 (0 : M)).HasBasis (fun U : Set M ↦ U ∈ 𝓝 (0 : M) ∧ AbsConvex ℝ U) id := by
  constructor
  · intro hY
    let H := PolishSubgroup.ofFrechetSubspace Y hY
    obtain ⟨stable, hF⟩ := PolishSubgroup.ofFrechetSubspace_isIntrinsicFrechet Y hY
    exact ⟨H, PolishSubgroup.ofFrechetSubspace_subgroup Y hY,
      stable, (H.intrinsicReal_frechet_iff_absConvexBasis stable).1 hF⟩
  · rintro ⟨H, hCarrier, stable, hBasis⟩
    have hM : realSubmoduleOfStable H.subgroup stable = Y := by
      apply Submodule.ext
      intro x
      change Multiplicative.ofAdd x ∈ H.subgroup ↔ x ∈ Y
      rw [hCarrier]
      rfl
    have hF := (H.intrinsicReal_frechet_iff_absConvexBasis stable).2 hBasis
    rw [← hM]
    exact H.intrinsicReal_isFrechetSubspace stable hF

end SeparableFrechetAmbient

end Papers.ComplexityPolishSubgroups20261115
