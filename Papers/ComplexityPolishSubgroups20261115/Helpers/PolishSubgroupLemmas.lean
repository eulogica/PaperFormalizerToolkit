module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OrbitPointclassRestriction
public import Papers.ComplexityPolishSubgroups20261115.Foundations.DualDifferenceCollapse

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.PotentialOrbitComplexity

open Set Filter TopologicalSpace MulAction BorelHierarchy VaughtTransforms
open scoped Ordinal

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [tX : TopologicalSpace X] [PolishSpace X] [MulAction G X] [ContinuousSMul G X]

theorem residual_isDifferencePi_orbit (α : CountableOrdinal) (hα : 2 ≤ α.val)
    (hPotential : PotentialComplexity.DifferencePi α.val (orbitRelation (G := G) (X := X))) :
    {x : X | IsDifferencePi X α.val (orbit G x)} ∈ residual X := by
  obtain ⟨t, hPolish, hBorel, hRelation⟩ := hPotential
  let _ : TopologicalSpace X := tX
  have hSlices := @exists_residual_continuous_slices G X _ _ _ _ tX _ _ _ t hPolish hBorel
  obtain ⟨W, hWG, hGood, hSlice⟩ := hSlices
  let := upgradeIsCompletelyMetrizable X
  have h1 : 1 ≤ α.val := le_trans (by norm_num) hα
  refine mem_of_superset hGood fun x ⟨hxW, hxStar⟩ ↦ ?_
  have hRel := @IsDifferencePi.preimage W (X × X) _ (@instTopologicalSpaceProd X X t t)
    α.val (orbitRelation (G := G) (X := X))
    hRelation (fun y ↦ (x, y.val)) (hSlice ⟨x, hxW⟩)
  obtain ⟨D, ⟨B, C, hB, hC, rfl⟩, hEq⟩ := IsDifferencePi.exists_ambient hRel
  have hTrace : orbit G x ∩ W = (Cᶜ ∩ B) ∩ W := by
    have he : (B \ C) ∩ W = orbit G x ∩ W := inter_eq_of_subtype_preimage hEq
    simpa only [sdiff_eq, inter_comm B Cᶜ] using he.symm
  have hOrbit := orbit_eq_delta_inter_star_of_trace hxStar hTrace
  have hPositive : IsPi X α.val (star (univ : Set G) (B ∩ W)) :=
    isPi_star α h1 _ isOpen_univ univ_nonempty _ (hB.inter_isGδ_of_two_le hα hWG)
  have hNegative : IsPi X α.val (delta (univ : Set G) Cᶜ)ᶜ := by
    simpa only [IsPi, compl_compl] using
      isSigma_delta α h1 (univ : Set G) isOpen_univ univ_nonempty Cᶜ hC
  change IsDifferencePi X α.val (orbit G x)
  refine ⟨_, _, hPositive, hNegative, ?_⟩
  simpa only [sdiff_eq, compl_compl, inter_comm] using hOrbit

theorem residual_isPi_or_isSigma_orbit_of_dualDifference (α : CountableOrdinal) (hα : 3 ≤ α.val)
    (hPotential : PotentialComplexity.DifferencePi α.val (orbitRelation (G := G) (X := X))ᶜ) :
    {x : X | IsPi X α.val (orbit G x) ∨ IsSigma X α.val (orbit G x)} ∈ residual X := by
  obtain ⟨t, hPolish, hBorel, hRelation⟩ := hPotential
  let _ : TopologicalSpace X := tX
  have hSlices := @exists_residual_continuous_slices G X _ _ _ _ tX _ _ _ t hPolish hBorel
  obtain ⟨W, hWG, hGood, hSlice⟩ := hSlices
  let := upgradeIsCompletelyMetrizable X
  have h1 : 1 ≤ α.val := le_trans (by norm_num) hα
  have hTwoThree : (2 : Ordinal.{0}) ≤ 3 := by
    exact_mod_cast (show (2 : ℕ) ≤ 3 by decide)
  have h2 : 2 ≤ α.val := hTwoThree.trans hα
  refine mem_of_superset hGood fun x ⟨hxW, hxStar⟩ ↦ ?_
  have hRel := @IsDifferencePi.preimage W (X × X) _ (@instTopologicalSpaceProd X X t t)
    α.val (orbitRelation (G := G) (X := X))ᶜ
    hRelation (fun y ↦ (x, y.val)) (hSlice ⟨x, hxW⟩)
  obtain ⟨D, hD, hEq⟩ := IsDifferencePi.exists_ambient hRel
  have hComp : ((Subtype.val : W → X) ⁻¹' Dᶜ) = Subtype.val ⁻¹' orbit G x := by
    have he : ((Subtype.val : W → X) ⁻¹' D) = Subtype.val ⁻¹' (orbit G x)ᶜ := hEq
    simpa only [preimage_compl, compl_compl] using congrArg compl he
  obtain ⟨A, B, hA, hB, hAB⟩ := (dualDifferencePi_iff_union α.val Dᶜ).mp
    (by simpa only [compl_compl] using hD)
  have hTrace : orbit G x ∩ W = (A ∪ B) ∩ W := by
    rw [← hAB]
    exact (inter_eq_of_subtype_preimage hComp).symm
  change IsPi X α.val (orbit G x) ∨ IsSigma X α.val (orbit G x)
  rcases orbit_eq_delta_or_star_of_trace hxStar hTrace with hDelta | hStar
  · right
    rw [hDelta]
    exact isSigma_delta α h1 _ isOpen_univ univ_nonempty _ (hA.inter_isGδ_of_three_le hα hWG)
  · left
    rw [hStar]
    exact isPi_star α h1 _ isOpen_univ univ_nonempty _ (hB.inter_isGδ_of_two_le h2 hWG)

/-- Proposition 3.1, for the actual orbit relation of a continuous Polish group action. -/
-- @node: prop:proposition-hkl
theorem proposition_hkl (α : CountableOrdinal) :
    (2 ≤ α.val → PotentialComplexity.Pi α.val (orbitRelation (G := G) (X := X)) →
      {x : X | IsPi X α.val (orbit G x)} ∈ residual X) ∧
    (3 ≤ α.val → PotentialComplexity.Sigma α.val (orbitRelation (G := G) (X := X)) →
      {x : X | IsSigma X α.val (orbit G x)} ∈ residual X) ∧
    (2 ≤ α.val → PotentialComplexity.DifferencePi α.val (orbitRelation (G := G) (X := X)) →
      {x : X | IsDifferencePi X α.val (orbit G x)} ∈ residual X) ∧
    (3 ≤ α.val → PotentialComplexity.DifferencePi α.val (orbitRelation (G := G) (X := X))ᶜ →
      {x : X | IsPi X α.val (orbit G x) ∨ IsSigma X α.val (orbit G x)} ∈ residual X) :=
  ⟨residual_isPi_orbit α, residual_isSigma_orbit α, residual_isDifferencePi_orbit α,
    residual_isPi_or_isSigma_orbit_of_dualDifference α⟩

end Papers.ComplexityPolishSubgroups20261115.PotentialOrbitComplexity
