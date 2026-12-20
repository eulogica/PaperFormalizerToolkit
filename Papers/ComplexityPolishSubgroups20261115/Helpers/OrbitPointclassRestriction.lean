module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OrbitTraceTransforms
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiConsequences
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BaireRestriction
public import Papers.ComplexityPolishSubgroups20261115.Foundations.CosetPointclasses
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRelativeExtension
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBounds
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter TopologicalSpace MulAction
open scoped Ordinal

namespace BorelHierarchy

variable {X : Type*} [TopologicalSpace X]

theorem isPi_two_of_isGδ {W : Set X} (hW : IsGδ W) : IsPi X 2 W := by
  obtain ⟨U, hU, rfl⟩ := hW.eq_iInter_nat
  change IsSigma X 2 (⋂ n, U n)ᶜ
  rw [compl_iInter]
  exact IsSigma.lowerUnion (fun _ ↦ 1) (fun n ↦ (U n)ᶜ)
    (fun _ ↦ ⟨zero_lt_one, by norm_num⟩)
    (fun n ↦ by simpa only [compl_compl] using IsSigma.openSet (hU n))

theorem IsPi.inter_isGδ_of_two_le {X : Type*} [PseudoMetricSpace X] {α : Ordinal.{0}}
    (hα : 2 ≤ α) {A W : Set X} (hA : IsPi X α A) (hW : IsGδ W) :
    IsPi X α (A ∩ W) := by
  have hTwo : (0 : Ordinal.{0}) < 2 := by norm_num
  exact hA.inter_of_pos (hTwo.trans_le hα) ((isPi_two_of_isGδ hW).mono hTwo hα)

theorem IsSigma.inter_isGδ_of_three_le {X : Type*} [PseudoMetricSpace X] {α : Ordinal.{0}}
    (hα : 3 ≤ α) {A W : Set X} (hA : IsSigma X α A) (hW : IsGδ W) :
    IsSigma X α (A ∩ W) := by
  have hTwo : (0 : Ordinal.{0}) < 2 := by norm_num
  have hTwoThree : (2 : Ordinal.{0}) < 3 := by
    exact_mod_cast (show (2 : ℕ) < 3 by decide)
  have hlt : (2 : Ordinal.{0}) < α := hTwoThree.trans_le hα
  have hOne : 1 < α := lt_trans (by norm_num) hlt
  obtain ⟨F, q, hF, rfl⟩ := hA.exists_iUnion_lowerPi hOne
  rw [iUnion_inter]
  refine IsSigma.iUnion_lowerPi (hTwo.trans hlt) (fun n ↦ F n ∩ W)
    (fun n ↦ max (q n) 2) (fun n ↦ ⟨hTwo.trans_le (le_max_right _ _),
      max_lt (hF n).2.1 hlt, ?_⟩)
  exact IsPi.inter_isGδ_of_two_le (le_max_right _ _)
    ((hF n).2.2.mono (hF n).1 (le_max_left _ _)) hW

end BorelHierarchy

namespace PotentialOrbitComplexity

open BorelHierarchy VaughtTransforms

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [tX : TopologicalSpace X] [PolishSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The orbit relation on the same carrier for all choices of topology. -/
def orbitRelation : Set (X × X) := {p | p.2 ∈ orbit G p.1}

theorem exists_residual_continuous_slices
    (t : TopologicalSpace X) (hPolish : @PolishSpace X t) (hBorel : @borel X t = @borel X tX) :
    ∃ W : Set X, @IsGδ X tX W ∧ (W ∩ star (univ : Set G) W) ∈ @residual X tX ∧
      ∀ x : W, @Continuous W (X × X) (induced Subtype.val tX)
        (@instTopologicalSpaceProd X X t t) (fun y ↦ (x.val, y.val)) := by
  let _ : TopologicalSpace X := tX
  have hId := PotentialComplexity.measurable_identity_of_borel_eq tX t hBorel
  have hBaire : @BaireSpace X tX := inferInstance
  have hCountable : @SecondCountableTopology X t := @PolishSpace.toSecondCountableTopology X t hPolish
  have hRestriction := @exists_dense_isGδ_continuousOn_of_measurable
    X X tX t hBaire hCountable (@borel X tX) (@borel X t)
    (@BorelSpace.mk X tX (@borel X tX) rfl) (@BorelSpace.mk X t (@borel X t) rfl) (@id X) hId
  obtain ⟨W, hWG, hWD, hcont⟩ := hRestriction
  obtain ⟨hStarG, hStarD⟩ := isGδ_dense_star_univ (G := G) hWG hWD
  refine ⟨W, hWG, inter_mem (residual_of_dense_Gδ hWG hWD)
    (residual_of_dense_Gδ hStarG hStarD), fun x ↦ ?_⟩
  have hVal : @Continuous W X (induced Subtype.val tX) t Subtype.val :=
    @ContinuousOn.domRestrict X X tX t (@id X) W hcont
  let _ : TopologicalSpace W := induced Subtype.val tX
  let _ : TopologicalSpace X := t
  exact (continuous_const : Continuous (fun _ : W ↦ x.val)).prodMk hVal

omit tX [PolishSpace X] in
theorem inter_eq_of_subtype_preimage {W A B : Set X}
    (h : ((Subtype.val : W → X) ⁻¹' A) = Subtype.val ⁻¹' B) : A ∩ W = B ∩ W := by
  ext x
  constructor
  · intro hx
    have hA : (⟨x, hx.2⟩ : W) ∈ Subtype.val ⁻¹' A := hx.1
    rw [h] at hA
    exact ⟨hA, hx.2⟩
  · intro hx
    have hB : (⟨x, hx.2⟩ : W) ∈ Subtype.val ⁻¹' B := hx.1
    rw [← h] at hB
    exact ⟨hB, hx.2⟩

theorem residual_isSigma_orbit (α : CountableOrdinal) (hα : 3 ≤ α.val)
    (hPotential : PotentialComplexity.Sigma α.val (orbitRelation (G := G) (X := X))) :
    {x : X | IsSigma X α.val (orbit G x)} ∈ residual X := by
  obtain ⟨t, hPolish, hBorel, hRelation⟩ := hPotential
  let _ : TopologicalSpace X := tX
  have hSlices := @exists_residual_continuous_slices G X _ _ _ _ tX _ _ _ t hPolish hBorel
  obtain ⟨W, hWG, hGood, hSlice⟩ := hSlices
  let := upgradeIsCompletelyMetrizable X
  refine mem_of_superset hGood fun x ⟨hxW, hxStar⟩ ↦ ?_
  have hRel := @IsSigma.preimage W (X × X) _ (@instTopologicalSpaceProd X X t t)
    α.val (orbitRelation (G := G) (X := X))
    hRelation (fun y ↦ (x, y.val)) (hSlice ⟨x, hxW⟩)
  obtain ⟨A, hA, hEq⟩ := IsSigma.exists_ambient hRel
  have hTrace : A ∩ W = orbit G x ∩ W := inter_eq_of_subtype_preimage hEq
  have hSmall : A ∩ W ⊆ orbit G x := by rw [hTrace]; exact inter_subset_left
  have hStar := mem_star_univ_of_orbit_trace hxStar hTrace.symm.subset
  have hOrbit := delta_univ_eq_orbit hSmall (mem_delta_univ_of_mem_star_univ hStar)
  change IsSigma X α.val (orbit G x)
  rw [← hOrbit]
  exact isSigma_delta α (le_trans (by norm_num) hα) _ isOpen_univ univ_nonempty _
    (hA.inter_isGδ_of_three_le hα hWG)

theorem residual_isPi_orbit (α : CountableOrdinal) (hα : 2 ≤ α.val)
    (hPotential : PotentialComplexity.Pi α.val (orbitRelation (G := G) (X := X))) :
    {x : X | IsPi X α.val (orbit G x)} ∈ residual X := by
  obtain ⟨t, hPolish, hBorel, hRelation⟩ := hPotential
  let _ : TopologicalSpace X := tX
  have hSlices := @exists_residual_continuous_slices G X _ _ _ _ tX _ _ _ t hPolish hBorel
  obtain ⟨W, hWG, hGood, hSlice⟩ := hSlices
  let := upgradeIsCompletelyMetrizable X
  refine mem_of_superset hGood fun x ⟨hxW, hxStar⟩ ↦ ?_
  have hRel := @IsPi.preimage W (X × X) _ (@instTopologicalSpaceProd X X t t)
    α.val (orbitRelation (G := G) (X := X))
    hRelation (fun y ↦ (x, y.val)) (hSlice ⟨x, hxW⟩)
  obtain ⟨A, hA, hEq⟩ := IsPi.exists_ambient hRel
  have hTrace : A ∩ W = orbit G x ∩ W := inter_eq_of_subtype_preimage hEq
  have hSmall : A ∩ W ⊆ orbit G x := by rw [hTrace]; exact inter_subset_left
  have hStar := mem_star_univ_of_orbit_trace hxStar hTrace.symm.subset
  have hOrbit := star_univ_eq_orbit hSmall hStar
  change IsPi X α.val (orbit G x)
  rw [← hOrbit]
  exact isPi_star α (le_trans (by norm_num) hα) _ isOpen_univ univ_nonempty _
    (hA.inter_isGδ_of_two_le hα hWG)

end PotentialOrbitComplexity
end Papers.ComplexityPolishSubgroups20261115
