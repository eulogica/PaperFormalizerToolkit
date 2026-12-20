module
public import Papers.PedersenFellMooreRanks.Helpers.UnitarySchur
public import Papers.PedersenFellMooreRanks.Helpers.FiniteMultiplicityRankBound
public import Papers.PedersenFellMooreRanks.Helpers.IntegratedIntertwiners

/-! # TwoIrreducibleIntegratedRanks

Paper-owned proof helpers for the first-family Fell rank; no new literature axioms.
-/

@[expose] public section

universe u


namespace Papers.PedersenFellMooreRanks
open scoped InnerProductSpace

variable {G : Type u} [Group G] [TopologicalSpace G]

-- @node: helper:nonzero-irreducible-intertwiner-injective
/-- For a finite-dimensional unitary representation [that is irreducible](hyp:hπ), if
[a continuous linear map into another unitary representation](hyp:U) [is nonzero](hyp:hU)
and [commutes with the group actions](hyp:hUi), then [the map is injective](goal). -/
lemma nonzero_irreducible_intertwiner_injective
    (π δ : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H]
    (hπ : π.IsIrreducible) (U : π.H →L[ℂ] δ.H) (hU : U ≠ 0)
    (hUi : ∀ g ξ, U (π.op g ξ) = δ.op g (U ξ)) : Function.Injective U := by
  let : (unitaryToCont π).toRepresentation.IsIrreducible :=
    toAlgebraicRepresentation_isIrreducible π hπ
  have hmem := (Classical.choose_spec (intertwinerSpace_exists π δ) U).mpr hUi
  let a := intertwinerSpaceAlgebraicEquiv π δ ⟨U, hmem⟩
  have ha : a ≠ 0 := by
    intro hz
    have hz' := (intertwinerSpaceAlgebraicEquiv π δ).injective
      (hz.trans (map_zero (intertwinerSpaceAlgebraicEquiv π δ)).symm)
    exact hU (congrArg Subtype.val hz')
  exact (Representation.IsIrreducible.injective_or_eq_zero a).resolve_right ha

-- @node: helper:inequivalent-intertwiners-adjoint-comp-eq-zero
/-- If two finite-dimensional unitary representations [are each irreducible](hyp:hπ,hρ)
and [are not unitarily equivalent](hyp:hne), and continuous linear maps from them into a
common representation [commute with the respective group actions](hyp:hUi,hVi), then
[composing the first map with the adjoint of the second gives the zero map](goal). -/
lemma inequivalent_intertwiners_adjoint_comp_eq_zero
    (π ρ δ : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ ρ.H]
    (hπ : π.IsIrreducible) (hρ : ρ.IsIrreducible)
    (hne : ¬ GroupRepresentationUnitaryEquivalent G π ρ)
    (U : π.H →L[ℂ] δ.H) (V : ρ.H →L[ℂ] δ.H)
    (hUi : ∀ g ξ, U (π.op g ξ) = δ.op g (U ξ))
    (hVi : ∀ g η, V (ρ.op g η) = δ.op g (V η)) : V.adjoint.comp U = 0 := by
  have hVmem := (Classical.choose_spec (intertwinerSpace_exists ρ δ) V).mpr hVi
  have hVad := (Classical.choose_spec (intertwinerSpace_exists δ ρ) V.adjoint).mp
    (intertwiner_adjoint_mem ρ δ V hVmem)
  by_contra hnonzero
  apply hne
  apply groupUnitaryEquivalent_of_nonzero_intertwiner π ρ hπ hρ
    (V.adjoint.comp U) hnonzero
  intro g ξ
  change V.adjoint (U (π.op g ξ)) = ρ.op g (V.adjoint (U ξ))
  rw [hUi, hVad]

-- @node: helper:two-irreducible-intertwiners-add-injective
/-- If two finite-dimensional unitary representations [are each irreducible](hyp:hπ,hρ)
and [are not unitarily equivalent](hyp:hne), and maps from them into a common unitary
representation [are both nonzero](hyp:hU,hV) and [commute with the respective group
actions](hyp:hUi,hVi), then [the map sending a pair of vectors to the sum of their two
images is injective](goal). -/
lemma two_irreducible_intertwiners_add_injective
    (π ρ δ : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ ρ.H]
    (hπ : π.IsIrreducible) (hρ : ρ.IsIrreducible)
    (hne : ¬ GroupRepresentationUnitaryEquivalent G π ρ)
    (U : π.H →L[ℂ] δ.H) (V : ρ.H →L[ℂ] δ.H) (hU : U ≠ 0) (hV : V ≠ 0)
    (hUi : ∀ g ξ, U (π.op g ξ) = δ.op g (U ξ))
    (hVi : ∀ g η, V (ρ.op g η) = δ.op g (V η)) :
    Function.Injective (fun v : π.H × ρ.H ↦ U v.1 + V v.2) := by
  let W := U.toLinearMap.coprod V.toLinearMap
  change Function.Injective W
  apply (injective_iff_map_eq_zero W).mpr
  intro v hv
  have hcomp := inequivalent_intertwiners_adjoint_comp_eq_zero π ρ δ hπ hρ hne U V hUi hVi
  have horth : ⟪V v.2, U v.1⟫_ℂ = 0 := by
    rw [← V.adjoint_inner_right]
    have hz := congrArg (fun T : π.H →L[ℂ] ρ.H ↦ T v.1) hcomp
    simpa using congrArg (fun x : ρ.H ↦ ⟪v.2, x⟫_ℂ) hz
  have hVV : ⟪V v.2, V v.2⟫_ℂ = 0 := by
    have hi := congrArg (fun w : δ.H ↦ ⟪V v.2, w⟫_ℂ) hv
    change ⟪V v.2, U v.1 + V v.2⟫_ℂ = ⟪V v.2, 0⟫_ℂ at hi
    simpa only [inner_add_right, horth, zero_add, inner_zero_right] using hi
  have hV0 : V v.2 = 0 := inner_self_eq_zero.mp hVV
  have hU0 : U v.1 = 0 := by
    change U v.1 + V v.2 = 0 at hv
    simpa only [hV0, add_zero] using hv
  apply Prod.ext
  · exact (nonzero_irreducible_intertwiner_injective π δ hπ U hU hUi)
      (hU0.trans (map_zero U).symm)
  · exact (nonzero_irreducible_intertwiner_injective ρ δ hρ V hV hVi)
      (hV0.trans (map_zero V).symm)

-- @node: helper:finrank-range-add-le-of-intertwining-embedding
/-- For linear operators on three finite-dimensional spaces over the same field, if
[a linear map from the product of the first two spaces into the third is injective](hyp:hU)
and [applying the third operator after this map equals applying the first two operators
componentwise before it](hyp:hintertwine), then [the sum of the first two range dimensions
is at most the third range dimension](goal). -/
lemma finrank_range_add_le_of_intertwining_embedding
    {K E F H : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup H] [Module K H]
    [FiniteDimensional K E] [FiniteDimensional K F] [FiniteDimensional K H]
    (T : E →ₗ[K] E) (S : F →ₗ[K] F) (D : H →ₗ[K] H)
    (U : E × F →ₗ[K] H) (hU : Function.Injective U)
    (hintertwine : ∀ v, D (U v) = U (T v.1, S v.2)) :
    Module.finrank K (LinearMap.range T) + Module.finrank K (LinearMap.range S) ≤
      Module.finrank K (LinearMap.range D) := by
  classical
  let R := LinearMap.range T
  let Q := LinearMap.range S
  let inc : R × Q →ₗ[K] E × F := R.subtype.prodMap Q.subtype
  let V := U.comp inc
  have hVrange (v : R × Q) : V v ∈ LinearMap.range D := by
    obtain ⟨x, hx⟩ := v.1.property
    obtain ⟨y, hy⟩ := v.2.property
    refine ⟨U (x,y), ?_⟩
    rw [hintertwine]
    change U (T x, S y) = U (v.1.1, v.2.1)
    rw [hx,hy]
  let W := V.codRestrict (LinearMap.range D) hVrange
  have hinc : Function.Injective inc := by
    intro v w hvw
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst hvw)
    · exact Subtype.ext (congrArg Prod.snd hvw)
  have hW : Function.Injective W := by
    intro v w hvw
    exact hinc (hU (congrArg Subtype.val hvw))
  have hdim := LinearMap.finrank_le_finrank_of_injective hW
  simpa only [Module.finrank_prod, R, Q] using hdim

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:two-irreducibles-integrated-finrank-add-le
/-- If two finite-dimensional unitary representations [are each irreducible](hyp:hπ,hρ)
and [are not unitarily equivalent](hyp:hne), and maps from them into a third
finite-dimensional unitary representation [are both nonzero](hyp:hU,hV) and [commute with
the respective group actions](hyp:hUi,hVi), then [for any element of the group algebra,
the sum of its integrated operator range dimensions in the first two representations
is at most its integrated operator range dimension in the third](goal). -/
lemma two_irreducibles_integrated_finrank_add_le
    (π ρ δ : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ ρ.H] [FiniteDimensional ℂ δ.H]
    (hπ : π.IsIrreducible) (hρ : ρ.IsIrreducible)
    (hne : ¬ GroupRepresentationUnitaryEquivalent G π ρ)
    (U : π.H →L[ℂ] δ.H) (V : ρ.H →L[ℂ] δ.H) (hU : U ≠ 0) (hV : V ≠ 0)
    (hUi : ∀ g ξ, U (π.op g ξ) = δ.op g (U ξ))
    (hVi : ∀ g η, V (ρ.op g η) = δ.op g (V η)) (a : GroupAlgebra G) :
    Module.finrank ℂ (LinearMap.range ((groupIntegratedRepresentation G π).ρ a).toLinearMap) +
      Module.finrank ℂ (LinearMap.range ((groupIntegratedRepresentation G ρ).ρ a).toLinearMap) ≤
      Module.finrank ℂ (LinearMap.range ((groupIntegratedRepresentation G δ).ρ a).toLinearMap) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let W := U.toLinearMap.coprod V.toLinearMap
  apply finrank_range_add_le_of_intertwining_embedding _ _ _ W
    (two_irreducible_intertwiners_add_injective π ρ δ hπ hρ hne U V hU hV hUi hVi)
  intro v
  change (groupIntegratedRepresentation G δ).ρ a (U v.1 + V v.2) =
    U ((groupIntegratedRepresentation G π).ρ a v.1) +
      V ((groupIntegratedRepresentation G ρ).ρ a v.2)
  rw [map_add]
  exact congrArg₂ (fun x y : δ.H ↦ x+y)
    (congrArg (fun T : π.H →L[ℂ] δ.H ↦ T v.1)
      (integratedForm_intertwines G π δ U hUi a)).symm
    (congrArg (fun T : ρ.H →L[ℂ] δ.H ↦ T v.2)
      (integratedForm_intertwines G ρ δ V hVi a)).symm

end Papers.PedersenFellMooreRanks

