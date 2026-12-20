module

public import Papers.LiminaryCharacterization20261113.Helpers.CitedSources
public import Papers.LiminaryCharacterization20261113.Helpers.CompactCutoffLocalSections
public import Papers.LiminaryCharacterization20261113.Helpers.FiniteRepresentationImage
public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryIrreducibility
public import Papers.LiminaryCharacterization20261113.Helpers.IdealTypeI
public import Toolkit.Foundations.Operator.CompactOperators

/-! # Compact containment from finite hereditary compressions -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers Helpers.KernelModelPrototype
open scoped Topology CStarAlgebra

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- In an irreducible representation, if [a vector is nonzero](hyp:hv) and
[the rank-one operator formed from that vector twice lies in the representation's
image](hyp:hp), then [the rank-one operator formed from any two vectors lies in
that image](goal). -/
-- @node: representation_rankOne_mem_of_one
lemma representation_rankOne_mem_of_one (π : HilbertRepresentation.{u, u} A)
    (v : π.H) (hv : v ≠ 0)
    (hp : InnerProductSpace.rankOne ℂ v v ∈ NonUnitalStarAlgHom.range π.ρ)
    (x y : π.H) : InnerProductSpace.rankOne ℂ x y ∈ NonUnitalStarAlgHom.range π.ρ := by
  let R := NonUnitalStarAlgHom.range π.ρ
  have hR : IsClosed (R : Set (π.H →L[ℂ] π.H)) := representation_range_isClosed π
  have hdense := orbitRange_topologicalClosure_eq_top π v hv
  have hx (x : π.H) : InnerProductSpace.rankOne ℂ x v ∈ R := by
    have hc : IsClosed {z : π.H | InnerProductSpace.rankOne ℂ z v ∈ R} :=
      hR.preimage (by fun_prop)
    have hsub : (LinearMap.range (orbitLinearMap π v) : Set π.H) ⊆
        {z : π.H | InnerProductSpace.rankOne ℂ z v ∈ R} := by
      rintro z ⟨a, rfl⟩
      have hm := R.mul_mem (show π.ρ a ∈ R from ⟨a, rfl⟩) hp
      change π.ρ a ∘L InnerProductSpace.rankOne ℂ v v ∈ R at hm
      rwa [InnerProductSpace.comp_rankOne] at hm
    have hcl := hc.closure_subset_iff.mpr hsub
    apply hcl
    change x ∈ (LinearMap.range (orbitLinearMap π v)).topologicalClosure
    rw [hdense]
    trivial
  have hc : IsClosed {z : π.H | InnerProductSpace.rankOne ℂ x z ∈ R} :=
    hR.preimage (by fun_prop)
  have hsub : (LinearMap.range (orbitLinearMap π v) : Set π.H) ⊆
      {z : π.H | InnerProductSpace.rankOne ℂ x z ∈ R} := by
    rintro z ⟨a, rfl⟩
    have hm := R.mul_mem (hx x) (show π.ρ (star a) ∈ R from ⟨star a, rfl⟩)
    change InnerProductSpace.rankOne ℂ x v ∘L π.ρ (star a) ∈ R at hm
    rw [InnerProductSpace.rankOne_comp, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_adjoint] at hm
    exact hm
  apply hc.closure_subset_iff.mpr hsub
  change y ∈ (LinearMap.range (orbitLinearMap π v)).topologicalClosure
  rw [hdense]
  trivial

/-- If [an algebra element is positive](hyp:ha), [its image under an irreducible
representation is nonzero](hyp:hne), and that image has finite-dimensional closed
range, then [there is a nonzero vector whose associated diagonal rank-one operator
belongs to the representation's image](goal). -/
-- @node: representation_exists_rankOne_of_finite_closedRange
lemma representation_exists_rankOne_of_finite_closedRange
    (π : HilbertRepresentation.{u, u} A) {a : A} (ha : Positive a) (hne : π.ρ a ≠ 0)
    [FiniteDimensional ℂ (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure] :
    ∃ v : π.H, v ≠ 0 ∧
      InnerProductSpace.rankOne ℂ v v ∈ NonUnitalStarAlgHom.range π.ρ := by
  classical
  have hI : IsClosed ((⊤ : TwoSidedIdeal A) : Set A) := isClosed_univ
  have hnonzero : ∃ c ∈ (⊤ : TwoSidedIdeal A), π.ρ c ≠ 0 := ⟨a, by trivial, hne⟩
  let R := (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure
  let σ := idealHereditary_compressedRepresentation ⊤ hI π hnonzero ha hne
  have : FiniteDimensional ℂ σ.H := inferInstanceAs
    (FiniteDimensional ℂ (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure)
  have : Nontrivial R := σ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : R)
  obtain ⟨b, hb⟩ := finiteDimensional_representation_surjective σ
    (InnerProductSpace.rankOne ℂ v v)
  refine ⟨v.1, fun hz ↦ hv (Subtype.ext hz), ?_⟩
  refine ⟨(b : A), ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have hbx := congrArg (fun T : σ.H →L[ℂ] σ.H ↦ (T (R.orthogonalProjectionOnto x)).1) hb
  change π.ρ (b : A) (R.starProjection x) =
    (InnerProductSpace.rankOne ℂ v v (R.orthogonalProjectionOnto x)).1 at hbx
  rw [hereditary_represented_starProjection π ha b.property.2 x] at hbx
  change π.ρ (b : A) x = InnerProductSpace.rankOne ℂ (v : π.H) (v : π.H) x
  rw [hbx, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply]
  change inner ℂ (v : π.H) (R.starProjection x) • (v : π.H) =
    inner ℂ (v : π.H) x • (v : π.H)
  rw [← R.inner_starProjection_left_eq_right, R.starProjection_eq_self_iff.mpr v.property]

/-- If [every irreducible representation admits a positive algebra element with
nonzero image and finite-dimensional closed range](hyp:h), then [the C*-algebra is
type I, meaning that every irreducible image contains all compact operators](goal). -/
-- @node: isTypeI_of_positive_finite_closedRange
lemma isTypeI_of_positive_finite_closedRange
    (h : ∀ π : HilbertRepresentation.{u, u} A, ∃ a : A,
      Positive a ∧ π.ρ a ≠ 0 ∧
        FiniteDimensional ℂ (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure) :
    IsTypeI A := by
  intro π T hT
  obtain ⟨a, ha, hne, hfin⟩ := h π
  have := hfin
  obtain ⟨v, hv, hp⟩ := representation_exists_rankOne_of_finite_closedRange π ha hne
  exact (NonUnitalStarAlgHom.mem_range π.ρ).mp
    (Toolkit.Foundations.Operator.isCompactOperator_mem_of_rankOne_mem _ (representation_range_isClosed π)
      (representation_rankOne_mem_of_one π v hv hp) T hT)

/-- If [the C*-algebra is liminary, so its irreducible representations take values
in compact operators](hyp:hlim), then [each irreducible representation admits a
positive algebra element whose image is nonzero and has finite-dimensional closed
range](goal). -/
-- @node: liminary_exists_positive_finite_closedRange
lemma liminary_exists_positive_finite_closedRange (hlim : IsLiminary A)
    (π : HilbertRepresentation.{u, u} A) :
    ∃ a : A, Positive a ∧ π.ρ a ≠ 0 ∧
      FiniteDimensional ℂ (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let : PartialOrder (π.H →L[ℂ] π.H) := CStarAlgebra.spectralOrder _
  have : StarOrderedRing (π.H →L[ℂ] π.H) := CStarAlgebra.spectralOrderedRing _
  have : Nontrivial π.H := π.nontrivial
  obtain ⟨b, hb⟩ := π.exists_nonzero_action
  let c := star b * b
  have hc : Positive c := star_mul_self_nonneg b
  let T := π.ρ c
  have hT : 0 ≤ T := by
    change 0 ≤ π.ρ (star b * b)
    rw [map_mul, map_star]
    exact star_mul_self_nonneg _
  have hTne : T ≠ 0 := by
    change π.ρ (star b * b) ≠ 0
    rw [map_mul, map_star, ne_eq, CStarRing.star_mul_self_eq_zero_iff]
    exact hb
  have hn : 0 < ‖T‖ := norm_pos_iff.mpr hTne
  let f : ℝ → ℝ := fun r ↦ max 0 (r - ‖T‖ / 2)
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = 0 := max_eq_left (by linarith)
  have hself : IsSelfAdjoint c := IsSelfAdjoint.of_nonneg hc
  have hmap : π.ρ (cfcₙ f c) = cfcₙ f T :=
    π.ρ.map_cfcₙ f c hf.continuousOn hf0 (map_continuous π.ρ) hself (hself.map π.ρ)
  refine ⟨cfcₙ f c, cfcₙ_nonneg (fun r _ ↦ le_max_left _ _), ?_, ?_⟩
  · rw [hmap]
    intro hz
    have hs : ‖T‖ ∈ quasispectrum ℝ T := spectrum_subset_quasispectrum ℝ T
      (CStarAlgebra.norm_mem_spectrum_of_nonneg hT)
    have hbound := norm_apply_le_norm_cfcₙ f T hs hf.continuousOn hf0 (hself.map π.ρ)
    rw [hz, norm_zero] at hbound
    have hfpos : 0 < f ‖T‖ := lt_max_iff.mpr (Or.inr (by linarith))
    exact (not_le_of_gt (norm_pos_iff.mpr (ne_of_gt hfpos))) hbound
  · rw [hmap]
    exact finiteDimensional_closedRange_cfcₙ_of_compact T (hlim π c) (hself.map π.ρ)
      (‖T‖ / 2) (by positivity) f hf (fun r hr ↦ max_eq_left (by
        have hle := (le_abs_self r).trans hr
        linarith))

/-- If [a C*-algebra is liminary](hyp:hlim), then [it is type I: every irreducible
image contains all compact operators on its Hilbert space](goal). -/
-- @node: isTypeI_of_isLiminary
lemma isTypeI_of_isLiminary (hlim : IsLiminary A) : IsTypeI A := by
  exact isTypeI_of_positive_finite_closedRange (liminary_exists_positive_finite_closedRange hlim)

end Papers.LiminaryCharacterization20261113




