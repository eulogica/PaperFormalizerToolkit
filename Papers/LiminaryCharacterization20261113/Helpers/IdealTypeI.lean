module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.LiminaryCharacterization20261113.Helpers.Spectra
public import Toolkit.Foundations.Operator.CompactOperators

/-! # Compact containment passes to closed ideals -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped Topology CStarAlgebra

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- [The image of a C*-algebra under an irreducible Hilbert-space representation is
closed in the operator norm](goal). -/
-- @node: representation_range_isClosed
lemma representation_range_isClosed (π : HilbertRepresentation.{u, u} A) :
    IsClosed (Set.range π.ρ) := by
  let I := π.kernelIdeal
  have hI : IsClosed (I : Set A) := by
    simpa only [I, HilbertRepresentation.coe_kernelIdeal] using π.kernel_isClosed
  have hker : (I : Set A) ⊆ π.kernel := by
    simp only [I, HilbertRepresentation.coe_kernelIdeal, subset_refl]
  let φ := quotientFactorStarAlgHom I hI π hker
  have hinj : Function.Injective φ := by
    apply (injective_iff_map_eq_zero φ).mpr
    intro q hq
    obtain ⟨a, rfl⟩ := closedIdealQuotientMap_surjective I hI q
    apply (closedIdealQuotientMap_eq_zero_iff I hI a).mpr
    change a ∈ (I : Set A)
    rw [show (I : Set A) = π.kernel from π.coe_kernelIdeal]
    exact hq
  have hrange : Set.range φ = Set.range π.ρ := by
    ext T
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨a, rfl⟩ := closedIdealQuotientMap_surjective I hI q
      exact ⟨a, (quotientFactorStarAlgHom_mk I hI π hker a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨closedIdealQuotientMap I hI a, quotientFactorStarAlgHom_mk I hI π hker a⟩
  rw [← hrange]
  exact (NonUnitalStarAlgHom.isometry φ hinj).isClosedEmbedding.isClosed_range

/-- If [the ideal is closed](hyp:hI) and [the ambient C*-algebra is type I](hyp:hA),
[every rank-one operator on the Hilbert space of an irreducible representation of the
ideal is the image of an element of that ideal](goal). -/
-- @node: ideal_representation_contains_rankOne
lemma ideal_representation_contains_rankOne (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) (hA : IsTypeI A)
    (σ : HilbertRepresentation.{u, u} (idealSubalgebra I hI)) (x y : σ.H) :
    ∃ b : idealSubalgebra I hI, σ.ρ b = InnerProductSpace.rankOne ℂ x y := by
  classical
  obtain ⟨b, hb⟩ := σ.exists_nonzero_action
  have hex : ∃ z : σ.H, σ.ρ b z ≠ 0 := by
    by_contra h
    apply hb
    ext z
    simpa using not_exists.mp h z
  obtain ⟨z, hz⟩ := hex
  let v := σ.ρ b z
  let r : ℂ := inner ℂ v v
  have hr : r ≠ 0 := inner_self_ne_zero.mpr hz
  let π := idealExtensionRepresentation I hI σ
  obtain ⟨a, ha⟩ := hA π (InnerProductSpace.rankOne ℂ (r⁻¹ • x) v)
    (Toolkit.Foundations.Operator.isCompactOperator_rankOne _ _)
  obtain ⟨c, hc⟩ := hA π (InnerProductSpace.rankOne ℂ z y)
    (Toolkit.Foundations.Operator.isCompactOperator_rankOne _ _)
  let d : idealSubalgebra I hI :=
    ⟨a * (b : A) * c, I.mul_mem_right _ _ (I.mul_mem_left _ _ b.2)⟩
  refine ⟨d, ?_⟩
  rw [← idealExtensionRepresentation_on_ideal I hI σ d]
  change π.ρ (a * (b : A) * c) = _
  rw [map_mul, map_mul, ha, hc, idealExtensionRepresentation_on_ideal]
  change InnerProductSpace.rankOne ℂ (r⁻¹ • x) v * σ.ρ b *
    InnerProductSpace.rankOne ℂ z y = InnerProductSpace.rankOne ℂ x y
  apply ContinuousLinearMap.ext
  intro q
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, map_smul, inner_smul_right, smul_smul]
  change ((inner ℂ y q * r) * r⁻¹) • x = inner ℂ y q • x
  rw [mul_assoc, mul_inv_cancel₀ hr, mul_one]


/-- If [an ideal is closed](hyp:hI) and [its ambient C*-algebra is type I](hyp:hA),
then [the ideal, viewed as a C*-algebra, is type I](goal): every irreducible
representation of it contains all compact operators on its Hilbert space. -/
-- @node: isTypeI_idealSubalgebra
lemma isTypeI_idealSubalgebra (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    (hA : IsTypeI A) : IsTypeI (idealSubalgebra I hI) := by
  intro σ T hT
  have hrank : ∀ x y : σ.H, InnerProductSpace.rankOne ℂ x y ∈
      NonUnitalStarAlgHom.range σ.ρ := by
    intro x y
    exact (NonUnitalStarAlgHom.mem_range σ.ρ).mpr
      (ideal_representation_contains_rankOne I hI hA σ x y)
  have hclosed : IsClosed (NonUnitalStarAlgHom.range σ.ρ : Set (σ.H →L[ℂ] σ.H)) :=
    representation_range_isClosed σ
  exact (NonUnitalStarAlgHom.mem_range σ.ρ).mp
    (Toolkit.Foundations.Operator.isCompactOperator_mem_of_rankOne_mem _ hclosed hrank T hT)

end Papers.LiminaryCharacterization20261113
