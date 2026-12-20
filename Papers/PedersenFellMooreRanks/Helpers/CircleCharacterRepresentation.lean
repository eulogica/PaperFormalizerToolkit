module
public import Papers.PedersenFellMooreRanks.Helpers.RealizationRepresentations

/-! # A unitary irreducible model for a circle character

Paper-owned checked proof helpers. No literature axiom is introduced.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
variable {G : Type} [Group G] [TopologicalSpace G]
/-- For [a continuous circle-valued character of a topological group](hyp:χ), the
[associated one-dimensional unitary representation](goal) acts on the complex
numbers by multiplying each vector by the character value of the group element. -/
noncomputable def circleCharacterUnitaryRepresentation (χ : PontryaginDual G) :
    GroupUnitaryRepresentation G where
  H := ℂ
  op g := (χ g : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  map_one := by simp
  map_mul g h := by
    apply ContinuousLinearMap.ext
    intro z
    change (χ (g*h) : ℂ) * z = (χ g : ℂ) * ((χ h : ℂ) * z)
    rw [map_mul, Circle.coe_mul, mul_assoc]
  isUnitary g := by
    constructor
    · simp only [star_smul, star_one, smul_mul_smul, one_mul]
      rw [show star (χ g : ℂ) = (χ g⁻¹ : ℂ) by
        simp only [map_inv, Circle.coe_inv_eq_conj, Complex.star_def]]
      simp
    · simp only [star_smul, star_one, smul_mul_smul, one_mul]
      rw [show star (χ g : ℂ) = (χ g⁻¹ : ℂ) by
        simp only [map_inv, Circle.coe_inv_eq_conj, Complex.star_def]]
      simp
  stronglyContinuous z := by
    change Continuous (fun g ↦ (χ g : ℂ) * z)
    exact (continuous_subtype_val.comp χ.continuous).mul_const z

/-- For [a continuous circle-valued character of a topological group](hyp:χ),
[the associated representation on the complex numbers is irreducible: its only
closed invariant complex vector subspaces are zero and the whole space](goal). -/
lemma circleCharacterUnitaryRepresentation_irreducible (χ : PontryaginDual G) :
    (circleCharacterUnitaryRepresentation χ).IsIrreducible := by
  change Nontrivial ℂ ∧ ∀ W : Submodule ℂ ℂ, IsClosed (W : Set ℂ) →
    (∀ g ξ, ξ ∈ W → (χ g : ℂ) * ξ ∈ W) → W = ⊥ ∨ W = ⊤
  refine ⟨inferInstance, ?_⟩
  intro W _ _
  exact eq_bot_or_eq_top W
end Papers.PedersenFellMooreRanks


