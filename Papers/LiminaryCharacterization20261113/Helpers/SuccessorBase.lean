module

public import Papers.LiminaryCharacterization20261113.Helpers.RealizationProperties
public import Papers.LiminaryCharacterization20261113.Helpers.FellOneRealization

/-! # The scalar base case of the successor realization induction -/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

/-- [Every point of the scalar algebra's representation spectrum is the equivalence
class of its identity character](goal). -/
-- @node: scalar_spectrum_eq_character
lemma scalar_spectrum_eq_character (t : Spectrum ℂ) :
    t = Quotient.mk _ (characterRepresentation (StarAlgHom.id ℂ ℂ)) := by
  induction t using Quotient.inductionOn with
  | h π =>
    apply Quotient.sound
    apply representation_equivalent_character_of_scalar π (StarAlgHom.id ℂ ℂ)
    intro a x
    have ha : a = a • (1 : ℂ) := by simp
    rw [ha, map_smul, representation_map_one]
    simp

/-- [Any two points of the scalar algebra's representation spectrum are equal](goal). -/
-- @node: scalar_spectrum_subsingleton
lemma scalar_spectrum_subsingleton : Subsingleton (Spectrum ℂ) := by
  exact ⟨fun s t ↦ (scalar_spectrum_eq_character s).trans
    (scalar_spectrum_eq_character t).symm⟩

/-- [The dimension weight of every point of the scalar algebra's representation
spectrum is one](goal). -/
-- @node: scalar_dimensionWeight
lemma scalar_dimensionWeight (t : Spectrum ℂ) : dimensionWeight ℂ t = 1 := by
  rw [scalar_spectrum_eq_character t]
  exact dimensionWeight_characterRepresentation _

/-- [The complex scalar algebra is type I and all its irreducible representations
are finite-dimensional](goal). -/
-- @node: scalar_isPreliminary
lemma scalar_isPreliminary : IsPreliminary ℂ := by
  have hf : FiniteWeight (dimensionWeight ℂ) := by
    intro t
    rw [scalar_dimensionWeight t]
    exact ENat.natCast_ne_top 1
  exact ⟨isTypeI_of_finiteWeight hf, hf⟩

/-- [The complex scalar algebra is approximately finite-dimensional](goal). -/
-- @node: scalar_isAF
lemma scalar_isAF : IsAF ℂ := by
  intro F ε hε
  refine ⟨⊤, FiniteDimensional.of_injective
    (⊤ : NonUnitalStarSubalgebra ℂ ℂ).subtype Subtype.val_injective, ?_⟩
  intro a ha
  exact ⟨⟨a, Set.mem_univ a⟩, by simpa using hε⟩

/-- If [a complex star subalgebra of the scalars is nonzero](hyp:hB),
[it contains the scalar unit](goal). -/
-- @node: scalar_subalgebra_contains_one
lemma scalar_subalgebra_contains_one (B : NonUnitalStarSubalgebra ℂ ℂ) (hB : B ≠ ⊥) :
    (1 : ℂ) ∈ B := by
  have hex : ∃ z ∈ B, z ≠ 0 := by
    by_contra h
    apply hB
    apply le_antisymm _ bot_le
    intro z hz
    have hz0 : z = 0 := by
      by_contra hn
      exact h ⟨z, hz, hn⟩
    simp [hz0]
  obtain ⟨z, hz, hz0⟩ := hex
  change (1 : ℂ) ∈ B.toSubmodule
  simpa only [smul_eq_mul, inv_mul_cancel₀ hz0] using B.smul_mem z⁻¹ hz

/-- [The complex scalar algebra is scattered: every nonzero closed star subalgebra
contains a minimal projection](goal). -/
-- @node: scalar_isScattered
lemma scalar_isScattered : IsScattered ℂ := by
  intro B hclosed hB
  refine ⟨1, scalar_subalgebra_contains_one B hB, one_ne_zero, ?_, ?_⟩
  · exact ⟨by simp, by simp⟩
  · intro x hx
    exact ⟨x, by simp⟩

/-- [The complex scalar algebra is a good unital realization: it is nonzero, separable,
type I, approximately finite-dimensional, and has finite-dimensional irreducible
representations and a compact, countable Hausdorff representation spectrum](goal). -/
-- @node: scalar_goodUnitalRealization
lemma scalar_goodUnitalRealization :
    GoodUnitalRealization (⟨ℂ, inferInstance⟩ : BundledUnitalCStar) := by
  have : Subsingleton (Spectrum ℂ) := scalar_spectrum_subsingleton
  exact ⟨⟨inferInstance, (show TopologicalSpace.SeparableSpace ℂ from inferInstance), scalar_isPreliminary, scalar_isAF,
    inferInstance, inferInstance⟩, inferInstance⟩

/-- [The dimension weight on the scalar algebra's representation spectrum is
locally constant](goal). -/
-- @node: scalar_dimensionWeight_locallyConstant
lemma scalar_dimensionWeight_locallyConstant : IsLocallyConstant (dimensionWeight ℂ) := by
  have heq : dimensionWeight ℂ = fun _ ↦ 1 := funext scalar_dimensionWeight
  rw [heq]
  exact IsLocallyConstant.const 1

/-- Assuming [the Archbold–Somerset trace estimate](hyp:htrace), [the scalar algebra has
Pedersen length and rank one and Fell rank one; every spectrum point has Pedersen
order zero and Fell rank one](goal). -/
-- @node: scalar_realization_ranks
lemma scalar_realization_ranks (htrace : ArchboldSomersetTraceEstimate.{0, 1}) :
    pedersenLength ℂ = 1 ∧ pedersenRank ℂ = 1 ∧
      (∀ t : Spectrum ℂ, pointPedersenOrder t = 0) ∧
      fellRank scalar_isPreliminary.1 = 1 ∧
      ∀ t : Spectrum ℂ, pointFellRank scalar_isPreliminary.1 t = 1 := by
  have hsep : Separability ℂ := inferInstanceAs (TopologicalSpace.SeparableSpace ℂ)
  have hw := dimensionWeight_isWeight_of_separable hsep htrace
  have hlen : pedersenLength ℂ = 1 :=
    (pedersenLength_eq_one_iff scalar_isPreliminary hw).mpr
      ⟨inferInstance, scalar_dimensionWeight_locallyConstant⟩
  have hrank : pedersenRank ℂ = 1 := pedersenRank_eq_one_of_commutative
    inferInstance scalar_isPreliminary hw (fun x y ↦ mul_comm x y)
  have horder : ∀ t : Spectrum ℂ, pointPedersenOrder t = 0 :=
    (pointOrder_zero_iff_locallyConstant (dimensionWeight ℂ)
      (dimensionWeight_preliminarySpace scalar_isPreliminary hw)).mpr
      scalar_dimensionWeight_locallyConstant
  have hpoint (t : Spectrum ℂ) : pointPedersenRank t = 1 := by
    change omegaMul (pointPedersenOrder t) + ((dimensionWeight ℂ t).toNat : Ordinal) = 1
    rw [horder t, scalar_dimensionWeight t]
    simp [omegaMul]
  have hb := preliminary_fell_rank_bounds hsep scalar_isPreliminary htrace
  have hlocal (t : Spectrum ℂ) : pointFellRank scalar_isPreliminary.1 t = 1 := by
    apply le_antisymm
    · simpa only [hpoint, WithTop.coe_one] using hb.1 t
    · exact one_le_pointFellRank scalar_isPreliminary.1 t
  refine ⟨hlen, hrank, horder, ?_, hlocal⟩
  have : Nonempty (Spectrum ℂ) :=
    ⟨Quotient.mk _ (characterRepresentation (StarAlgHom.id ℂ ℂ))⟩
  simp only [fellRank, hlocal, ciSup_const]

/-- Given [a cofinal choice of earlier stages](hyp:hβ), [the pointed realization at
ordinal zero is the complex scalar algebra with its identity character](goal). -/
-- @node: pointedRealization_zero
lemma pointedRealization_zero (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β) :
    pointedRealization β hβ 0 = ⟨⟨ℂ, inferInstance⟩, StarAlgHom.id ℂ ℂ⟩ := by
  unfold pointedRealization
  rw [WellFounded.fix_eq]
  simp only [not_lt_zero, ↓reduceDIte]
  rfl

/-- Given [a cofinal choice of earlier stages](hyp:hβ) and [the Archbold–Somerset trace
estimate](hyp:htrace), [the zero-stage algebra is a good unital realization and is
scattered, has Pedersen length, Pedersen rank, and Fell rank one, and has its
distinguished point as its entire zeroth derivative, with Pedersen order zero and
point Fell rank one](goal). -/
-- @node: successor_realization_zero
lemma successor_realization_zero (β : Ordinal.{1} → ℕ → Ordinal.{1})
    (hβ : CofinalChoice β) (htrace : ArchboldSomersetTraceEstimate.{0, 1}) :
    ∃ hg : GoodUnitalRealization (realizationAlgebra β hβ 0),
      pedersenLength (realizationAlgebra β hβ 0).1 = 0 + 1 ∧
      pedersenRank (realizationAlgebra β hβ 0).1 = omegaMul 0 + 1 ∧
      fellRank hg.1.2.2.1.1 = ((omegaMul 0 + 1 : Ordinal) : WithTop Ordinal) ∧
      weightDerivative (dimensionWeight (realizationAlgebra β hβ 0).1) 0 =
        {distinguishedPoint hβ 0} ∧
      pointPedersenOrder (distinguishedPoint hβ 0) = 0 ∧
      pointFellRank hg.1.2.2.1.1 (distinguishedPoint hβ 0) =
        ((omegaMul 0 + 1 : Ordinal) : WithTop Ordinal) ∧
      IsScattered (realizationAlgebra β hβ 0).1 := by
  let P : PointedUnitalCStar → Prop := fun p ↦
    ∃ hg : GoodUnitalRealization p.1,
      pedersenLength p.1.1 = 0 + 1 ∧
      pedersenRank p.1.1 = omegaMul 0 + 1 ∧
      fellRank hg.1.2.2.1.1 = ((omegaMul 0 + 1 : Ordinal) : WithTop Ordinal) ∧
      weightDerivative (dimensionWeight p.1.1) 0 =
        {Quotient.mk _ (characterRepresentation p.2)} ∧
      pointPedersenOrder (Quotient.mk _ (characterRepresentation p.2)) = 0 ∧
      pointFellRank hg.1.2.2.1.1 (Quotient.mk _ (characterRepresentation p.2)) =
        ((omegaMul 0 + 1 : Ordinal) : WithTop Ordinal) ∧ IsScattered p.1.1
  change P (pointedRealization β hβ 0)
  rw [pointedRealization_zero β hβ]
  dsimp only [P]
  obtain ⟨hlen, hrank, horder, hfell, hpoint⟩ := scalar_realization_ranks htrace
  refine ⟨scalar_goodUnitalRealization, ?_, ?_, ?_, ?_, ?_, ?_, scalar_isScattered⟩
  · simpa only [zero_add] using hlen
  · simpa only [omegaMul, mul_zero, zero_add] using hrank
  · simpa only [omegaMul, mul_zero, zero_add, WithTop.coe_one] using hfell
  · ext t
    simp only [weightDerivative_zero, mem_univ, true_iff]
    exact scalar_spectrum_eq_character t
  · exact horder _
  · simpa only [omegaMul, mul_zero, zero_add, WithTop.coe_one] using hpoint _

end Papers.LiminaryCharacterization20261113
