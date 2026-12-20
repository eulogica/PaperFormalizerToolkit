module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetPotentialPointclasses
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelIndexCharacterization

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set BorelHierarchy FractionalOrdinal

namespace PotentialComplexity

variable {X : Type*} [TopologicalSpace X]

/-- A realization on the same carrier with the same Borel sets and the assigned pointclass. -/
def Fractional (ξ : FractionalOrdinal) (R : Set (X × X)) : Prop :=
  let originalBorel := borel X
  ∃ t : TopologicalSpace X,
    letI : TopologicalSpace X := t
    PolishSpace X ∧ borel X = originalBorel ∧ Cumulative (X × X) ξ R

theorem pi_or_sigma_of_fractional_lower {ξ : FractionalOrdinal} (hξ : tag ξ = 1)
    (R : Set (X × X)) :
    Fractional ξ R ↔ Pi (1 + (base ξ).val + 1) R ∨ Sigma (1 + (base ξ).val + 1) R := by
  simp only [Fractional, Cumulative, hξ, if_true]
  constructor
  · rintro ⟨t, hp, hb, hc | hc⟩
    · exact Or.inl ⟨t, hp, hb, hc⟩
    · exact Or.inr ⟨t, hp, hb, hc⟩
  · rintro (⟨t, hp, hb, hc⟩ | ⟨t, hp, hb, hc⟩)
    · exact ⟨t, hp, hb, Or.inl hc⟩
    · exact ⟨t, hp, hb, Or.inr hc⟩

end PotentialComplexity

namespace CosetComplexity

open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

theorem potentialFractional_iff_cumulative (H : PolishSubgroup G) (ξ : FractionalOrdinal) :
    PotentialComplexity.Fractional ξ (relation H.subgroup) ↔
      Cumulative G ξ (H.subgroup : Set G) := by
  let first := CountableOrdinal.one.add (base ξ)
  let second := first.succ
  have hfirst : 1 ≤ first.val := by
    change 1 ≤ 1 + (base ξ).val
    exact le_self_add
  have hsecond : 1 ≤ second.val := hfirst.trans (by
    change first.val ≤ first.val + 1
    exact le_self_add)
  by_cases hZero : tag ξ = 0
  · by_cases hs : HasSuccessorBase ξ
    · simpa [PotentialComplexity.Fractional, PotentialComplexity.Pi, Cumulative, hZero, hs,
        first, second, CountableOrdinal.one] using
        potentialPi_iff_isPi H second hsecond
    · simpa [PotentialComplexity.Fractional, PotentialComplexity.Pi, Cumulative, hZero, hs,
        first, CountableOrdinal.one] using
        potentialPi_iff_isPi H first hfirst
  by_cases hLower : tag ξ = 1
  · rw [PotentialComplexity.pi_or_sigma_of_fractional_lower hLower]
    simp only [Cumulative, hLower, if_true]
    exact or_congr (potentialPi_iff_isPi H second hsecond) (potentialSigma_iff_isSigma H second hsecond)
  by_cases hHalf : tag ξ = 2
  · by_cases hs : HasSuccessorBase ξ
    · simpa [PotentialComplexity.Fractional, PotentialComplexity.DifferencePi, Cumulative,
        hHalf, hs, first, second, CountableOrdinal.one] using
        potentialDifferencePi_iff_isDifferencePi H second hsecond
    · simpa [PotentialComplexity.Fractional, PotentialComplexity.Sigma, Cumulative, hHalf, hs,
        first, second, CountableOrdinal.one] using
        potentialSigma_iff_isSigma H second hsecond
  simpa [PotentialComplexity.Fractional, PotentialComplexity.DifferencePi, Cumulative,
    hZero, hLower, hHalf, first, second, CountableOrdinal.one] using
    potentialDifferencePi_iff_isDifferencePi H second hsecond

/-- The least fractional Borel index of the subgroup in the ambient group. -/
noncomputable def cosetBorelIndex (H : PolishSubgroup G) : FractionalOrdinal :=
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  borelIndex G (H.subgroup : Set G) H.borel_carrier

/-- Theorem 3.3, including the fractional pointclass and least Borel index formulations. -/
-- @node: thm:theorem-polishable-complexity
theorem theorem_polishable_complexity (H : PolishSubgroup G) :
    (PotentialComplexity.Pi 2 (relation H.subgroup) ↔ IsClosed (H.subgroup : Set G)) ∧
    (PotentialComplexity.Sigma 2 (relation H.subgroup) ↔ IsSigma G 2 (H.subgroup : Set G)) ∧
    (∀ (α : CountableOrdinal), 1 ≤ α.val →
      (PotentialComplexity.Sigma α.val (relation H.subgroup) ↔ IsSigma G α.val (H.subgroup : Set G)) ∧
      (PotentialComplexity.Pi α.val (relation H.subgroup) ↔ IsPi G α.val (H.subgroup : Set G)) ∧
      (PotentialComplexity.DifferencePi α.val (relation H.subgroup) ↔ IsDifferencePi G α.val (H.subgroup : Set G))) ∧
    (∀ ξ : FractionalOrdinal,
      (PotentialComplexity.Fractional ξ (relation H.subgroup) ↔ Cumulative G ξ (H.subgroup : Set G)) ∧
      (Cumulative G ξ (H.subgroup : Set G) ↔ cosetBorelIndex H ≤ ξ)) := by
  refine ⟨potentialPiTwo_iff_isClosed H, potentialSigma_two_iff_isSigma_two H.subgroup H.borel_carrier,
    fun α hα ↦ ⟨potentialSigma_iff_isSigma H α hα, potentialPi_iff_isPi H α hα,
      potentialDifferencePi_iff_isDifferencePi H α hα⟩, fun ξ ↦ ⟨potentialFractional_iff_cumulative H ξ, ?_⟩⟩
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  exact (borelIndex_le_iff_cumulative_polish (H.subgroup : Set G) H.borel_carrier ξ).symm

end CosetComplexity
end Papers.ComplexityPolishSubgroups20261115
