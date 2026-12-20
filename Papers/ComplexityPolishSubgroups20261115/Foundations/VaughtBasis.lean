module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtTransforms
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.VaughtTransforms

open Set Filter
open scoped Topology

variable {G : Type*} [TopologicalSpace G]

/-- A nonmeagre set with the Baire property is comeagre in a nonempty open subset. -/
theorem exists_open_of_baireMeasurable_nonmeagre {T : Set G}
    (hT : BaireMeasurableSet T) (hNonmeagre : ¬ IsMeagre T) :
    ∃ V : Set G, IsOpen V ∧ V.Nonempty ∧ IsMeagre (V \ T) := by
  obtain ⟨V, hOpen, hEq⟩ := hT.residualEq_isOpen
  have hV : V.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hEq
    apply hNonmeagre
    change Tᶜ ∈ residual G
    filter_upwards [hEq] with g hg
    change g ∉ T
    intro hgT
    exact Set.notMem_empty g ((iff_of_eq hg).mp hgT)
  refine ⟨V, hOpen, hV, ?_⟩
  change (V \ T)ᶜ ∈ residual G
  filter_upwards [hEq] with g hg
  change g ∉ V \ T
  intro hDiff
  exact hDiff.2 ((iff_of_eq hg).mpr hDiff.1)

variable {X ι : Type*} [BaireSpace G] [SMul G X]

/-- For Baire-measurable sections, the comeagre transform over the whole space equals the
intersection of nonmeagre transforms over any pi-base of nonempty open sets. -/
theorem star_univ_eq_iInter_delta (U : ι → Set G) (A : Set X)
    (hU : ∀ i, IsOpen (U i) ∧ (U i).Nonempty)
    (hBasis : ∀ V : Set G, IsOpen V → V.Nonempty → ∃ i, U i ⊆ V)
    (hSections : ∀ x : X, BaireMeasurableSet {g : G | g • x ∉ A}) :
    star (univ : Set G) A = ⋂ i, delta (U i) A := by
  classical
  ext x
  rw [mem_iInter]
  constructor
  · intro hStar i hDelta
    apply not_isMeagre_of_isOpen (hU i).1 (hU i).2
    change IsMeagre {g : G | g ∈ U i ∧ g • x ∈ A} at hDelta
    change IsMeagre {g : G | g ∈ univ ∧ g • x ∉ A} at hStar
    have hBad : IsMeagre {g : G | g ∈ U i ∧ g • x ∉ A} := by
      refine IsMeagre.mono ?_ hStar
      intro g hg
      change g ∈ univ ∧ g • x ∉ A
      exact ⟨mem_univ _, hg.2⟩
    apply (hDelta.union hBad).mono
    intro g hg
    by_cases h : g • x ∈ A
    · exact Or.inl ⟨hg, h⟩
    · exact Or.inr ⟨hg, h⟩
  · intro hDelta
    by_contra hStar
    have h : ¬ IsMeagre {g : G | g • x ∉ A} := by
      simpa only [star, mem_ofPred_eq, mem_univ, true_and] using hStar
    obtain ⟨V, hOpen, hV, hDiff⟩ := exists_open_of_baireMeasurable_nonmeagre (hSections x) h
    obtain ⟨i, hi⟩ := hBasis V hOpen hV
    apply hDelta i
    apply hDiff.mono
    intro g hg
    exact ⟨hi hg.1, fun hn ↦ hn hg.2⟩

end Papers.ComplexityPolishSubgroups20261115.VaughtTransforms
