module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBasis
public import Mathlib.Topology.Bases

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.VaughtTransforms

open Set Topology TopologicalSpace

variable {G X : Type*} [TopologicalSpace G] [BaireSpace G]
  [SecondCountableTopology G] [SMul G X]

/-- The basic nonempty open subsets of `U` obtained by intersecting with `U`. -/
def BasicWithin (U : Set G) :=
  {V : countableBasis G // (U ∩ (V : Set G)).Nonempty}

instance (U : Set G) : Countable (BasicWithin U) := by
  letI : Countable (countableBasis G) := (countable_countableBasis G).to_subtype
  unfold BasicWithin
  infer_instance

/-- An open-parameter nonmeagre transform is the union of comeagre transforms over
the nonempty basic subopens, when the action sections have the Baire property. -/
theorem delta_eq_iUnion_star (U : Set G) (hU : IsOpen U) (A : Set X)
    (hSections : ∀ x : X, BaireMeasurableSet {g : G | g • x ∈ A}) :
    delta U A = ⋃ V : BasicWithin U, star (U ∩ (V.1 : Set G)) A := by
  classical
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    let T : Set G := {g | g ∈ U ∧ g • x ∈ A}
    have hT : BaireMeasurableSet T := hU.baireMeasurableSet.inter (hSections x)
    obtain ⟨W, hW, hWne, hBad⟩ := exists_open_of_baireMeasurable_nonmeagre hT hx
    have hWU : (W ∩ U).Nonempty := by
      by_contra hEmpty
      apply not_isMeagre_of_isOpen hW hWne
      refine hBad.mono ?_
      intro g hg
      exact ⟨hg, fun hTg ↦ hEmpty ⟨g, hg, hTg.1⟩⟩
    obtain ⟨g, hg⟩ := hWU
    obtain ⟨V, hV, hgV, hVW⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open hg.1 hW
    refine ⟨⟨⟨V, hV⟩, ⟨g, hg.2, hgV⟩⟩, ?_⟩
    refine hBad.mono ?_
    intro y hy
    exact ⟨hVW hy.1.2, fun hyT ↦ hy.2 hyT.2⟩
  · rintro ⟨V, hx⟩ hDelta
    have hOpen : IsOpen (U ∩ (V.1 : Set G)) :=
      hU.inter ((isBasis_countableBasis G).isOpen V.1.2)
    apply not_isMeagre_of_isOpen hOpen V.2
    have hStar : IsMeagre {g : G | g ∈ U ∩ (V.1 : Set G) ∧ g • x ∉ A} := hx
    apply (hDelta.union hStar).mono
    intro g hg
    by_cases h : g • x ∈ A
    · exact Or.inl ⟨hg.1, h⟩
    · exact Or.inr ⟨hg, h⟩

end Papers.ComplexityPolishSubgroups20261115.VaughtTransforms
