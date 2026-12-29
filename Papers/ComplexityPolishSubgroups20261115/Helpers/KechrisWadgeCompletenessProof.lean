module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.WadgeGame
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BorelUniversalSet

/-!
# Hardness for the Borel classes in zero-dimensional Polish spaces

Kechris, *Classical Descriptive Set Theory*, Theorem 22.10: a Borel subset of a zero-dimensional
Polish space is hard for `Σ⁰ₐ` exactly when it is not of class `Π⁰ₐ`, and hard for `Π⁰ₐ` exactly
when it is not of class `Σ⁰ₐ`. The proof uses Wadge's lemma, hence Borel determinacy, and the
strictness of the Borel hierarchy.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology MeasureTheory BorelHierarchy

theorem wadgeSigmaHard_iff {X : Type} [TopologicalSpace X] [PolishSpace X]
    (hX : HasClopenBasis X) (a : CountableOrdinal) (ha : 1 ≤ a.val) {A : Set X}
    (hA : MeasurableSet[borel X] A) : WadgeSigmaHard a A ↔ ¬ IsPi X a.val A := by
  have ha0 : 0 < a.val := Order.one_le_iff_pos.mp ha
  constructor
  · intro h hPi
    obtain ⟨D, hD, hD'⟩ := exists_sigma_not_pi ha0 a.property
    obtain ⟨f, hf, rfl⟩ := h (ℕ → ℕ)
      (hasClopenBasis_pi (fun _ : ℕ ↦ ℕ) fun _ ↦ hasClopenBasis_discrete ℕ) D hD
    exact hD' (hPi.preimage hf)
  · intro hPi Z _ _ hZ B hB
    rcases isEmpty_or_nonempty Z with hE | hE
    · exact ⟨fun z ↦ hE.elim z, continuous_of_const fun z ↦ hE.elim z, Subsingleton.elim _ _⟩
    rcases isEmpty_or_nonempty X with hE' | hE'
    · refine (hPi ?_).elim
      have h : Aᶜ = univ := Subsingleton.elim _ _
      unfold IsPi
      rw [h]
      exact IsSigma.univ_of_pos ha0
    have hBm : MeasurableSet[borel Z] B := by
      let : MeasurableSpace Z := borel Z
      have : BorelSpace Z := ⟨rfl⟩
      exact IsSigma.measurable Z hB
    rcases wadge_lemma hX hZ hA hBm with h | ⟨g, hg, h⟩
    · exact h
    · refine (hPi ?_).elim
      unfold IsPi
      rw [← h]
      exact hB.preimage hg

theorem wadgePiHard_iff_compl {X : Type} [TopologicalSpace X] (a : CountableOrdinal)
    (A : Set X) : WadgePiHard a A ↔ WadgeSigmaHard a Aᶜ := by
  constructor
  · intro h Z _ _ hZ B hB
    obtain ⟨f, hf, hfB⟩ := h Z hZ Bᶜ (by simpa only [IsPi, compl_compl] using hB)
    exact ⟨f, hf, by rw [preimage_compl, hfB, compl_compl]⟩
  · intro h Z _ _ hZ B hB
    obtain ⟨f, hf, hfB⟩ := h Z hZ Bᶜ hB
    exact ⟨f, hf, by rw [← compl_inj_iff, ← preimage_compl, hfB]⟩

/-- Kechris, *Classical Descriptive Set Theory* (1995), Theorem 22.10, p. 169. -/
theorem kechrisWadgeCompleteness_proof : KechrisWadgeCompleteness := by
  intro X _ _ hX a ha A hA
  refine ⟨wadgeSigmaHard_iff hX a ha hA, ?_⟩
  have hAc : MeasurableSet[borel X] Aᶜ := @MeasurableSet.compl X A (borel X) hA
  rw [wadgePiHard_iff_compl, wadgeSigmaHard_iff hX a ha hAc]
  simp only [IsPi, compl_compl]

end Papers.ComplexityPolishSubgroups20261115

#print axioms Papers.ComplexityPolishSubgroups20261115.kechrisWadgeCompleteness_proof
