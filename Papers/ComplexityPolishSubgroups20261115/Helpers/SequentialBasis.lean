module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Recovering a countable filter basis from sequence convergence

This is a local bridge for Solecki1999,p352,Claim2, applied to a first-countable
neighbourhood filter. No group, metric, source theorem or topology assertion is assumed.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter

/-- An antitone countable family that characterizes all convergent sequences is a
basis of the actual countably generated filter. -/
theorem filter_hasBasis_of_sequence_criterion {X : Type*} (l : Filter X)
    [l.IsCountablyGenerated] (F : ℕ → Set X) (hF : Antitone F)
    (hseq : ∀ u : ℕ → X,
      Tendsto u atTop l ↔ ∀ k, ∀ᶠ n in atTop, u n ∈ F k) :
    l.HasBasis (fun _ : ℕ ↦ True) F := by
  classical
  have hmem (k : ℕ) : F k ∈ l :=
    eventually_iff_seq_eventually.2 fun u hu ↦ (hseq u).1 hu k
  have hcofinal (S : Set X) (hS : S ∈ l) : ∃ k, F k ⊆ S := by
    by_contra hnot
    have hbad (k : ℕ) : ∃ y ∈ F k, y ∉ S :=
      Set.not_subset.1 fun h ↦ hnot ⟨k, h⟩
    choose u huF huS using hbad
    have hlim : Tendsto u atTop l := (hseq u).2 fun k ↦
      (eventually_ge_atTop k).mono fun n hn ↦ hF hn (huF n)
    have hevent : ∀ᶠ n in atTop, u n ∈ S := hlim hS
    obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
    exact huS N (hN N le_rfl)
  refine ⟨fun S ↦ ⟨?_, ?_⟩⟩
  · intro hS
    obtain ⟨k, hk⟩ := hcofinal S hS
    exact ⟨k, trivial, hk⟩
  · rintro ⟨k, _, hk⟩
    exact mem_of_superset (hmem k) hk

#check filter_hasBasis_of_sequence_criterion
#print axioms filter_hasBasis_of_sequence_criterion

end Papers.ComplexityPolishSubgroups20261115
