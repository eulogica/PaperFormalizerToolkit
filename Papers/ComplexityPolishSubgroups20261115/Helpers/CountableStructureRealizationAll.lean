module

public import Papers.ComplexityPolishSubgroups20261115.TThmNonarchCliRealization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchActionClassificationCosets
public import Mathlib.Topology.Instances.Int

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.Realization

open Set FractionalOrdinal CosetComplexity

/-- Every whole or half index is realized by a subgroup of the actual
integer power whose ambient coset equivalence relation is classifiable
by countable structures. -/
theorem exists_classified_intPower_at_halfScale (ξ : FractionalOrdinal)
    (hξ : ∃ a : CountableOrdinal, ξ = whole a ∨ ξ = half a) :
    ∃ N : PolishSubgroup (ℕ → Multiplicative ℤ),
      ¬ IsOpen (N.subgroup : Set (ℕ → Multiplicative ℤ)) ∧
      @NonarchimedeanGroup N.subgroup _ N.topology ∧
      cosetBorelIndex N = ξ ∧
      @CountableStructuresClassifiability (ℕ → Multiplicative ℤ) (borel _)
        (fun x y ↦ (x, y) ∈ relation N.subgroup) := by
  let _ : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  obtain ⟨N, hOpen, hNA, _, hIndex⟩ :=
    thm_nonarch_cli_realization (G := Multiplicative ℤ) ξ hξ
  exact ⟨N, hOpen, hNA, hIndex, countableStructuresClassifiability_of_nonarchimedean_subgroup N hNA⟩

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.Realization
