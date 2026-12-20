module

public import Papers.ComplexityPolishSubgroups20261115.TTheoremMain
public import Mathlib.Topology.Instances.Int

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set FractionalOrdinal CosetComplexity

/-- The integer-power realization clause of the introductory classification. -/
theorem exists_intPower_of_realizationIndexZ (ξ : FractionalOrdinal) (hξ : ξ ∈ realizationIndexZ) :
    ∃ H : PolishSubgroup (ℕ → Multiplicative ℤ),
      ¬ IsOpen (H.subgroup : Set (ℕ → Multiplicative ℤ)) ∧ cosetBorelIndex H = ξ := by
  obtain ⟨H, hNotOpen, _, _, hIndex⟩ := theorem_main (K := Multiplicative ℤ) ξ hξ
  exact ⟨H, hNotOpen, hIndex⟩

end Papers.ComplexityPolishSubgroups20261115
