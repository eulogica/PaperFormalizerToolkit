module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.PowerBaseRealization
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.PowerRealization

open Topology FractionalOrdinal CosetComplexity

variable {G : Type*} [Group G]

/-- Pairing the two coordinates identifies the iterated countable power
with the ordinary countable power. -/
def natPowerSquareEquiv : (ℕ → ℕ → G) ≃* (ℕ → G) where
  toEquiv :=
    { toFun := fun x n ↦ x (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2
      invFun := fun y i j ↦ y (Nat.pairEquiv (i, j))
      left_inv := fun x ↦ by
        funext i j
        simp only [Equiv.symm_apply_apply]
      right_inv := fun y ↦ by
        funext n
        simpa only [Prod.mk.eta] using congrArg y (Nat.pairEquiv.apply_symm_apply n) }
  map_mul' := fun _ _ ↦ rfl

theorem continuous_natPowerSquareEquiv [TopologicalSpace G] :
    Continuous (natPowerSquareEquiv (G := G)) :=
  continuous_pi fun k ↦ (continuous_apply (Nat.pairEquiv.symm k).2).comp
    (continuous_apply (Nat.pairEquiv.symm k).1)

theorem continuous_natPowerSquareEquiv_symm [TopologicalSpace G] :
    Continuous (natPowerSquareEquiv (G := G)).symm :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (Nat.pairEquiv (i, j))

/-- The reduction to a nondiscrete base and the closed base example
in Remark 9.2, together with the actual countable-power equivalence. -/
theorem remark_nondiscrete_power [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [Nontrivial G] :
    (¬ DiscreteTopology (ℕ → G)) ∧
      Continuous (natPowerSquareEquiv (G := G)) ∧
      Continuous (natPowerSquareEquiv (G := G)).symm ∧
      ∃ N : PolishSubgroup (ℕ → G), N.subgroup = ⊥ ∧
        ¬ IsOpen (N.subgroup : Set (ℕ → G)) ∧
        cosetBorelIndex N = whole CountableOrdinal.zero := by
  obtain ⟨N, hBot, hNonopen, _, _, hIndex⟩ := exists_natPower_trivialExample (G := G)
  exact ⟨nondiscrete_natPower, continuous_natPowerSquareEquiv,
    continuous_natPowerSquareEquiv_symm, N, hBot, hNonopen, hIndex⟩

end Papers.ComplexityPolishSubgroups20261115.PowerRealization
