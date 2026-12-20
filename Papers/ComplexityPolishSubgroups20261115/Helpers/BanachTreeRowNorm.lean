module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTree
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceStageTopology

/-!
# The exact finite-row supremum behind the compactified row norm

The infinity value is the limit of the finite entries, so adjoining it does not
change the supremum norm. This bridges the actual C(OnePoint Nat,Z) factor with
the manuscript's c(N;Z) norm. No boundedness premise is added to a caller.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set
open scoped OnePoint

variable {Z : Type*} [NormedAddCommGroup Z]

/-- The compactified norm has exactly the bounds imposed by finite row entries. -/
theorem convergentRow_norm_le_iff (f : C(OnePoint ℕ, Z)) (r : ℝ) :
    ‖f‖ ≤ r ↔ ∀ n : ℕ, ‖f n‖ ≤ r := by
  simpa only [dist_zero_right, ContinuousMap.coe_zero, Pi.zero_apply] using
    (SequenceGroups.CofinalSystem.convergentRow_dist_le_iff f 0 r)

/-- The actual norm equals the finite-coordinate real supremum, with boundedness proved. -/
theorem convergentRow_norm_eq_sSup_nat (f : C(OnePoint ℕ, Z)) :
    ‖f‖ = sSup (Set.range (fun n : ℕ ↦ ‖f n‖)) := by
  have hb : BddAbove (Set.range (fun n : ℕ ↦ ‖f n‖)) := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact f.norm_coe_le_norm n
  apply le_antisymm
  · apply (convergentRow_norm_le_iff f _).2
    intro n
    exact le_csSup hb ⟨n, rfl⟩
  · have hn : (Set.range (fun n : ℕ ↦ ‖f n‖)).Nonempty :=
      ⟨‖f (0 : ℕ)‖, ⟨0, rfl⟩⟩
    apply csSup_le hn
    rintro _ ⟨n, rfl⟩
    exact f.norm_coe_le_norm n

end Papers.ComplexityPolishSubgroups20261115.BanachTree
