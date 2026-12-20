module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootPolish
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set
open scoped ENNReal

variable (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The real Banach row model for summable rows and for increments of vanishing
bounded-variation rows. -/
abbrev LinearL1Rows := lp (fun _ : ℕ ↦ Z) (1 : ℝ≥0∞)

/-- Evaluation of an actual summable row is linear and continuous into the
coordinate product. -/
def summableRowLinear : LinearL1Rows Z →L[ℝ] (ℕ → Z) where
  toFun f n := f n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun n ↦ (l1Row_lipschitz_eval (Multiplicative Z) n).continuous

theorem summableRowLinear_injective : Function.Injective (summableRowLinear Z) :=
  l1RowHom_injective (Multiplicative Z)

theorem range_summableRowLinear :
    Set.range (summableRowLinear Z) =
      (CofinalSystem.finiteLengthRows (normGroupNorm (Multiplicative Z)) : Set (ℕ → Multiplicative Z)) :=
  l1RowHom_range (Multiplicative Z)

variable [CompleteSpace Z]

local instance multiplicativeCompleteSpace : CompleteSpace (Multiplicative Z) :=
  inferInstanceAs (CompleteSpace Z)

/-- The tail-sum map converts the real ℓ¹ increment model into the exact
vanishing bounded-variation row. -/
noncomputable def variationRowLinear : LinearL1Rows Z →L[ℝ] (ℕ → Z) where
  toFun f n := ∑' k : ℕ, f (k + n)
  map_add' f g := (l1TailHom (Multiplicative Z)).map_mul f g
  map_smul' c f := by
    funext n
    change (∑' k : ℕ, c • f (k + n)) = c • ∑' k : ℕ, f (k + n)
    exact Summable.tsum_const_smul c ((summable_nat_add_iff n).2 (l1_entries_summable (Multiplicative Z) f))
  cont := continuous_pi fun n ↦ (l1Tail_lipschitz_eval (Multiplicative Z) n).continuous

theorem variationRowLinear_injective : Function.Injective (variationRowLinear Z) :=
  l1TailHom_injective (Multiplicative Z)

theorem range_variationRowLinear :
    Set.range (variationRowLinear Z) =
      (CofinalSystem.finiteVariationRows (normGroupNorm (Multiplicative Z)) : Set (ℕ → Multiplicative Z)) :=
  l1TailHom_range (Multiplicative Z)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
