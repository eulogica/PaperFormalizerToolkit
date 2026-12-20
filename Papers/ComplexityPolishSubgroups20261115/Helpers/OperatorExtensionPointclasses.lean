module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRangeInverseCriterion
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorBoundedImages

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy CanonicalModels
open scoped Ordinal

universe u

section ClosedSubspace

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [PseudoMetrizableSpace Y]

/-- An inverse bound at `η` and an ambient range bound at its successor
put images of closed sets in that successor multiplicative class. -/
theorem isPi_image_of_closed_inverse_and_succ_range {f : X → Y}
    (hf : Function.Injective f) (η : CountableOrdinal)
    (hInv : InverseBorelClassLE (modelRangeInverse f) η)
    (hRange : IsPi Y (1 + η.val + 1) (range f))
    {C : Set X} (hC : IsClosed C) : IsPi Y (1 + η.val + 1) (f '' C) := by
  have hPos : (0 : Ordinal) < 1 + η.val := zero_lt_one.trans_le le_self_add
  have hInvSucc : InverseBorelClassLE (modelRangeInverse f) η.succ := by
    intro B hB
    let _ : PseudoMetricSpace (range f) := pseudoMetrizableSpacePseudoMetric (range f)
    rw [CountableOrdinal.succ_val, ← add_assoc]
    exact (hInv B hB).mono hPos (le_of_lt (lt_add_one _))
  have hRangeSucc : IsPi Y (1 + η.succ.val) (range f) := by
    simpa only [CountableOrdinal.succ_val, ← add_assoc] using hRange
  simpa only [CountableOrdinal.succ_val, ← add_assoc] using
    isPi_image_of_closed_inverse_and_range hf η.succ hInvSucc hRangeSucc hC

end ClosedSubspace

section Extension

variable {E X Y : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [PolishSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [PolishSpace Y]

/-- If an operator extends along a map of closed range, a bound on the larger
range at the first tested level would give the same bound on the original range. -/
theorem extension_range_not_isPi_of_original_not_isPi
    (η : CountableOrdinal) (T : E →L[ℝ] Y) (j : E →L[ℝ] X) (S : X →L[ℝ] Y)
    (hS : Function.Injective S) (hComp : S.comp j = T) (hj : IsClosed (range j))
    (hT : ¬ IsPi Y (1 + η.val + 1) (range T)) :
    ¬ IsPi Y (1 + η.val + 1) (range S) := by
  intro hRange
  have hInv := (operator_range_inverse_criterion S hS η).1.mp hRange
  have hImage := isPi_image_of_closed_inverse_and_succ_range hS η hInv hRange hj
  have hEq : (S : X → Y) '' range j = range T := by
    rw [← Set.range_comp]
    change range (S.comp j) = range T
    rw [hComp]
  exact hT (hEq ▸ hImage)

/-- Countably many transferred multiplicative slices supply the additive bound.
The original range obstruction gives the exact exclusion of the dual class. -/
theorem extension_range_additive_and_not_multiplicative
    (η : CountableOrdinal) (T : E →L[ℝ] Y) (j : E →L[ℝ] X) (S : X →L[ℝ] Y)
    (hS : Function.Injective S) (hComp : S.comp j = T) (hj : IsClosed (range j))
    (hT : ¬ IsPi Y (1 + η.val + 1) (range T))
    (D : ℕ → Set Y) (hCover : range S = ⋃ n, D n)
    (hD : ∀ n, IsPi Y (1 + η.val) (D n)) :
    IsSigma Y (1 + η.val + 1) (range S) ∧ ¬ IsPi Y (1 + η.val + 1) (range S) := by
  refine ⟨?_, extension_range_not_isPi_of_original_not_isPi η T j S hS hComp hj hT⟩
  rw [hCover]
  exact IsSigma.lowerUnion (fun _ ↦ 1 + η.val) D
    (fun _ ↦ ⟨zero_lt_one.trans_le le_self_add, lt_add_one _⟩) hD

end Extension

end Papers.ComplexityPolishSubgroups20261115
