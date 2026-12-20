module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePrintedInsertionContinuity

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open TopologicalSpace SequenceGroups
open scoped ZeroAtInfty

noncomputable section

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The printed insertion as a continuous linear map into the actual projective
Fréchet topology on the literal predecessor space. -/
def printedInsertionBeforeLinear (s : CofinalSystem) {α γ : CountableOrdinal}
    (hγ : 0 < γ.val) (v : s.Node α) (hv : (s.level v).val = γ.val) :
    let := beforeAddCommGroup s (Z := Z) (α := α) hγ.ne'
    let := beforeModule s (Z := Z) (α := α) hγ.ne'
    let := beforeTopology s (Z := Z) (α := α) γ.val
    C₀(ℕ, Z) →L[ℝ] beforeSpace s (Z := Z) (α := α) γ.val := by
  let := beforeAddCommGroup s (Z := Z) (α := α) hγ.ne'
  let := beforeModule s (Z := Z) (α := α) hγ.ne'
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  let f (t : C₀(ℕ, Z)) := printedInsertionBefore s hγ v hv t (printedC0Tendsto t)
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, continuous_printedInsertionBefore s hγ v hv⟩
  · intro x y
    apply Subtype.ext
    rw [before_add_val s hγ.ne']
    exact funext fun l ↦ printedInsertionValue_add s hγ v hv x y l.val
  · intro c x
    apply Subtype.ext
    rw [before_smul_val s hγ.ne']
    exact funext fun l ↦ printedInsertionValue_smul s hγ v hv c x l.val

#print axioms printedInsertionBeforeLinear

end

end Papers.ComplexityPolishSubgroups20261115.BanachTree
