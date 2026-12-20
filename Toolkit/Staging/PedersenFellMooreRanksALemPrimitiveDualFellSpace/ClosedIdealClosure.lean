module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.ClosedIdealStructure

/-!
# Norm closure of an algebraic two-sided ideal

Taking norm closure preserves two-sided absorption because multiplication by a
fixed element is continuous. This lets quotient constructions handle arbitrary
algebraic ideals without assuming that the original ideal is closed or selfadjoint.
-/

@[expose] public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- For [a two-sided ideal in a complex C*-algebra](hyp:A,hA,I), its
[norm closure as a two-sided ideal](goal) uses [the ideal's additive subgroup](step:1)
and [its norm closure, with continuous left and right multiplication retaining
two-sided absorption](step:2). -/
def twoSidedIdealNormClosure {A : Type u} [hA : NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) : TwoSidedIdeal A :=
  let J : AddSubgroup A :=
    { carrier := I
      zero_mem' := I.zero_mem
      add_mem' := I.add_mem
      neg_mem' := I.neg_mem }
  TwoSidedIdeal.mk' (closure (I : Set A)) J.topologicalClosure.zero_mem
    J.topologicalClosure.add_mem J.topologicalClosure.neg_mem
    (by
      intro a b hb
      exact (closure_minimal
        (t := (fun x : A ↦ a * x) ⁻¹' closure (I : Set A))
        (fun x hx ↦ subset_closure (I.mul_mem_left a x hx))
        (isClosed_closure.preimage (continuous_const.mul continuous_id))) hb)
    (by
      intro a b ha
      exact (closure_minimal
        (t := (fun x : A ↦ x * b) ⁻¹' closure (I : Set A))
        (fun x hx ↦ subset_closure (I.mul_mem_right x b hx))
        (isClosed_closure.preimage (continuous_id.mul continuous_const))) ha)

/-- For [a two-sided ideal in a complex C*-algebra](hyp:A,hA,I),
[its norm closure has exactly the elements in the topological closure of the ideal](goal). -/
theorem coe_twoSidedIdealNormClosure {A : Type u} [hA : NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) :
    (twoSidedIdealNormClosure I : Set A) = closure (I : Set A) := by
  ext x
  unfold twoSidedIdealNormClosure
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

end Toolkit.Tricks.Analysis.Normed
