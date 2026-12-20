module

public import Toolkit.Foundations.Operator.CStarFiniteColumn
public import Toolkit.Foundations.Operator.CStarModuleCompletedInner
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The standard completed Hilbert C*-module on a set of columns

Its pre-Hilbert module consists of finitely supported columns. The
opposite algebra encodes right multiplication by the original
coefficients. This type also applies to the Fock module indexed by words.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open UniformSpace

variable {I A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

instance : UniformContinuousConstSMul A (CStarFiniteColumn I A) where
  uniformContinuous_const_smul a := by
    have h : LipschitzWith ‖a‖₊ (fun x : CStarFiniteColumn I A => a • x) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have hsub : a • x - a • y = a • (x - y) := by
        let e := WithCStarModule.equiv A (I →₀ A)
        apply e.injective
        change e (a • x - a • y) = e (a • (x - y))
        simpa only [e, WithCStarModule.equiv_sub, WithCStarModule.equiv_smul] using
          (smul_sub a (e x) (e y)).symm
      rw [dist_eq_norm, dist_eq_norm, hsub]
      exact cstarModule_norm_smul_le a (x - y)
    exact h.uniformContinuous

/-- Standard right Hilbert-module columns over a C*-algebra. -/
abbrev CStarStandardColumn (I A : Type*) [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :=
  Completion (CStarFiniteColumn I Aᵐᵒᵖ)

instance [OrderClosedTopology Aᵐᵒᵖ] : CStarModule Aᵐᵒᵖ (CStarStandardColumn I A) :=
  cstarModuleCompletion (A := Aᵐᵒᵖ)

theorem standardColumn_norm_single [DecidableEq I] (i : I) (a : A) :
    ‖(((WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ)).symm
      (Finsupp.single i (MulOpposite.op a)) : CStarFiniteColumn I Aᵐᵒᵖ) :
      CStarStandardColumn I A)‖ = ‖a‖ := by
  rw [Completion.norm_coe, norm_finiteColumn_single] <;> rfl

#print axioms standardColumn_norm_single

end Toolkit.Foundations.Operator
