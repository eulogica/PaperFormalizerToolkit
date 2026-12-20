module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.NoZeroSMulDivisors.Basic
public import Mathlib.Algebra.NoZeroSMulDivisors.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Nontrivial.Defs
public import Mathlib.Order.Atoms
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.SimpleRing.Defs
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Toolkit.Foundations.Algebra.SimpleRings

Simplicity of endomorphism and matrix rings and its consequences for surjectivity of algebra actions.
-/

public section

namespace Toolkit.Foundations.Algebra.Module.End

section

universe u

/-- [The ring of complex linear operators on a nonzero finite-dimensional complex
vector space is simple: its only two-sided ideals are zero and the entire ring](goal). -/
-- @node: finiteDimensional_end_isSimpleRing
lemma isSimpleRing_of_finiteDimensional {H : Type*} [AddCommGroup H] [Module ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H] : IsSimpleRing (Module.End ℂ H) := by
  classical
  have : Nonempty (Fin (Module.finrank ℂ H)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  let e := (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ H)).toRingEquiv
  exact ⟨e.mapTwoSidedIdeal.isSimpleOrder⟩

end

end Toolkit.Foundations.Algebra.Module.End
