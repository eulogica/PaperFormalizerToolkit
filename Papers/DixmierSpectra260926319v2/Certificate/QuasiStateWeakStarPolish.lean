module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateTopology
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Bases

/-!
# The weak-star quasi-state space of a separable algebra

Evaluation on a countable norm-dense sequence embeds the compact
quasi-state space as a closed subset of a countable product of copies
of the complex numbers.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace
open Toolkit.Tricks.Analysis.Normed

universe u

/-- The values of a quasi-state on the fixed countable dense sequence of the algebra. -/
noncomputable def quasiStateDenseEvaluation (A : Type u)
    [NonUnitalCStarAlgebra A] [SeparableSpace A] : quasiStateSpace A → ℕ → ℂ :=
  fun f n => f.val (denseSeq A n)

/-- Dense evaluation identifies the compact quasi-state space with a closed subspace. -/
theorem isClosedEmbedding_quasiStateDenseEvaluation (A : Type u)
    [NonUnitalCStarAlgebra A] [SeparableSpace A] :
    Topology.IsClosedEmbedding (quasiStateDenseEvaluation A) := by
  have hContinuous : Continuous (quasiStateDenseEvaluation A) := by
    change Continuous (fun (f : quasiStateSpace A) (n : ℕ) => f.val (denseSeq A n))
    exact continuous_pi fun n =>
      (WeakDual.eval_continuous (denseSeq A n)).comp continuous_subtype_val
  have hInjective : Function.Injective (quasiStateDenseEvaluation A) := by
    intro f g h
    have hCoordinates : Set.EqOn (f.val.toStrongDual : A → ℂ)
        (g.val.toStrongDual : A → ℂ) (Set.range (denseSeq A)) := by
      rintro _ ⟨n, rfl⟩
      exact congrFun h n
    have hAll : (f.val.toStrongDual : A → ℂ) = (g.val.toStrongDual : A → ℂ) :=
      Continuous.ext_on (denseRange_denseSeq A) f.val.toStrongDual.continuous
        g.val.toStrongDual.continuous hCoordinates
    apply Subtype.ext
    apply WeakDual.toStrongDual.injective
    apply ContinuousLinearMap.ext
    intro x
    exact congrFun hAll x
  letI : CompactSpace (quasiStateSpace A) := isCompact_iff_compactSpace.mp isCompact_quasiStateSpace
  exact .of_continuous_injective_isClosedMap hContinuous hInjective hContinuous.isClosedMap

/-- The quasi-state space of a separable C*-algebra is Polish in its
actual weak-star subspace topology. -/
theorem polishSpace_quasiStateSpace (A : Type u)
    [NonUnitalCStarAlgebra A] [SeparableSpace A] :
    PolishSpace (quasiStateSpace A) :=
  (isClosedEmbedding_quasiStateDenseEvaluation A).polishSpace

end Papers.DixmierSpectra260926319v2.Certificate
