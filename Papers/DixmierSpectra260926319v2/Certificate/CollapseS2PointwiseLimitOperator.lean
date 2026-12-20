module
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Basic
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2DenseCoordinateTopology

/-!
PF-046 continuation: package a pointwise limit of uniformly bounded operators.

This is the operator-level step needed after the dense-coordinate convergence has been extended
from `A₀ × V₀` to every pair `(a, x)`. It does not yet construct those all-coordinate limits from
product convergence or prove that the resulting operators assemble into a representation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PointwiseLimitOperator

open Filter
open scoped Topology
open scoped CStarAlgebra
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace

universe u v

variable {E : Type u} {F : Type v}
  [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  [SeminormedAddCommGroup F] [NormedSpace ℂ F] [T2Space F]

/-- A pointwise limit of continuous linear maps with a common linear norm bound is itself a
continuous linear map, with the same bound. The proof first passes linearity and the bound to the
pointwise limit, then uses `LinearMap.mkContinuous`. -/
theorem exists_continuousLinearMap_of_pointwise_tendsto
    (f : ℕ → E →L[ℂ] F) (g : E → F) (C : ℝ)
    (hTendsto : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hBound : ∀ n x, ‖f n x‖ ≤ C * ‖x‖) :
    ∃ T : E →L[ℂ] F, (∀ x, T x = g x) ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖ := by
  have hgAdd (x y : E) : g (x + y) = g x + g y := by
    have hLeft := hTendsto (x + y)
    have hRight := (hTendsto x).add (hTendsto y)
    have hseq : (fun n => f n (x + y)) = fun n => f n x + f n y := by
      funext n
      exact (f n).map_add x y
    rw [hseq] at hLeft
    exact tendsto_nhds_unique hLeft hRight
  have hgSMul (c : ℂ) (x : E) : g (c • x) = c • g x := by
    have hLeft := hTendsto (c • x)
    have hRight := (hTendsto x).const_smul c
    have hseq : (fun n => f n (c • x)) = fun n => c • f n x := by
      funext n
      exact (f n).map_smul c x
    rw [hseq] at hLeft
    exact tendsto_nhds_unique hLeft hRight
  have hgBound (x : E) : ‖g x‖ ≤ C * ‖x‖ := by
    exact le_of_tendsto (hTendsto x).norm
      (Filter.Eventually.of_forall fun n => hBound n x)
  let L : E →ₗ[ℂ] F :=
    { toFun := g
      map_add' := hgAdd
      map_smul' := hgSMul }
  refine ⟨L.mkContinuous C hgBound, ?_, ?_⟩
  · intro x
    rfl
  · intro x
    exact hgBound x

variable {D : Type u} [CStarAlgebra D]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every represented operator has the common norm bound needed by the pointwise-limit lemma.
The remaining premise in the next theorem is convergence at every vector, which is stronger than
the countable-coordinate convergence currently supplied by the product limit. -/
theorem represented_operator_uniform_bound (π : ℕ → RepOn D H) (a : D) (n : ℕ) (x : H) :
    ‖π n a x‖ ≤ ‖a‖ * ‖x‖ := by
  calc
    ‖π n a x‖ ≤ ‖π n a‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖a‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_right
        (NonUnitalStarAlgHom.norm_apply_le (π n).toNonUnitalStarAlgHom a)
        (norm_nonneg _)

/-- A pointwise strong limit of a sequence of fixed-H representation operators is a bounded
operator with the same contractive estimate. This does not assert that limits at different
algebra elements form a representation. -/
theorem exists_representation_eval_limit_operator
    (π : ℕ → RepOn D H) (a : D) (g : H → H)
    (hTendsto : ∀ x, Tendsto (fun n => π n a x) atTop (𝓝 (g x))) :
    ∃ T : H →L[ℂ] H, (∀ x, T x = g x) ∧ ∀ x, ‖T x‖ ≤ ‖a‖ * ‖x‖ := by
  exact exists_continuousLinearMap_of_pointwise_tendsto
    (fun n => π n a) g ‖a‖ hTendsto (fun n x => represented_operator_uniform_bound π a n x)

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PointwiseLimitOperator

end
