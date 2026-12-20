module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateBasic
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Joint evaluation on the bounded weak-star quasi-state space

Boundedness controls the change in the argument. Weak-star continuity
controls the change in the functional at a fixed argument.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter Topology
open Toolkit.Tricks.Analysis.Normed

universe u

/-- Evaluation is jointly continuous on quasi-states and algebra elements,
with the weak-star and norm topologies, respectively. -/
theorem continuous_quasiState_evaluation (A : Type u) [NonUnitalCStarAlgebra A] :
    Continuous (fun p : quasiStateSpace A × A => p.1.val p.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  change Tendsto (fun p : quasiStateSpace A × A => p.1.val p.2)
    (𝓝 z) (𝓝 (z.1.val z.2))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hArgument :=
    Metric.tendsto_nhds.mp
      (continuous_snd.continuousAt :
        ContinuousAt (Prod.snd : quasiStateSpace A × A → A) z) (ε / 2) (half_pos hε)
  have hFixed : Continuous (fun p : quasiStateSpace A × A => p.1.val z.2) :=
    (WeakDual.eval_continuous z.2).comp (continuous_subtype_val.comp continuous_fst)
  have hFunctional := Metric.tendsto_nhds.mp (hFixed.continuousAt (x := z)) (ε / 2) (half_pos hε)
  filter_upwards [hArgument, hFunctional] with x h₁ h₂
  have hBound : dist (x.1.val x.2) (x.1.val z.2) ≤ dist x.2 z.2 := by
    simp only [dist_eq_norm]
    change ‖x.1.val.toStrongDual x.2 - x.1.val.toStrongDual z.2‖ ≤ ‖x.2 - z.2‖
    rw [← map_sub]
    calc
      ‖x.1.val.toStrongDual (x.2 - z.2)‖ ≤ ‖x.1.val.toStrongDual‖ * ‖x.2 - z.2‖ :=
        x.1.val.toStrongDual.le_opNorm _
      _ ≤ 1 * ‖x.2 - z.2‖ := mul_le_mul_of_nonneg_right x.1.property.2 (norm_nonneg _)
      _ = ‖x.2 - z.2‖ := one_mul _
  calc
    dist (x.1.val x.2) (z.1.val z.2) ≤
        dist (x.1.val x.2) (x.1.val z.2) + dist (x.1.val z.2) (z.1.val z.2) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hBound.trans_lt h₁) h₂
    _ = ε := add_halves ε

/-- The evaluation coordinates of inverse unitary conjugation are
continuous jointly in the unitary and the quasi-state. -/
theorem continuous_quasiState_conjugated_evaluation
    {A : Type u} [CStarAlgebra A] (a : A) :
    Continuous (fun p : unitary A × quasiStateSpace A =>
      p.2.val (star (p.1 : A) * a * (p.1 : A))) := by
  have hUnitary : Continuous (fun p : unitary A × quasiStateSpace A => (p.1 : A)) :=
    continuous_subtype_val.comp continuous_fst
  have hConjugate : Continuous (fun p : unitary A × quasiStateSpace A =>
      star (p.1 : A) * a * (p.1 : A)) :=
    ((continuous_star.comp hUnitary).mul continuous_const).mul hUnitary
  exact (continuous_quasiState_evaluation A).comp (continuous_snd.prodMk hConjugate)

end Papers.DixmierSpectra260926319v2.Certificate
