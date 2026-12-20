module

public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularDiagonal
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Strong continuity of the regular diagonal

Finite-coordinate approximations to an ℓ² vector give continuous
coefficient fields. The common operator norm bound makes the
approximations converge uniformly in the point.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter
open scoped Topology

variable {Γ X : Type*} [SMul Γ X] [TopologicalSpace X] [CompactSpace X]
  [ContinuousConstSMul Γ X]

/-- The regular diagonal is strongly continuous in its evaluation point. -/
theorem continuous_regularPointDiagonal_apply (f : C(X, ℂ)) (v : CrossedPointL2 Γ) :
    Continuous (fun x : X => regularPointDiagonal x f v) := by
  classical
  let finiteApprox (s : Finset Γ) : CrossedPointL2 Γ := ∑ t ∈ s, lp.single 2 t (v t)
  have hPartial : Tendsto finiteApprox atTop (𝓝 v) :=
    lp.hasSum_single (p := 2) (by simp) v
  have hSingle (t : Γ) (x : X) :
      regularPointDiagonal x f (lp.single 2 t (v t) : CrossedPointL2 Γ) =
        (v t * f (t • x)) • (lp.single 2 t (1 : ℂ) : CrossedPointL2 Γ) := by
    have hs : (lp.single 2 t (v t) : CrossedPointL2 Γ) =
        v t • (lp.single 2 t (1 : ℂ) : CrossedPointL2 Γ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    calc
      regularPointDiagonal x f (lp.single 2 t (v t)) =
          v t • regularPointDiagonal x f (lp.single 2 t (1 : ℂ)) := by
        rw [hs, map_smul]
      _ = (v t * f (t • x)) • lp.single 2 t (1 : ℂ) := by
        rw [regularPointDiagonal_apply_single, smul_smul]
  have hContinuous (s : Finset Γ) :
      Continuous (fun x : X => regularPointDiagonal x f (finiteApprox s)) := by
    have heq (x : X) : regularPointDiagonal x f (finiteApprox s) =
        ∑ t ∈ s, (v t * f (t • x)) • (lp.single 2 t (1 : ℂ) : CrossedPointL2 Γ) := by
      simp only [finiteApprox, map_sum, hSingle]
    simp only [heq]
    exact continuous_finsetSum s fun t _ =>
      (continuous_const.mul (f.continuous.comp (continuous_const_smul t))).smul continuous_const
  have hUniform : TendstoUniformly
      (fun (s : Finset Γ) (x : X) => regularPointDiagonal x f (finiteApprox s))
      (fun x : X => regularPointDiagonal x f v) atTop := by
    refine Metric.tendstoUniformly_iff.mpr ?_
    intro ε hε
    let M := ‖f‖ + 1
    have hM : 0 < M := by dsimp [M]; positivity
    filter_upwards [(Metric.tendsto_nhds.mp hPartial) (ε / M) (div_pos hε hM)] with s hs
    intro x
    calc
      dist (regularPointDiagonal x f v) (regularPointDiagonal x f (finiteApprox s)) ≤
          ‖regularPointDiagonal (Γ := Γ) x f‖ * dist v (finiteApprox s) :=
        (regularPointDiagonal x f).dist_le_opNorm _ _
      _ ≤ M * dist v (finiteApprox s) := by
        apply mul_le_mul_of_nonneg_right _ dist_nonneg
        exact (norm_regularPointDiagonal_le (Γ := Γ) x f).trans
          (le_add_of_nonneg_right zero_le_one)
      _ < ε := by
        rw [dist_comm v (finiteApprox s)]
        simpa only [mul_comm] using (lt_div_iff₀ hM).mp hs
  exact hUniform.continuous (Eventually.of_forall hContinuous).frequently

end Papers.DixmierSpectra260926319v2.Certificate
