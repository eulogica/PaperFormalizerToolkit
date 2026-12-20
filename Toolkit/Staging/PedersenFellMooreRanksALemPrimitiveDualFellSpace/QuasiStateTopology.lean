module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateBasic

/-!
# Compactness and convexity of the quasi-state space

These are functional-analytic properties of the positive dual unit ball. They do not use
primitive ideals, GNS representations, or norm-attaining states.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- The [quasi-state space of a complex C*-algebra](hyp:A,hA)
[is compact in the weak-star topology](goal).

Use WeakDual.isCompact_closedBall. Positivity is the intersection, over algebra elements,
of the closed conditions on the real and imaginary parts of evaluation at an adjoint square.
Do not use the norm topology on StrongDual for compactness.
-/
theorem isCompact_quasiStateSpace : IsCompact (quasiStateSpace A) := by
  have hpos : IsClosed {f : WeakDual ℂ A |
      ∀ a : A, 0 ≤ (f (star a * a)).re ∧ (f (star a * a)).im = 0} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro a
    exact (isClosed_le continuous_const
      (Complex.continuous_re.comp (WeakDual.eval_continuous (star a * a)))).inter
      (isClosed_eq (Complex.continuous_im.comp
        (WeakDual.eval_continuous (star a * a))) continuous_const)
  have hball := WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := A) 0 1
  have heq : quasiStateSpace A =
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ A) 1) ∩
      {f : WeakDual ℂ A |
        ∀ a : A, 0 ≤ (f (star a * a)).re ∧ (f (star a * a)).im = 0} := by
    ext f
    simp only [quasiStateSpace, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact and_comm
  rw [heq]
  exact hball.inter_right hpos

/-- The [quasi-state space of a complex C*-algebra](hyp:A,hA)
[is closed under real convex combinations](goal).

Combine positivity of evaluations with convexity of the closed operator-norm unit ball.
-/
theorem convex_quasiStateSpace : Convex ℝ (quasiStateSpace A) := by
  intro f hf g hg r s hr hs hrs
  constructor
  · intro a
    change 0 ≤ (r • f (star a * a) + s • g (star a * a)).re ∧
      (r • f (star a * a) + s • g (star a * a)).im = 0
    constructor
    · simpa only [Complex.add_re, Complex.smul_re, smul_eq_mul] using
        add_nonneg (mul_nonneg hr (hf.1 a).1) (mul_nonneg hs (hg.1 a).1)
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, (hf.1 a).2, (hg.1 a).2,
        mul_zero, add_zero]
  · change ‖r • f.toStrongDual + s • g.toStrongDual‖ ≤ 1
    calc
      ‖r • f.toStrongDual + s • g.toStrongDual‖ ≤
          ‖r • f.toStrongDual‖ + ‖s • g.toStrongDual‖ := norm_add_le _ _
      _ = r * ‖f.toStrongDual‖ + s * ‖g.toStrongDual‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs]
      _ ≤ r * 1 + s * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hf.2 hr)
          (mul_le_mul_of_nonneg_left hg.2 hs)
      _ = 1 := by simpa only [mul_one] using hrs

end Toolkit.Tricks.Analysis.Normed
