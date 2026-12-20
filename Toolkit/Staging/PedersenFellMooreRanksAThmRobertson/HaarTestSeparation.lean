module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Complex.Basic

/-! Private test-function separation bridge for the extreme coefficient proof. -/

public section

universe u

open MeasureTheory

namespace Toolkit.Tricks.Topology

theorem exists_integrable_test_detecting_continuous
    {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (d : X → ℂ) (hd : Continuous d) (x : X) (hx : d x ≠ 0) :
    ∃ h : X → ℂ, Continuous h ∧ HasCompactSupport h ∧ Integrable h μ ∧
      (∫ y, h y * d y ∂μ) ≠ 0 := by
  obtain ⟨u, hucompact, hunonneg, hux⟩ := exists_continuous_nonneg_pos x
  let h : X → ℂ := fun y ↦ u y • star (d y)
  let f : X → ℝ := fun y ↦ u y * ‖d y‖ ^ 2
  have hc : Continuous h := u.continuous.smul hd.star
  have hcompact : HasCompactSupport h := hucompact.smul_right
  have fc : Continuous f := u.continuous.mul (hd.norm.pow 2)
  have fcompact : HasCompactSupport f := hucompact.mul_right
  have hproduct (y : X) : h y * d y = (f y : ℂ) := by
    dsimp [h, f]
    rw [mul_assoc, Complex.conj_mul']
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  have hpositive : 0 < ∫ y, f y ∂μ :=
    fc.integral_pos_of_hasCompactSupport_nonneg_nonzero fcompact
      (fun y ↦ mul_nonneg (hunonneg y) (sq_nonneg _))
      (mul_ne_zero hux (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  refine ⟨h, hc, hcompact, hc.integrable_of_hasCompactSupport hcompact, ?_⟩
  intro hz
  simp_rw [hproduct] at hz
  rw [integral_complex_ofReal] at hz
  exact hpositive.ne' (Complex.ofReal_eq_zero.mp hz)

theorem continuous_eq_zero_of_integrable_tests
    {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (d : X → ℂ) (hd : Continuous d)
    (htest : ∀ h : X → ℂ, Continuous h → HasCompactSupport h → Integrable h μ →
      (∫ y, h y * d y ∂μ) = 0) : d = 0 := by
  funext x
  by_contra hx
  obtain ⟨h, hc, hcompact, hi, hdetect⟩ :=
    exists_integrable_test_detecting_continuous μ d hd x hx
  exact hdetect (htest h hc hcompact hi)


end Toolkit.Tricks.Topology
