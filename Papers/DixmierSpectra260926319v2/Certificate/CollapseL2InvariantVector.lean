module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2LinearAction
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseErgodicTraceState
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Pointwise consequences of an invariant L² vector

A nonzero invariant L² class has a representative satisfying the
forward covariance equations almost everywhere. For an ergodic action,
its pointwise Hilbert–Schmidt norm has a positive essential value.
Countability of the group makes the covariance equations simultaneous.
-/

@[expose] public section

universe u v w

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory
open scoped ENNReal MeasureTheory
open Toolkit.Foundations.Operator.Schatten
open CollapseS2L2CocyclePointwise CollapseS2L2Representation CollapseS2L2LinearAction
open CollapseS2PhaseQuotientGroup

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]
variable {Γ : Type v} [Group Γ]
variable {X : Type w} [MeasurableSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- Change variables in the inverse-shift formula for an invariant vector. -/
theorem ae_forward_covariance_of_L2_invariant
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ)
    (F : Lp (Schatten2 H) 2 μ)
    (hInvariant : ∀ g, inducedSchatten2L2Unitary c g F = F) (g : Γ) :
    ∀ᵐ x ∂μ, F (g • x) =
      projectiveConjugationIsometryEquiv (hsData H) (c.value g x) (F x) := by
  have hClass :
      inducedSchatten2AEEqFun c g (F : X →ₘ[μ] Schatten2 H) =
        (F : X →ₘ[μ] Schatten2 H) := by
    have h := hInvariant g
    change inducedSchatten2L2LinearMap c g F = F at h
    exact congrArg (fun f : Lp (Schatten2 H) 2 μ => (f : X →ₘ[μ] Schatten2 H)) h
  have hOnRepresentatives := coeFn_inducedSchatten2AEEqFun c g (F : X →ₘ[μ] Schatten2 H)
  rw [hClass] at hOnRepresentatives
  have hShift := (c.measurePreserving g).quasiMeasurePreserving.ae
    hOnRepresentatives
  filter_upwards [hShift] with x hx
  change F (g • x) =
    projectiveConjugationIsometryEquiv (hsData H) (c.value g (g⁻¹ • (g • x)))
      (F (g⁻¹ • (g • x))) at hx
  simpa only [inv_smul_smul] using hx

/-- An invariant nonzero L² vector gives a simultaneous covariant field
of constant positive norm on a full-measure set. -/
theorem ae_simultaneous_covariance_and_positive_norm_of_L2_invariant
    [Countable Γ] [ErgodicSMul Γ X μ]
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ)
    (F : Lp (Schatten2 H) 2 μ) (hF : F ≠ 0)
    (hInvariant : ∀ g, inducedSchatten2L2Unitary c g F = F) :
    ∃ t : ℝ, 0 < t ∧ ∀ᵐ x ∂μ, ‖F x‖ = t ∧
      ∀ g : Γ, F (g • x) =
        projectiveConjugationIsometryEquiv (hsData H) (c.value g x) (F x) := by
  have hCovariance (g : Γ) := ae_forward_covariance_of_L2_invariant c F hInvariant g
  have hNormMeas : Measurable (fun x => ‖F x‖) :=
    (AEEqFun.stronglyMeasurable (F : X →ₘ[μ] Schatten2 H)).norm.measurable
  have hNormInvariant (g : Γ) : ∀ᵐ x ∂μ, ‖F (g • x)‖ = ‖F x‖ := by
    filter_upwards [hCovariance g] with x hx
    rw [hx, LinearIsometryEquiv.norm_map]
  obtain ⟨t, ht⟩ := ae_eq_const_of_ergodic_smul_invariant (G := Γ)
    (fun x => ‖F x‖) hNormMeas hNormInvariant
  obtain ⟨x, hx⟩ := ht.exists
  have ht_nonneg : 0 ≤ t := hx ▸ norm_nonneg (F x)
  have ht_nonzero : t ≠ 0 := by
    intro hZero
    apply hF
    apply Lp.ext
    filter_upwards [ht, Lp.coeFn_zero (Schatten2 H) (2 : ℝ≥0∞) μ] with x hx hLpZero
    exact (norm_eq_zero.mp (hx.trans hZero)).trans hLpZero.symm
  exact ⟨t, lt_of_le_of_ne ht_nonneg ht_nonzero.symm, ht.and (ae_all_iff.mpr hCovariance)⟩

end Papers.DixmierSpectra260926319v2.Certificate
