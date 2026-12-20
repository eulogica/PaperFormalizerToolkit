module
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2CocyclePointwise

/-!
PF-034 checkpoint for the L² representation in the proof of Theorem 4.1. This module transfers
pointwise projective-conjugation isometries to the Lp seminorm and records the inverse-shift
AEEqFun formula. The full L² operator and its representation laws are not yet proved here.
-/

@[expose] public section

noncomputable section

universe u v w

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2Representation

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2CocyclePointwise
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotient
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotientGroup
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology
open Toolkit.Foundations.Operator.Schatten
open MeasureTheory
open Topology
open scoped MeasureTheory ENNReal

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]
variable {Γ : Type v} [Group Γ]
variable {X : Type w} [MeasurableSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

local instance : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  CollapseS2L2CocyclePointwise.strongTopology
local instance : MeasurableSpace (ProjectiveUnitary (H := H)) :=
  CollapseS2L2CocyclePointwise.projectiveBorelMeasurableSpace
local instance : BorelSpace (ProjectiveUnitary (H := H)) :=
  CollapseS2L2CocyclePointwise.projectiveBorelSpace

/-- Pointwise conjugation by a measurable projective-unitary field preserves every Lp seminorm.
The equality follows from the phase-independent fiber isometry proved in the imported certificate. -/
theorem eLpNorm_projectiveTwistAEEqFun (p : ℝ≥0∞)
    (q : X → ProjectiveUnitary (H := H)) (hq : Measurable q)
    (f : X →ₘ[μ] Schatten2 H) :
    eLpNorm (projectiveTwistAEEqFun q hq f) p μ = eLpNorm f p μ := by
  apply eLpNorm_congr_norm_ae
  filter_upwards [coeFn_projectiveTwistAEEqFun q hq f] with x hx
  rw [hx]
  exact (projectiveConjugationIsometryEquiv (hsData H) (q x)).norm_map (f x)

/-- The inverse-shift projective cocycle transform preserves Lp seminorms, using the
measure-preserving inverse translate and the pointwise fiber isometry. -/
theorem eLpNorm_inducedSchatten2AEEqFun (p : ℝ≥0∞)
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) (g : Γ)
    (f : X →ₘ[μ] Schatten2 H) :
    eLpNorm (inducedSchatten2AEEqFun c g f) p μ = eLpNorm f p μ := by
  rw [inducedSchatten2AEEqFun, eLpNorm_projectiveTwistAEEqFun]
  exact AEEqFun.eLpNorm_compMeasurePreserving f (c.measurePreserving g⁻¹)

/-- The inverse-shift projective cocycle transform sends L2 functions to L2 functions. -/
theorem inducedSchatten2AEEqFun_mem_L2
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) (g : Γ)
    (f : Lp (Schatten2 H) 2 μ) :
    inducedSchatten2AEEqFun c g (f : X →ₘ[μ] Schatten2 H) ∈ Lp (Schatten2 H) 2 μ := by
  rw [Lp.mem_Lp_iff_eLpNorm_lt_top, eLpNorm_inducedSchatten2AEEqFun 2 c g]
  exact Lp.eLpNorm_lt_top f

/-- On AEEqFun representatives, the L2 transform is almost everywhere the formula from the
paper: inverse translation followed by projective conjugation. -/
theorem coeFn_inducedSchatten2AEEqFun
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) (g : Γ)
    (f : X →ₘ[μ] Schatten2 H) :
    inducedSchatten2AEEqFun c g f =ᵐ[μ] inducedSchatten2Function c g (f : X → Schatten2 H) := by
  have hshift := AEEqFun.coeFn_compMeasurePreserving f (c.measurePreserving g⁻¹)
  have htwist := coeFn_projectiveTwistAEEqFun
    (fun x => c.value g (g⁻¹ • x)) (measurable_inducedProjectiveField c g)
    (f.compMeasurePreserving (fun x => g⁻¹ • x) (c.measurePreserving g⁻¹))
  filter_upwards [hshift, htwist] with x hshift htwist
  change projectiveTwistAEEqFun (fun x => c.value g (g⁻¹ • x))
      (measurable_inducedProjectiveField c g)
      (f.compMeasurePreserving (fun x => g⁻¹ • x) (c.measurePreserving g⁻¹)) x =
    projectiveConjugationIsometryEquiv (hsData H) (c.value g (g⁻¹ • x)) (f (g⁻¹ • x))
  rw [htwist, hshift]
  rfl

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2Representation

end
