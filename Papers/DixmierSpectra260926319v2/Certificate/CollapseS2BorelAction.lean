module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelAction

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology
open Toolkit.Foundations.Operator.Schatten

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

local instance strongTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance

/-- The joint conjugation action on an abstract Hilbert--Schmidt ideal is measurable when the
source carries the Borel sigma-algebra of the product topology (strong operator topology on
unitaries times the norm topology on the ideal). This statement does not identify that sigma-
algebra with the product of the separate Borel sigma-algebras. It also does not assert descent to
the projective-unitary quotient, measurability of the paper's cocycle over `X`, or measurability of
the induced action on the `L²` field. -/
theorem measurable_joint_conjugation_hs (hs : HilbertSchmidtIdeal H) :
    @Measurable ((H ≃ₗᵢ[ℂ] H) × hs.Space) hs.Space
      (borel ((H ≃ₗᵢ[ℂ] H) × hs.Space)) (borel hs.Space)
      (fun p : (H ≃ₗᵢ[ℂ] H) × hs.Space => conjugationLinear hs p.1 p.2) :=
  (continuous_joint_conjugation_hs hs).borel_measurable

/-- The same Borel-measurability statement for the canonical Schatten-2 space. The source sigma-
algebra is the Borel sigma-algebra of the strong-times-norm product topology. -/
theorem measurable_joint_conjugation_schatten2 :
    @Measurable ((H ≃ₗᵢ[ℂ] H) × Schatten2 H) (Schatten2 H)
      (borel ((H ≃ₗᵢ[ℂ] H) × Schatten2 H)) (borel (Schatten2 H))
      (fun p : (H ≃ₗᵢ[ℂ] H) × Schatten2 H =>
        conjugationLinear (hsData H) p.1 p.2) :=
  (continuous_joint_conjugation_hs (hsData H)).borel_measurable

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelAction

end
