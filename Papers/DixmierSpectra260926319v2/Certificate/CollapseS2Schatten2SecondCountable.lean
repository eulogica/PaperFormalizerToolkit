module
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveBorelProduct

/-!
PF-030 candidate: prove that the canonical Hilbert--Schmidt realization `Schatten2 H` is
separable, hence second countable, whenever the separable Hilbert space `H` is presented with its
second-countable norm topology. The proof uses the continuous rank-one map, separability of its
complex linear span, and the already checked density of that span. It then instantiates the PF-029
Borel-product theorem for canonical Schatten-2. This does not formalize the paper's projective
cocycle over `X` or its induced `L²` representation.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Schatten2SecondCountable

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveBorelProduct
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotient
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology
open Papers.DixmierSpectra260926319v2.Helpers.NormalStates
open Toolkit.Foundations.Operator.Schatten

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

local instance strongTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance

/-- The canonical Hilbert--Schmidt space on a second-countable Hilbert space is separable.
Rank-one operators have separable range because they are the continuous image of `H × H`;
their complex span is separable and dense. -/
theorem separable_schatten2 : TopologicalSpace.SeparableSpace (Schatten2 H) := by
  let hs : HilbertSchmidtIdeal H := hsData H
  have hRankOne : TopologicalSpace.IsSeparable
      (Set.range (Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology.hsRankOneMap hs) : Set hs.Space) :=
    TopologicalSpace.isSeparable_range (Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology.continuous_hsRankOneMap hs)
  have hSpan : TopologicalSpace.IsSeparable
      (Submodule.span ℂ
        (Set.range fun p : H × H => hsRankOne hs p.1 p.2) : Set hs.Space) := by
    change TopologicalSpace.IsSeparable
      (Submodule.span ℂ
        (Set.range (Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology.hsRankOneMap hs)) : Set hs.Space)
    exact TopologicalSpace.IsSeparable.span (R := ℂ) (M := hs.Space) hRankOne
  have hDense : Dense (Submodule.span ℂ
      (Set.range fun p : H × H => hsRankOne hs p.1 p.2) : Set hs.Space) :=
    Papers.DixmierSpectra260926319v2.Helpers.NormalStates.hsRankOne_span_dense hs
  have hSpace : TopologicalSpace.SeparableSpace hs.Space := by
    apply (TopologicalSpace.isSeparable_univ_iff).mp
    simpa [hDense.closure_eq] using hSpan.closure
  simpa [Schatten2, hsData, hs] using hSpace

/-- The canonical Schatten-2 space is second countable for separable `H`. -/
theorem secondCountable_schatten2 : SecondCountableTopology (Schatten2 H) := by
  letI : TopologicalSpace.SeparableSpace (Schatten2 H) := separable_schatten2
  exact UniformSpace.secondCountable_of_separable (Schatten2 H)

/-- The Borel sigma algebra on the product topology of the projective unitary quotient and
canonical Schatten-2 is the product of the separate Borel sigma algebras. -/
theorem borelProduct_eq_schatten2 :
    MeasurableSpace.prod (borel (ProjectiveUnitary (H := H))) (borel (Schatten2 H)) =
      borel (ProjectiveUnitary (H := H) × Schatten2 H) := by
  letI : SecondCountableTopology (Schatten2 H) := secondCountable_schatten2
  simpa [Schatten2, hsData] using
    (borelProduct_eq (hsData H))

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Schatten2SecondCountable

end