module

public import Toolkit.Foundations.Operator.Schatten
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedResults
public import Papers.DixmierSpectra260926319v2.Certificate.CommonStateGNSCandidate
public import Papers.DixmierSpectra260926319v2.Certificate.CommonStateExtensionCandidate

@[expose] public section

universe u

namespace Papers.DixmierSpectra260926319v2.Certificate.CommonState

open Toolkit.Foundations.Operator.Schatten
open Toolkit.Tricks.Analysis.Normed
open Papers.DixmierSpectra260926319v2.Certificate.CommonStateGNSCandidate
open Papers.DixmierSpectra260926319v2.Certificate.CommonStateExtensionCandidate

/--
The common-state lemma: two irreducible representations with a common functional represented by
positive trace-one trace-class operators are unitarily equivalent. The function `θ` encodes the
paper's state through the two trace formulas; positivity and trace one are hypotheses on the
Schatten operators. Separability of the representation Hilbert spaces is inherited from the
paper's trace-class preliminaries.

The proof follows the paper's common cyclic representation, ambient intertwiner, nonzero S₂ slice,
and Schur steps. The density vectors are constructed from positive S₂ square roots with the trace
ideals of the toolkit. The GNS uniqueness and Schur steps use Theorems 6.36 and 6.29 of Dereziński
and Gérard, which are proved in `PublishedResults`.
-/
theorem paper_lem_common_state
    {A : Type u} [NonUnitalCStarAlgebra A]
    (π ρ : IrreducibleRepresentation A)
    [SecondCountableTopology π.val.H] [SecondCountableTopology ρ.val.H]
    (sπ : Schatten1 π.val.H) (sρ : Schatten1 ρ.val.H)
    (hπ_nonneg : 0 ≤ (traceData π.val.H).toOperator sπ)
    (hρ_nonneg : 0 ≤ (traceData ρ.val.H).toOperator sρ)
    (hπ_trace : (traceData π.val.H).trace sπ = 1)
    (hρ_trace : (traceData ρ.val.H).trace sρ = 1)
    (θ : A → ℂ)
    (hπ_state : ∀ a : A,
      (traceData π.val.H).trace
        ((traceData π.val.H).rightMultiply sπ (π.val.hom a)) = θ a)
    (hρ_state : ∀ a : A,
      (traceData ρ.val.H).trace
        ((traceData ρ.val.H).rightMultiply sρ (ρ.val.hom a)) = θ a) :
    ∃ U : π.val.H ≃ₗᵢ[ℂ] ρ.val.H,
      ∀ (a : A) (x : π.val.H), U (π.val.hom a x) = ρ.val.hom a (U x) := by
  obtain ⟨rπ, rρ, U, hrπ_norm, hrρ_norm, hUvec, hUInt⟩ :=
    commonTraceState_gnsCyclicSubrepresentations π ρ sπ sρ
      hπ_nonneg hρ_nonneg hπ_trace hρ_trace θ hπ_state hρ_state
  obtain ⟨T, hT_ne, hT_intertwines⟩ :=
    exists_nonzero_originalIntertwiner_of_cyclicS2Unitary
      π ρ rπ rρ hrπ_norm hrρ_norm U hUvec hUInt
  obtain ⟨_, V, _, _, hV_intertwines⟩ :=
    derezinskiGerard_theorem_6_29_schur π ρ T hT_ne hT_intertwines
  exact ⟨V, hV_intertwines⟩

end Papers.DixmierSpectra260926319v2.Certificate.CommonState

end