module
public import Papers.PedersenFellMooreRanks.Helpers.FullGroupCStarAnalyticClaims
public import Papers.PedersenFellMooreRanks.Helpers.CitedClaims
public import Papers.PedersenFellMooreRanks.Helpers.IntegratedOperatorContinuity

/-! # The complete Blackadar cited carrier from constructed and analytic parts

The first two clauses are proved from the actual completion. The exact remaining analytic
proposition is provided by the registered published source input. The conditional assembly
remains explicit, and the final full carrier is inhabited below.
-/
@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set
universe u v
-- @node: helper:blackadarFullGroup-constructed-clauses
/-- For [a locally compact Hausdorff group G](hyp:G), [the canonical map from its Haar L1
algebra into its full group C*-algebra has dense image, and the norm of each image equals the
supremum of the corresponding integrated operator norms over all strongly continuous unitary
representations in the same universe as G](goal).

The measurable structure on G is its Borel structure. -/
lemma blackadarFullGroup_constructed_clauses
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    letI : MeasurableSpace G := borel G
    letI : BorelSpace G := ⟨rfl⟩
    let j := fun f : HaarL1 G ↦ fullGroupCStarCompletionMap G
      (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)
    Dense (Set.range j) ∧
      ∀ f : HaarL1 G, ‖j f‖₊ =
        sSup (Set.range fun π : StronglyContinuousUnitaryRepresentation.{u, u} G ↦
          ‖integratedL1Form G π f‖₊) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  refine ⟨fullGroupCStarL1_denseRange G, ?_⟩
  intro f
  rw [fullGroupCStarCompletionMap_norm]
  exact congrFun (fullGroupCStarConstruction G).completion.seminorm_eq_universal f
end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
universe u v
-- @node: helper:blackadarFullGroupCStarCanonical-of-analytic
/-- Assuming [the full group C*-algebra analytic assertion](hyp:hAnalytic), [every locally
compact Hausdorff group has a dense canonical Haar L1 image in its full group C*-algebra with
norm given by the supremum of integrated operator norms; every L1-bounded complex star-algebra
homomorphism extends uniquely to that C*-algebra; each nondegenerate C*-algebra representation
comes from a unique strongly continuous unitary group action; and integration preserves the
bicommutant, irreducibility, and the property that the bicommutant's center consists of scalar
multiples of the identity](goal). -/
theorem blackadarFullGroupCStarCanonical_of_analytic
    (hAnalytic : blackadarFullGroupCStarAnalyticStatement.{u, v}) :
    CitedClaims.blackadarFullGroupCStarRepresentationStatement.{u, v} := by
  intro G _ _ _ _ _
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hConstructed := blackadarFullGroup_constructed_clauses G
  have hRemaining := hAnalytic G
  refine ⟨hConstructed.1, hConstructed.2, hRemaining.1, hRemaining.2.1, ?_⟩
  intro π
  have hπ := hRemaining.2.2 π
  exact ⟨hπ.1, hπ.2, factorProperty_iff_of_operatorSets_eq _ _ hπ.1⟩
end Papers.PedersenFellMooreRanks


namespace Papers.PedersenFellMooreRanks
universe u v
-- @node: helper:blackadar-full-group-canonical-proof
-- @quoted-node: lem:blackadar-full-group-cstar-representation
/-- [For every locally compact Hausdorff group, the canonical Haar L1 image is dense in the
full group C*-algebra and its norm is the supremum of integrated operator norms; L1-bounded
complex star-algebra homomorphisms extend uniquely to the full group C*-algebra; nondegenerate
representations arise from unique strongly continuous unitary group actions; and integration
preserves the bicommutant, irreducibility, and the property that the bicommutant's center consists
of scalar multiples of the identity](goal).

This combines the constructed universal completion with the published analytic input. -/
theorem blackadarFullGroupCStarCanonical :
    CitedClaims.blackadarFullGroupCStarRepresentationStatement.{u, v} :=
  blackadarFullGroupCStarCanonical_of_analytic blackadarFullGroupCStarAnalytic_source
end Papers.PedersenFellMooreRanks
