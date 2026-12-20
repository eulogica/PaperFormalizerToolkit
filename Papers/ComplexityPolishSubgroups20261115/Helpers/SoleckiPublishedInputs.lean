module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiSourceAPI

/-!
# The exact published first-stage Solecki input and its actual consumers

The sole new mathematical input is Solecki1999, Lemma2.3 and its proof's Claim2,
printed pp351–352. The run's exact publication/type/provenance validators govern
adoption of this input. No source credit is claimed merely from this module text.
Canonical topology uniqueness and the full neighborhood-basis API are proved in
the imported local modules; minimum, nonarchimedean and transfinite conclusions
are not source axioms here.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter
open scoped Topology Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [PolishSpace G]

namespace Literature

/-- Solecki, Polish group topologies, Sets and proofs, CUP1999, Lemma2.3 p351 and
the chosen-basis convergence Claim2 p352. The imported proposition spells out
the literal carrier, compatible Polish topology, Pi03 membership, inclusion/density,
Pi03 absorption and the chosen input-H basis/sequence criterion on that same witness.
It does not assert canonical-topology or neighborhood-basis conclusions. -/
axiom soleckiFirstStage (H : PolishSubgroup G) : Solecki.Solecki1999FirstStageStatement H

end Literature

namespace Solecki

/-- An actual chosen witness for the exact published statement. This is deliberately
separate from the downstream draft's named unconditional constructor/API. -/
noncomputable def publishedFirstStageWitness (H : PolishSubgroup G) : PolishSubgroup G :=
  ofFirstStageStatement H (Literature.soleckiFirstStage H)

/-- The actual carrier is the explicit two-sided ambient-closure formula. -/
-- @node: helper:solecki-published-witness-carrier
theorem publishedFirstStage_carrier (H : PolishSubgroup G) :
    ((publishedFirstStageWitness H).subgroup : Set G) = firstCarrier H :=
  ofFirstStageStatement_carrier H (Literature.soleckiFirstStage H)

/-- The actual witness has the compatible ambient Borel structure. -/
-- @node: helper:solecki-published-witness-borel
theorem publishedFirstStage_borel (H : PolishSubgroup G) :
    let K := publishedFirstStageWitness H
    @borel K.subgroup K.topology =
      MeasurableSpace.comap (fun x : K.subgroup ↦ (x : G)) (borel G) :=
  ofFirstStageStatement_borel H (Literature.soleckiFirstStage H)

/-- Canonical uniqueness is a local consequence of compatible Borel structures
and the registered automatic-continuity theorem, not an extra Solecki source input. -/
-- @node: helper:solecki-published-witness-unique
theorem publishedFirstStage_unique (H K : PolishSubgroup G)
    (hK : (K.subgroup : Set G) = firstCarrier H) : publishedFirstStageWitness H = K :=
  ofFirstStageStatement_unique H K (Literature.soleckiFirstStage H) hK

/-- The manuscript's full right-translated ambient-closure neighborhood basis
is derived locally from the source's explicit sequence criterion. -/
-- @node: helper:solecki-published-witness-basis
theorem publishedFirstStage_hasBasis (H : PolishSubgroup G)
    (x : (publishedFirstStageWitness H).subgroup) :
    let K := publishedFirstStageWitness H
    (@nhds K.subgroup K.topology x).HasBasis
      (fun W : Set H.subgroup ↦ @IsOpen H.subgroup H.topology W ∧ (1 : H.subgroup) ∈ W)
      (fun W ↦ {y : K.subgroup | (y : G) ∈ translatedAmbientClosure H W (x : G)}) :=
  ofFirstStageStatement_hasBasis H (Literature.soleckiFirstStage H) x

end Solecki

set_option pp.explicit true in
#print Literature.soleckiFirstStage
set_option pp.explicit true in
#check Solecki.publishedFirstStage_hasBasis
#print axioms Literature.soleckiFirstStage
#print axioms Solecki.publishedFirstStage_carrier
#print axioms Solecki.publishedFirstStage_borel
#print axioms Solecki.publishedFirstStage_unique
#print axioms Solecki.publishedFirstStage_hasBasis

end Papers.ComplexityPolishSubgroups20261115
