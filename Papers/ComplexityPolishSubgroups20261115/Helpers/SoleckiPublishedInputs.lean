module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiFirstStageProof
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiSourceAPI

/-!
# The first stage of Solecki's construction and its consumers

Solecki 1999, Lemma 2.3 and Claim 2 of its proof, printed pp. 351–352, is proved in the module
`SoleckiFirstStageProof`. The uniqueness of the canonical topology and the description of its
neighborhood basis are proved in the other imported modules.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter
open scoped Topology Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [PolishSpace G]

namespace Literature

/-- Solecki, Polish group topologies, Sets and Proofs, CUP 1999, Lemma 2.3, p. 351, and
the chosen-basis convergence of Claim 2, p. 352. For [a Polish subgroup](hyp:H) of a Polish group
[the set of the first stage is a Polish subgroup of the third multiplicative class. It contains the
given subgroup as a dense subgroup, and it is contained, up to a meagre set, in every set of the
third multiplicative class that contains the given subgroup. Its convergent sequences are described
by a basis at the identity of the given subgroup](goal). -/
theorem soleckiFirstStage (H : PolishSubgroup G) : Solecki.Solecki1999FirstStageStatement H :=
  Solecki.solecki1999FirstStage H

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
