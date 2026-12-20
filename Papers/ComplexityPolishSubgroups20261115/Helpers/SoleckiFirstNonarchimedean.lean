module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.Solecki

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The open-subgroup neighborhood basis in the canonical first stage. -/
-- @node: lem:lemma-non-archimedean-solecki
lemma non_archimedean_solecki (H : PolishSubgroup G)
    (hH : @NonarchimedeanGroup H.subgroup _ H.topology) :
    let K := soleckiFirstPolishSubgroup H
    (@nhds K.subgroup K.topology (1 : K.subgroup)).HasBasis
        (fun _ : @OpenSubgroup H.subgroup inferInstance H.topology => True)
        (fun W : @OpenSubgroup H.subgroup inferInstance H.topology =>
          {y : K.subgroup | (y : G) ∈
            Solecki.translatedAmbientClosure H (W : Set H.subgroup) 1}) ∧
      @NonarchimedeanGroup K.subgroup _ K.topology :=
  lemma_non_archimedean_solecki H hH

end Papers.ComplexityPolishSubgroups20261115
