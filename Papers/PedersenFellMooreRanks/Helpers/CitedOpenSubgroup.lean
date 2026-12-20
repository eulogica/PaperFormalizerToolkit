module
public import Papers.PedersenFellMooreRanks.Helpers.InducedCore
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
Published open-subgroup C*-embedding input. Source correspondence and repository availability
were accepted by the project source review before this declaration was installed.

Tan-Yu Lee, Embedding Theorems in Group C*-Algebras, Canadian Math. Bull. 26(2) (1983),
157–166, DOI 10.4153/CMB-1983-026-9. Definition 2.2 and Proposition 2.1, p.159,
and Theorem 2.9, p.161, give the canonical open-subgroup isometric star embedding.
The proof of Theorem 2.5, p.160, records integrated restriction compatibility.

This is a formal transcription of that canonical identification, not a verbatim displayed
formula. Passing from an open injective homomorphism to its subgroup range and changing from
restricted Haar measure to the independently chosen canonical Haar measures entails the usual
scalar normalization of the dense L1 embedding. The conclusion is expressed after C*-completion,
so no unnormalized zero-extension formula is asserted. No convergence or rank result is assumed.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks

-- @source-axiom: lem:lee-open-subgroup-cstar-embedding
/-- For locally compact Hausdorff groups B and G and a homomorphism ι, if [ι is an open
embedding](hyp:hι), [there is an isometric complex star-algebra embedding from the group
C-star algebra of B into that of G such that every integrated unitary representation
restricts along this embedding exactly as its underlying group representation restricts
along ι](goal). -/
axiom lee_openSubgroupCStarEmbedding_exists
    (B G : Type u) [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [T2Space B]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    (ι : B →* G) (hι : Topology.IsOpenEmbedding ι) :
    ∃ J : GroupAlgebra B →⋆ₙₐ[ℂ] GroupAlgebra G, Isometry J ∧
      ∀ (π : GroupUnitaryRepresentation G) (a : GroupAlgebra B),
        (show π.H →L[ℂ] π.H from (groupIntegratedRepresentation G π).ρ (J a)) =
          (show π.H →L[ℂ] π.H from
            (groupIntegratedRepresentation B (restrictUnitary π ι hι.continuous)).ρ a)

end Papers.PedersenFellMooreRanks
