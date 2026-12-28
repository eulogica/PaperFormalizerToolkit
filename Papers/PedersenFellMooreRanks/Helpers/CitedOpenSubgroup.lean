module
public import Papers.PedersenFellMooreRanks.Helpers.InducedCore
public import Papers.PedersenFellMooreRanks.Helpers.OpenSubgroupCStarEmbedding
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The full C*-algebra of an open subgroup, in the notation of the paper

Tan-Yu Lee, Embedding Theorems in Group C*-Algebras, Canadian Math. Bull. 26(2) (1983),
157–166, DOI 10.4153/CMB-1983-026-9. Definition 2.2 and Proposition 2.1, p.159,
and Theorem 2.9, p.161, give the canonical open-subgroup isometric star embedding.
The proof of Theorem 2.5, p.160, records integrated restriction compatibility.

The statement is proved here from `OpenSubgroupEmbedding.exists_starHom`, which extends integrable
functions by zero, and `OpenSubgroupEmbedding.isometry_of_forall`, which uses the induced
representations. The two groups carry independently chosen Haar measures, so the extension by zero
is rescaled by the ratio of the Haar measure of B to the restricted Haar measure of G.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks

-- @node: lem:lee-open-subgroup-cstar-embedding
/-- For locally compact Hausdorff groups B and G and a homomorphism ι, if [ι is an open
embedding](hyp:hι), [there is an isometric complex star-algebra embedding from the group
C-star algebra of B into that of G such that every integrated unitary representation
restricts along this embedding exactly as its underlying group representation restricts
along ι](goal). -/
theorem lee_openSubgroupCStarEmbedding_exists
    (B G : Type u) [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [T2Space B]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    (ι : B →* G) (hι : Topology.IsOpenEmbedding ι) :
    ∃ J : GroupAlgebra B →⋆ₙₐ[ℂ] GroupAlgebra G, Isometry J ∧
      ∀ (π : GroupUnitaryRepresentation G) (a : GroupAlgebra B),
        (show π.H →L[ℂ] π.H from (groupIntegratedRepresentation G π).ρ (J a)) =
          (show π.H →L[ℂ] π.H from
            (groupIntegratedRepresentation B (restrictUnitary π ι hι.continuous)).ρ a) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace B := borel B
  have : BorelSpace B := ⟨rfl⟩
  obtain ⟨J, hJ⟩ := OpenSubgroupEmbedding.exists_starHom hι
  exact ⟨J, OpenSubgroupEmbedding.isometry_of_forall hι J hJ, hJ⟩

end Papers.PedersenFellMooreRanks
