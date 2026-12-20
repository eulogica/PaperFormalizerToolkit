module
public import Papers.PedersenFellMooreRanks.Helpers.AlgebraWeights
public import Papers.PedersenFellMooreRanks.Helpers.WeightedSpaces
public import Papers.PedersenFellMooreRanks.Helpers.CitedDualTopology
public import Papers.PedersenFellMooreRanks.Helpers.CitedPrimitiveSpectrumSource
public import Papers.PedersenFellMooreRanks.Helpers.PrimitiveKernelTopology

/-!
# Cited primitive-dual topology
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

/-- If [a complex C-star algebra A is separable and Type I](hyp:hA), [its irreducible unitary
dual distinguishes distinct points by open sets, has a countable basis and compact
neighborhoods, and every closed subspace is a Baire space](goal).

Bruce Blackadar, *Operator Algebras* (2006), §§II.6.5.4–II.6.5.7, Theorem II.6.5.14,
II.6.5.13, and Corollary IV.1.3.6, DOI 10.1007/3-540-28517-2. Corollary II.6.5.7 and
Proposition II.6.5.6 give the primitive spectrum's T0, countability, and compact-neighborhood
properties. Closed subsets correspond to quotient primitive spectra by II.6.5.4, each Baire by
Theorem II.6.5.14. In this Lean context the Type I hypothesis gives GCR representations, so
Corollary IV.1.3.6 makes the kernel map from the unitary dual injective; II.6.5.13 gives the
homeomorphism. No corresponding Lean formalization was found in the pinned repository or bounded
public search; see lean-audit-primitive-dual-fell-2026-11-07 in the source-axiom ledger. -/
-- Historical narrow source axiom, exact public type retained as a proved projection.
-- Its original bytes and registration remain archived; the broader published payload is registered.
-- @node: helper:separable-type-i-dual-fell-proved
theorem separableTypeIDual_is_fellSpace
    (A : Type u) [NonUnitalCStarAlgebra A]
    (hA : IsSeparableTypeIAlgebra A) : FellSpace (AlgebraDual.{u, u} A) :=
  (separableCStarDualTopology_source A hA.1).2 hA.2

/-- [The primitive spectrum of every separable complex C-star algebra distinguishes points
by open sets, has a countable basis and compact neighborhoods, and has the Baire property
on every closed subspace; if the algebra is Type I, its primitive-kernel map identifies the
irreducible unitary dual homeomorphically with that spectrum, so the dual has those same
properties](goal).

Full canonical cited claim, assembled from the published source payload and the
locally proved homeomorphism of the actual primitive-kernel map.
The published source payload and its exact supporting passages are recorded in the registry. -/
-- @node: helper:primitive-dual-fell-space-full-proof
-- @quoted-node: lem:primitive-dual-fell-space
theorem primitiveDualFellSpace_holds : primitiveDualFellSpaceStatement.{u} := by
  intro A _ hA
  obtain ⟨hPrim, hTypeI⟩ := separableCStarDualTopology_source A hA
  refine ⟨hPrim, fun hI => ?_⟩
  have hF := hTypeI hI
  let : T0Space (AlgebraDual.{u, u} A) := hF.t0
  exact ⟨⟨PrimitiveSpectrumBridge.kernelHomeomorph_of_t0 A, fun _ => rfl⟩, hF⟩

variable (A : Type u) [NonUnitalCStarAlgebra A]

/-- If [A is separable and all its irreducible representations are finite-dimensional](hyp:hA),
[its irreducible unitary dual is a Fell space with a strictly positive integer dimension
weight, and for every sequence the sum of the weights at all its limits is at most the
lower limit of the sequence's weights](goal). -/
lemma algebraDual_preliminary (hA : Assumptions.f_le_p_algebra A) :
    PreliminarySpace (AlgebraDual.{u, u} A) (pedersenWeight A hA) := by
  rcases hA with ⟨hsep, hpre⟩
  have hTypeI : IsTypeIAlgebra A := blackadar_finiteIrreducibles_are_liminal hpre
  have hFell : FellSpace (AlgebraDual A) :=
    separableTypeIDual_is_fellSpace A ⟨hsep, hTypeI⟩
  refine ⟨⟨hFell, ?_⟩⟩
  constructor
  · constructor
    exact naturalAlgebraDimension_weight_inequality A hpre
  · intro t
    let π : IrreducibleHilbertRepresentation A := Quotient.out t
    have hnontriv : Nontrivial π.1.H := π.2.1
    have hfinite : FiniteDimensional ℂ π.1.H := hpre π
    have hdim : 0 < Module.finrank ℂ π.1.H := Module.finrank_pos
    simpa [pedersenWeight, naturalAlgebraDimension, algebraDimension, π,
      HilbertRepresentation.hilbertDimension, hfinite] using hdim

end Papers.PedersenFellMooreRanks
