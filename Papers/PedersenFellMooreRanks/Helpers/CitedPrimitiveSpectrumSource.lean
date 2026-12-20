module
public import Papers.PedersenFellMooreRanks.Helpers.AlgebraWeights
public import Papers.PedersenFellMooreRanks.Helpers.WeightedSpaces

/-!
# Published primitive-dual topology source payload

This published input is recorded in the source-axiom registry after independent source review.
This source payload refines the historical narrow topology registration; it is not a
paper-owned theorem or a library promotion.
The historical axiom bytes, type, module hash, and complete ledger are archived in this packet.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

/-- Published source consequence, not a verbatim single displayed theorem:
Blackadar, *Operator Algebras* (Springer, 2006), DOI 10.1007/3-540-28517-2,
II.6.5.4 (printed p.112), II.6.5.6–II.6.5.7 (p.113), II.6.5.13–II.6.5.14
(p.115), and IV.1.3.6 (p.328). The primitive-space clause applies to arbitrary
separable, possibly nonunital C*-algebras. Closed primitive subspaces are quotient
primitive spectra and hence Baire. The Type I dual clause retains the old source input.
Lupini arXiv:2509.20980v1 §3.4 and Proposition 2.5(3)–(4) independently support the
primitive LC/SC/T0 and Type I homeomorphism clauses, but its Fell-space definition omits
hereditary Baire; Blackadar supplies the additional clause required here.
No matching full primitive-topology result was found in the documented pinned/local,
LeanExplore, openai/math@4eaee875, and TauCeti@43bfc873 searches. Actual partial
GNS/primitive ring sources were inspected and retained, rather than treated as absent.
See the parent packet source-amendment-proposal.md and repository evidence.
The historical narrow source input is retained as an exact proved projection. -/
-- @source-axiom: helper:separable-type-i-dual-fell-source
axiom separableCStarDualTopology_source
    (A : Type u) [NonUnitalCStarAlgebra A]
    (hA : TopologicalSpace.SeparableSpace A) :
    FellSpace (PrimitiveSpectrum A) ∧
      (IsTypeIAlgebra A → FellSpace (AlgebraDual.{u, u} A))

end Papers.PedersenFellMooreRanks
