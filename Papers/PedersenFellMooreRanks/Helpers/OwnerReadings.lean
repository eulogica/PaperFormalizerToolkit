module
public import Papers.PedersenFellMooreRanks.Helpers.GroupAlgebras

/-!
# Owner readings of the existing setup predicates

These aliases expose the characteristic-subgroup reading, the standing separable Type I
algebra scope, and membership in a positive local section's domain.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks.Assumptions

-- @env: S3
variable (G : Type u) [Group G] [TopologicalSpace G]
  -- @realizes G(group carrier with its specified topology)

/-- For [a group G equipped with a topology](hyp:G) and [a subgroup H of G](hyp:H),
the [topological characteristic property](goal) means that every homeomorphic group
automorphism of G preserves membership in H. -/
-- @node: ass:pin-owner-1
def owner_topological_characteristic (H : Subgroup G) : Prop :=
  IsTopologicallyCharacteristic G H -- @realizes H(invariant under homeomorphic automorphisms)

-- @env: S2
variable (A : Type u) [NonUnitalCStarAlgebra A]
  -- @realizes A(complex possibly nonunital C-star algebra)

/-- For [a complex C-star algebra A, possibly without a unit](hyp:A), the
[algebra assumption for positive-element weights](goal) requires A to be separable
and of Type I. -/
-- @node: ass:pin-owner-2
def owner_positive_weight_algebra : Prop :=
  pin_26 A -- @realizes A(separable Type I positive-weight scope)

/-- For [a complex C-star algebra A, possibly without a unit](hyp:A), the
[algebra assumption for positive local sections](goal) requires A to be separable
and of Type I. -/
-- @node: ass:bk-owner-1
def owner_positive_section_algebra : Prop :=
  pin_26 A -- @realizes A(separable Type I positive-section scope)

/-- For [a complex C-star algebra A, possibly without a unit](hyp:A), the
[algebra assumption for local-section orders and ranks](goal) requires A to be
separable and of Type I. -/
-- @node: ass:bk-owner-2
def owner_local_section_rank_algebra : Prop :=
  pin_26 A -- @realizes A(separable Type I local-section rank scope)

/-- For [a complex C-star algebra A, possibly without a unit](hyp:A), the
[algebra assumption for pointwise and global Fell ranks](goal) requires A to be
separable and of Type I. -/
-- @node: ass:bk-owner-3
def owner_fell_rank_algebra : Prop :=
  pin_26 A -- @realizes A(separable Type I Fell-rank scope)

/-- For [a complex C-star algebra A, possibly without a unit](hyp:A),
[a positive local section around a point of its unitary dual](hyp:s), and
[an irreducible Hilbert-space representation of A](hyp:π), the
[section-domain condition](goal) means that the representation's unitary equivalence
class belongs to the domain of the section. -/
-- @node: ass:pin-39
def owner_hereditary_representation_domain {t : AlgebraDual.{u, u} A}
    (s : PositiveLocalSection A t) -- @realizes (U,a)(positive local section around t)
    (π : IrreducibleHilbertRepresentation.{u, u} A) : Prop :=
    -- @realizes \pi(irreducible Hilbert representation of A)
  pin_25 A s π -- @realizes [\pi](unitary equivalence class belongs to s.U)

end Papers.PedersenFellMooreRanks.Assumptions
