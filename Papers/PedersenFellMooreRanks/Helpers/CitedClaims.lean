module
public import Papers.PedersenFellMooreRanks.Helpers.CitedHomogeneous
public import Papers.PedersenFellMooreRanks.Helpers.CitedMultiplicity
public import Papers.PedersenFellMooreRanks.Helpers.CitedMoore
public import Papers.PedersenFellMooreRanks.Helpers.CitedOpenSubgroup
public import Papers.PedersenFellMooreRanks.Helpers.OpenFiniteIndexHilbertInduction
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Canonical cited propositions

These definitions state the cited inputs; they do not assert them. The separately registered
source axioms retain their original names, types and callers. In particular the multiplicity
proposition below uses actual unitary Hilbert induction, rather than the legacy composite
coinduction interface. No source-facing analytic bridge is discharged by these definitions.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks.CitedClaims

open Set
open scoped ZeroAtInfty ComplexOrder

/-- The [Robertson structural criterion](goal) says that a locally compact Hausdorff group is
a Moore group exactly when it has a characteristic finite-index subgroup that admits a continuous
injection into a compact Hausdorff group and has compact commutator closure.

L. C. Robertson (1969), *A note on the structure of Moore groups*, Theorem 1,
DOI 10.1090/S0002-9904-1969-12252-4; handle `cite:robertson-1969-theorem-1`.
The compact-target map is injective and continuous; no embedding or closedness is required. -/
-- @node: thm:robertson
def robertsonStatement : Sort 0 :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G], -- @realizes G(locally compact Hausdorff group)
  IsMooreGroup G ↔
    ∃ H : Subgroup G, -- @realizes H(subgroup carrier)
      IsTopologicallyCharacteristic G H ∧ -- @realizes H(characteristic subgroup)
      H.FiniteIndex ∧ -- @realizes H(finite index)
      (∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
        (_ : CompactSpace K) (_ : T2Space K) (f : H →ₜ* K),
        Assumptions.pin_29 G H K f) ∧
      IsCompact (closure (commutator H : Set H))

/-- The [Pahor decomposition assertion](goal) says that a second-countable Type I group with
a chosen compact normal subgroup and abelian quotient has a unitary dual partitioned into
[open sets](step:1) that are [pairwise disjoint](step:2), [cover the dual](step:3), and
[each have constant representation dimension, allowing infinity](step:4).

M. Pahor (1993), *The structure of certain group C*-algebras*, Corollary 4, p. 173,
DOI 10.1017/S0004972700012375; handle `cite:pahor-1993-corollary-4`.
This is the dual open-decomposition formulation; the common dimension may be infinite. -/
-- @quoted-node: thm:pahor
def pahorStatement : Sort 0 :=
  ∀ (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] (K : Subgroup H) [K.Normal],
    Assumptions.pahor_group H K → -- @realizes H(second countable Type I compact-by-Abelian group)
    -- @realizes K(compact normal subgroup with Abelian quotient)
    ∃ (ι : Type (u + 1)) (U : ι → Set (UnitaryDual H)),
      (∀ i, IsOpen (U i)) ∧ Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
      (⋃ i, U i) = univ ∧ ∀ i, ∃ d : ℕ∞, ∀ t ∈ U i, groupDimension H t = d

/-- The [hereditary restriction assertion](goal) says that, for a positive local section in
a separable Type I C*-algebra, if its associated subalgebra is nonzero and hereditary and generates
the ideal of the section domain, then its dual is homeomorphic to that domain, with each pair of
corresponding representations related by hereditary restriction.

G. J. Murphy (1990), *C*-Algebras and Operator Theory*, Theorem 5.5.5, p. 165,
DOI 10.1016/C2009-0-22289-6; handle `cite:murphy-1990-theorem-5-5-5`.
The host establishes nonzero hereditary support and its generated ideal. The conclusion records
the canonical restriction correspondence, without asserting a weight identity. -/
-- @node: lem:murphy-hereditary-dual
def murphyHereditaryDualStatement : Sort 0 :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A], -- @realizes A(C-star algebra carrier)
    IsSeparableTypeIAlgebra A → -- @realizes A(separable Type I context)
    ∀ (t : AlgebraDual.{u, u} A) -- @realizes t(unitary-dual point)
      (s : PositiveLocalSection A t), -- @realizes (U,a)(positive local section)
    Nontrivial (localSectionSubalgebra A s) →
    IsHereditary A (localSectionSubalgebra A s) →
    (generatedClosedIdeal A (localSectionSubalgebra A s : Set A)).ideal =
      (idealOfDualSet A s.U).ideal →
    ∃ e : AlgebraDual.{u, u} (localSectionSubalgebra A s) ≃ₜ s.U,
      ∀ q, HereditaryRestrictionCorresponds A (localSectionSubalgebra A s)
        (Quotient.out (e q).1).1 (Quotient.out q).1

/-- The [closed-support assertion](goal) says that a positive local section in a separable
Type I C*-algebra, whose associated subalgebra is hereditary, has closed algebraic support in
every irreducible representation whose class lies in the section domain.

G. J. Murphy (1990), *C*-Algebras and Operator Theory*, Theorem 5.5.2, pp. 163–164,
DOI 10.1016/C2009-0-22289-6; handle `cite:murphy-1990-theorem-5-5-2`.
Only closedness of the algebraic support is borrowed. The restriction formula and its
identification with the canonical dual correspondence remain host proofs. -/
-- @node: lem:murphy-hereditary-representation
def murphyHereditaryRepresentationStatement : Sort 0 :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A], -- @realizes A(C-star algebra carrier)
    IsSeparableTypeIAlgebra A → -- @realizes A(separable Type I context)
    ∀ (t : AlgebraDual.{u, u} A) -- @realizes t(unitary-dual point)
      (s : PositiveLocalSection A t), -- @realizes (U,a)(positive local section)
    IsHereditary A (localSectionSubalgebra A s) →
    ∀ π : IrreducibleHilbertRepresentation.{u, u} A, -- @realizes \pi(irreducible representation)
      Quotient.mk _ π ∈ s.U → -- @realizes [\pi](class belongs to the section domain)
      IsClosed (hereditaryAlgebraicSupport A (localSectionSubalgebra A s) π.1 : Set π.1.H)

/-- The [local matrix-algebra assertion](goal) says that, for a positive local section in a
separable Type I C*-algebra and a closed ideal of its associated subalgebra, each point of an open
subset of the quotient dual with constant positive finite dimension has a neighborhood and an
ideal such that [the neighborhood is open](step:1), [contains the point](step:2),
[lies in the original subset](step:3), [is exactly the support of the ideal](step:4), and
[the ideal is isomorphic to the continuous functions vanishing at infinity on that neighborhood
with values in complex square matrices of the common dimension](step:5).

J. M. G. Fell (1961), *The structure of algebras of operator fields*, Theorem 3.2,
p. 249, DOI 10.1007/BF02545788; handle `cite:fell-1961-theorem-3-2`.
This is its local matrix-bundle consequence on a homogeneous open subset of the quotient dual.
The host proves the positive finite dimension and the actual quotient dimension premise. -/
-- @node: helper:legacy-fell-homogeneous-local-form
def fellHomogeneousLocalFormStatement : Sort 0 :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A], -- @realizes A(C-star algebra carrier)
    IsSeparableTypeIAlgebra A → -- @realizes A(separable Type I context)
    ∀ (t : AlgebraDual.{u, u} A) -- @realizes t(unitary-dual point)
      (s : PositiveLocalSection A t) -- @realizes (U,a)(positive local section)
      (J : ClosedStarIdeal (localSectionSubalgebra A s)) -- @realizes J(closed ideal of B)
      (n : ℕ), 0 < n → -- @realizes n(positive finite matrix dimension)
    ∀ (q : AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J))
      (W : Set (AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J))),
    IsOpen W → q ∈ W →
    (∀ r ∈ W, algebraDimension (ClosedStarIdeal.CStarQuotient J) r = (n : ℕ∞)) →
    ∃ (V : Set (AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J)))
      (K : ClosedStarIdeal (ClosedStarIdeal.CStarQuotient J)),
      IsOpen V ∧ q ∈ V ∧ V ⊆ W ∧ -- @realizes V(open neighborhood inside the homogeneous set)
      V = {r | ¬ (K.ideal : Set _) ⊆ algebraKernel r} ∧ -- @realizes K(ideal supported on V)
      Nonempty (idealAsSubalgebra K ≃⋆ₐ[ℂ] C₀(V, CStarMatrix (Fin n) (Fin n) ℂ))

/-- The [selected-subgroup Moore assertion](goal) says that a selected characteristic
finite-index subgroup with compact commutator closure and a continuous injection into a compact
group, inside a second-countable Moore group, is itself a Moore group if it is closed and open.

C. C. Moore (1972), *Groups with finite dimensional irreducible representations*,
Proposition 2.1, pp. 403–404, DOI 10.1090/S0002-9947-1972-0302817-8;
handle `cite:moore-1972-proposition-2-1`. This is finite-index Moore inheritance in the
selected-subgroup context. Openness is the source's applicability condition; the host derives
it for the selected closed subgroup and proves the Type I consequence separately. -/
-- @node: lem:moore-type-i
def mooreFiniteIndexStatement : Sort 0 :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G],
    Assumptions.pedersen_length_bound_group G →
    ∀ H : Subgroup G, -- @realizes H(selected subgroup carrier)
      Assumptions.pedersen_length_bound_subgroup_choice G H →
      Assumptions.pedersen_length_bound_subgroup_closed G H →
      IsOpen (H : Set G) → IsMooreGroup H

/-- The [induced multiplicity assertion](goal) says that, for a second-countable Moore group
whose Fell rank is ω times a nonnegative integer plus one, an irreducible representation at a
chosen dual point and an
irreducible representation of its subgroup of elements with relatively compact conjugacy classes
contained in its restriction have the following property: the upper multiplicity of the former
equals its multiplicity in the unitary Hilbert representation induced from the latter.

R. J. Archbold and E. Kaniuth (1999), *Upper and lower multiplicity for irreducible
representations of SIN-groups*, Theorem 2.1, p. 695, DOI 10.1215/ijm/1256060687;
handle `cite:archbold-kaniuth-1999-theorem-2-1`.
The multiplicity is that of π in the actual unitary Hilbert induction of σ from the FC⁻ subgroup.
Finite dimensionality of σ follows from its isometric inclusion in the Moore irreducible π;
it is not an additional premise. The assertion is proved in
`Helpers/CitedMultiplicityHilbert.lean`. -/
-- @node: lem:archbold-kaniuth-upper-multiplicity
noncomputable def archboldKaniuthMultiplicityStatement : Sort 0 :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (M : ℕ), -- @realizes M(nonnegative Fell-rank parameter)
    ∀ hG : Assumptions.fell_constraint_group G M,
    ∀ (t : UnitaryDual G) -- @realizes t(arbitrary unitary-dual point)
      (π : GroupIrreducibleRepresentation G), -- @realizes \pi(irreducible unitary representation)
      Assumptions.fell_constraint_representation_choice G t π →
    ∀ (σ : GroupIrreducibleRepresentation (fcSubgroup G)) -- @realizes \sigma(FC irreducible)
      (hcontains : ContainsSubrepresentation G π.1 σ.1),
    letI : FiniteDimensional ℂ π.1.H := hG.2.1 π
    letI : FiniteDimensional ℂ σ.1.H :=
      FiniteDimensional.of_injective (Classical.choose hcontains).toLinearMap
        (Classical.choose hcontains).injective
    let hFC := fcSubgroup_open_finiteIndex_of_isMoore G hG.2.1
    letI : (fcSubgroup G).FiniteIndex := hFC.2
    groupUpperMultiplicity G π =
      unitaryMultiplicity π.1 (openFiniteIndexHilbertInduction (fcSubgroup G) hFC.1 σ.1)

/-- The [hereditary generation assertion](goal) says that, for a positive local section in a
separable Type I C*-algebra, the closure of sandwich products with its positive element
[contains that element](step:1), [is hereditary](step:2), and [is contained in every closed
hereditary subalgebra containing that element](step:3).

B. Blackadar (2006), *Operator Algebras*, §II.3.4.2, p. 75,
DOI 10.1007/3-540-28517-2; handle `cite:blackadar-2006-ii-3-4-2`.
The literal sandwich closure contains a and is the least closed hereditary subalgebra containing a.
All section support and weight statements remain host obligations. -/
-- @node: lem:blackadar-hereditary-generated
def blackadarHereditaryGeneratedStatement : Sort 0 :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A], -- @realizes A(C-star algebra carrier)
    Assumptions.equivalent_subalgebra_algebra A → -- @realizes A(separable Type I context)
    ∀ (t : AlgebraDual.{u, u} A) -- @realizes t(unitary-dual point)
      (s : PositiveLocalSection A t), -- @realizes (U,a)(positive local section)
    s.element ∈ hereditarySubalgebra A s.element ∧
      IsHereditary A (hereditarySubalgebra A s.element) ∧
      ∀ S : NonUnitalStarSubalgebra ℂ A, IsClosed (S : Set A) → IsHereditary A S →
        s.element ∈ S → hereditarySubalgebra A s.element ≤ S

/-- The [hereditary ideal correspondence assertion](goal) says that, for a positive local
section in a separable Type I C*-algebra, closed ideals of the hereditary subalgebra generated by
its positive element correspond bijectively to ambient closed ideals contained in the ideal
generated by that element, with [each hereditary ideal obtained by intersection](step:1),
[its ambient partner obtained by closed ideal generation](step:2), and [inclusion preserved
and reflected](step:3).

B. Blackadar (2006), *Operator Algebras*, §II.5.3.5, p. 90,
DOI 10.1007/3-540-28517-2; handle `cite:blackadar-2006-ii-5-3-5`.
Intersection and closed ideal generation are mutually inverse and preserve ideal inclusion. -/
-- @node: lem:blackadar-hereditary-ideal-correspondence
def blackadarHereditaryIdealCorrespondenceStatement : Sort 0 :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A], -- @realizes A(C-star algebra carrier)
    Assumptions.equivalent_subalgebra_algebra A → -- @realizes A(separable Type I context)
    ∀ (t : AlgebraDual.{u, u} A) -- @realizes t(unitary-dual point)
      (s : PositiveLocalSection A t), -- @realizes (U,a)(positive local section)
    ∃ e : ClosedStarIdeal (hereditarySubalgebra A s.element) ≃
      {I : ClosedStarIdeal A // I.ideal ≤ (elementIdeal A s.element).ideal},
      (∀ J, (J.ideal : Set (hereditarySubalgebra A s.element)) =
        {b | b.1 ∈ (e J).1.ideal}) ∧
      (∀ J, (e J).1.ideal =
        (generatedClosedIdeal A (Subtype.val '' (J.ideal :
          Set (hereditarySubalgebra A s.element)))).ideal) ∧
      ∀ J K, J.ideal ≤ K.ideal ↔ (e J).1.ideal ≤ (e K).1.ideal

/-- The [full group C*-algebra representation assertion](goal) says that, for every locally
compact Hausdorff group, [the canonical image of its Haar-integrable functions is dense](step:1),
[the norm of each image equals the supremum of its integrated norms over strongly continuous
unitary representations](step:2), [every bounded star homomorphism from the Haar convolution
algebra to a C*-algebra extends uniquely to the full group C*-algebra](step:3),
[each nondegenerate Hilbert-space representation of the full group C*-algebra integrates a unique
strongly continuous unitary group action on the same space](step:4), and [integration preserves
bicommutants, irreducibility, and the property that every central operator in the bicommutant is
scalar](step:5).

B. Blackadar (2006), *Operator Algebras*, §§II.10.2.2–II.10.2.4, printed p. 198
(published scan p. 213), DOI 10.1007/3-540-28517-2;
handle `cite:blackadar-2006-ii-10-2-3-4`.
The universal envelope has its dense Haar L1 image, universal integrated norm, and unique
extension of each bounded star homomorphism from the actual Haar convolution algebra.
The remaining clauses give the same-Hilbert-space inverse integrated correspondence, equality
of bicommutants, and agreement of irreducibility and factoriality. A factor means that every
central operator in the bicommutant is scalar. No dual-topology or rank conclusion is included. -/
-- @node: lem:blackadar-full-group-cstar-representation
def blackadarFullGroupCStarRepresentationStatement : Sort 0 :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G],
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let j := fun f : HaarL1 G ↦ fullGroupCStarCompletionMap G
    (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)
  Dense (Set.range j) ∧
  (∀ f : HaarL1 G, ‖j f‖₊ =
    sSup (Set.range fun π : StronglyContinuousUnitaryRepresentation.{u, u} G ↦
      ‖integratedL1Form G π f‖₊)) ∧
  (∀ (D : Type v) [NonUnitalCStarAlgebra D]
    (φ : HaarUniversal.Algebra G (haarL1GroupAlgebra G) →⋆ₙₐ[ℂ] D),
    (∃ C : NNReal, ∀ f, ‖φ f‖₊ ≤ C * ‖(show HaarL1 G from f)‖₊) →
    ∃! Φ : FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] D, ∀ f : HaarL1 G, Φ (j f) = φ f) ∧
  (∀ π : HilbertRepresentation.{u, v} (FullGroupCStarAlgebra G),
    ∃! op : G → π.H →L[ℂ] π.H,
      ∃ (mapOne : op 1 = 1) (mapMul : ∀ g h, op (g * h) = op g * op h)
        (unitary : ∀ g, star (op g) * op g = 1 ∧ op g * star (op g) = 1)
        (stronglyContinuous : ∀ ξ : π.H, Continuous (fun g ↦ op g ξ)),
        integratedForm G
          { H := π.H, op := op, map_one := mapOne, map_mul := mapMul,
            isUnitary := unitary, stronglyContinuous := stronglyContinuous } = π.ρ) ∧
  (∀ π : StronglyContinuousUnitaryRepresentation.{u, v} G,
    let groupBicommutant := Set.centralizer (Set.centralizer (Set.range π.op))
    let algebraBicommutant :=
      Set.centralizer (Set.centralizer (Set.range (integratedForm G π)))
    groupBicommutant = algebraBicommutant ∧
    (π.IsIrreducible ↔ (integratedHilbertRepresentation G π).IsIrreducible) ∧
    ((∀ T ∈ groupBicommutant ∩ Set.centralizer groupBicommutant,
        ∃ c : ℂ, T = c • (1 : π.H →L[ℂ] π.H)) ↔
      (∀ T ∈ algebraBicommutant ∩ Set.centralizer algebraBicommutant,
        ∃ c : ℂ, T = c • (1 : π.H →L[ℂ] π.H))))

/-- The [open-subgroup embedding assertion](goal) says that every open embedding between
locally compact Hausdorff groups induces a star homomorphism between their full group C*-algebras
that [is isometric](step:1) and [makes integration of every unitary representation of the larger
group agree with integration of its restriction to the smaller group](step:2).

Tan-Yu Lee (1983), *Embedding Theorems in Group C*-Algebras*, Theorem 2.9, p. 161,
with Definition 2.2 and Proposition 2.1, p. 159, and Theorem 2.5's integrated identity, p. 160;
DOI 10.4153/CMB-1983-026-9; handle `cite:lee-1983-theorem-2-9`.
An open embedding is identified with its subgroup range; the completed map incorporates the
scalar normalization between independent Haar choices. No Moore or countability premise occurs. -/
-- @node: lem:lee-open-subgroup-cstar-embedding
def lee_openSubgroupCStarEmbedding_exists : Sort 0 :=
  ∀ (B G : Type u) [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [T2Space B]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    (ι : B →* G) (_hι : Topology.IsOpenEmbedding ι),
    ∃ J : GroupAlgebra B →⋆ₙₐ[ℂ] GroupAlgebra G, Isometry J ∧
      ∀ (π : GroupUnitaryRepresentation G) (a : GroupAlgebra B),
        (show π.H →L[ℂ] π.H from (groupIntegratedRepresentation G π).ρ (J a)) =
          (show π.H →L[ℂ] π.H from
            (groupIntegratedRepresentation B (restrictUnitary π ι _hι.continuous)).ρ a)

end Papers.PedersenFellMooreRanks.CitedClaims
