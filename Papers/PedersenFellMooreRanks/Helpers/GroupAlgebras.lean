module
public import Papers.PedersenFellMooreRanks.Helpers.FullGroupCStarAlgebra
public import Papers.PedersenFellMooreRanks.Helpers.Sections
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index

/-!
# Full group algebras and the distinct dual bridge
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Set
-- @env: S3
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] -- @realizes G(locally compact Hausdorff topological group)

/-- The [full group C*-algebra](goal) of [the locally compact Hausdorff group G](hyp:G)
is obtained by [choosing its Borel measurable sets](step:1), [recording their compatibility
with the topology](step:2), and [forming the full group C*-algebra](step:3). -/
noncomputable abbrev GroupAlgebra :=
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  FullGroupCStarAlgebra G

/-- The [C*-algebra structure, without requiring a unit](goal), on the full group algebra
of [the locally compact Hausdorff group G](hyp:G) uses [the Borel measurable sets](step:1),
[their compatibility with the topology](step:2), and [the full group algebra's canonical
C*-algebra structure](step:3). -/
noncomputable instance groupAlgebraCStar : NonUnitalCStarAlgebra (GroupAlgebra G) :=
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  fullGroupCStarAlgebra_inst G

/-- The [unitary dual](goal) of [the locally compact Hausdorff group G](hyp:G) is built
using [its Borel measurable sets](step:1) and [their compatibility with the topology](step:2),
as [the unitary-equivalence classes of irreducible unitary representations](step:3). -/
abbrev UnitaryDual :=
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  GroupDual.{u, u} G -- @realizes \widehat{G}(unitary-equivalence quotient)

/-- A [strongly continuous unitary representation](goal) of [the group G](hyp:G) is an
action by unitary operators on a complex Hilbert space in the same universe as the group,
with a continuous orbit for each vector. -/
abbrev GroupUnitaryRepresentation :=
  StronglyContinuousUnitaryRepresentation.{u, u} G

/-- An [irreducible unitary representation](goal) of [the group G](hyp:G) is a strongly
continuous unitary representation, on a Hilbert space in the group's universe, that is
irreducible. -/
abbrev GroupIrreducibleRepresentation :=
  IrreducibleGroupRepresentation.{u, u} G

/-- The [integrated representation of the full group C*-algebra](goal) associated with
[the group G](hyp:G) and [its strongly continuous unitary representation π](hyp:π) uses
[the group's Borel measurable sets](step:1), [their compatibility with its topology](step:2),
and [integration of the unitary representation](step:3). -/
noncomputable def groupIntegratedRepresentation (π : GroupUnitaryRepresentation G) :
    HilbertRepresentation.{u, u} (GroupAlgebra G) :=
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  integratedHilbertRepresentation G π

-- @node: def:group-algebra-identification
/-- The [group-algebra identification map](goal) for [the group G](hyp:G) sends each
strongly continuous unitary representation to its integrated representation of the full
group C*-algebra. -/
noncomputable def groupAlgebraIdentification := groupIntegratedRepresentation G

/-- Full-C*-kernel nonvanishing defines the Fell topology on unitary-equivalence classes.
The group/algebra dual equivalence remains a separate conditional bridge. -/
noncomputable instance groupDualTopology : TopologicalSpace (UnitaryDual G) :=
  TopologicalSpace.generateFrom
    (range (fun a : GroupAlgebra G ↦
      {q | (groupIntegratedRepresentation G (Quotient.out q).1).ρ a ≠ 0}))

/-- A [subgroup H](hyp:H) of [the topological group G](hyp:G) is
[topologically characteristic](goal) when every group automorphism that is also a
homeomorphism preserves membership in H in both directions. -/
def IsTopologicallyCharacteristic (H : Subgroup G) : Prop :=
  ∀ (e : G ≃ₜ* G) (g : G), e g ∈ H ↔ g ∈ H -- @realizes H(topologically characteristic subgroup)

/-- A [topological group H](hyp:H) [has a compact embedding](goal) when there exists a
compact Hausdorff topological group and an injective continuous group homomorphism from
H into it. -/
def HasCompactEmbedding (H : Type u) [Group H] [TopologicalSpace H] : Prop :=
  ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
    (_ : CompactSpace K) (_ : T2Space K) (f : H →ₜ* K), Function.Injective f

/-- The [group G](hyp:G) is a [Moore group](goal) when every irreducible strongly
continuous unitary representation acts on a finite-dimensional complex Hilbert space. -/
def IsMooreGroup : Prop := ∀ π : GroupIrreducibleRepresentation G,
  FiniteDimensional ℂ π.1.H

/-- The [group G](hyp:G) is a [type I group](goal) when its full group C*-algebra is a
type I algebra. -/
def IsTypeIGroup : Prop := IsTypeIAlgebra (GroupAlgebra G)

/-- The [dimension weight](goal) of [a unitary-dual class t](hyp:t) for [the group G](hyp:G)
is the dimension of the Hilbert space of a chosen representative, recorded as a natural
number or infinity. -/
noncomputable def groupDimension (t : UnitaryDual G) : ℕ∞ :=
  HilbertRepresentation.hilbertDimension (Quotient.out t).1.H -- @realizes w_G(scope)


end Papers.PedersenFellMooreRanks
