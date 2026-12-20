module
public import Papers.PedersenFellMooreRanks.Helpers.GroupAlgebras
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# The cited inverse-limit description of Moore groups

The inverse limit is the actual subgroup of compatible quotient families, with its subspace
topology from the product of quotient topologies. No symbolic inverse-limit predicate is used.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For [a family N of normal subgroups of G](hyp:N), [indices i and j](hyp:i,j),
and [an inclusion of the subgroup at i into the subgroup at j](hyp:h), the
[quotient bonding homomorphism](goal) sends each coset modulo the subgroup at i
to the coset of the same representative modulo the subgroup at j. -/
def quotientInverseLimitBond {ι : Type u} (N : ι → Subgroup G)
    [∀ i, (N i).Normal] (i j : ι) (h : N i ≤ N j) : G ⧸ N i →* G ⧸ N j :=
  QuotientGroup.map (N i) (N j) (MonoidHom.id G)
    (h.trans (Subgroup.comap_id (N j)).ge)

/-- For [a family N of normal subgroups of G](hyp:N), the [inverse-limit subgroup](goal)
consists of families of cosets whose entries agree under every quotient bonding homomorphism
arising from an inclusion between members of N. -/
def quotientInverseLimitSubgroup {ι : Type u} (N : ι → Subgroup G)
    [∀ i, (N i).Normal] : Subgroup (∀ i, G ⧸ N i) where
  carrier := {x | ∀ i j (h : N i ≤ N j),
    quotientInverseLimitBond N i j h (x i) = x j}
  one_mem' := by intro i j h; exact map_one _
  mul_mem' := by
    intro x y hx hy i j h
    change quotientInverseLimitBond N i j h (x i * y i) = x j * y j
    rw [map_mul, hx i j h, hy i j h]
  inv_mem' := by
    intro x hx i j h
    change quotientInverseLimitBond N i j h ((x i)⁻¹) = (x j)⁻¹
    rw [map_inv, hx i j h]

/-- A concrete topological group presentation by normal quotients that are finite extensions
of groups with cocompact center. The last field says the isomorphism is the canonical quotient map. -/
structure MooreCentralInverseLimitPresentation (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] where
  index : Type u
  nonempty_index : Nonempty index
  kernel : index → Subgroup G
  normal : ∀ i, (kernel i).Normal
  compact : ∀ i, IsCompact (kernel i : Set G)
  directed : ∀ i j, ∃ k, kernel k ≤ kernel i ∧ kernel k ≤ kernel j
  separates : (⨅ i, kernel i) = ⊥
  finite_central_extension : letI : ∀ i, (kernel i).Normal := normal
    ∀ i, ∃ H : Subgroup (G ⧸ kernel i),
      IsOpen (H : Set (G ⧸ kernel i)) ∧ H.FiniteIndex ∧
        CompactSpace (H ⧸ Subgroup.center H)
  equivalence : letI : ∀ i, (kernel i).Normal := normal
    G ≃ₜ* quotientInverseLimitSubgroup kernel
  canonical : letI : ∀ i, (kernel i).Normal := normal
    ∀ g i, (equivalence g).val i = QuotientGroup.mk' (kernel i) g

/-- Moore (1972), Theorems 2 and 3, printed p.402 (PDF p.2), with the projective-limit
convention immediately preceding Theorem 2. All groups are locally compact Hausdorff; no
countability assumption is imposed. The independent source/repository evidence accompanies
this candidate, whose registration and normal source review remain pending. -/
-- @source-axiom: lem:moore-inverse-limit-structure
axiom moore_inverseLimit_finiteCentral_source
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (hG : IsMooreGroup G) :
    Nonempty (MooreCentralInverseLimitPresentation G)

/-- The [inverse-limit structure assertion](goal) says that every locally compact Hausdorff
group whose irreducible unitary representations are all finite-dimensional admits a canonical
topological group presentation as an inverse limit of quotients by compact normal subgroups,
each quotient having an open subgroup of finite index with compact quotient by its center. -/
-- @node: lem:moore-inverse-limit-structure
def mooreInverseLimitStructureStatement : Sort 0 :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G], IsMooreGroup G →
      Nonempty (MooreCentralInverseLimitPresentation G)

-- keep: Preserve mooreInverseLimitStructure_holds as the proved inhabitant of the retained pinned-reading API in MooreInverseLimitStructure; the whole-paper certificate includes these proof endpoints independently of calls from its main numerical theorems.
/-- [Every locally compact Hausdorff group whose irreducible unitary representations are
finite-dimensional admits a canonical inverse-limit presentation by quotients by compact
normal subgroups, each with an open subgroup of finite index whose quotient by its center
is compact](goal). -/
theorem mooreInverseLimitStructure_holds : mooreInverseLimitStructureStatement.{u} := by
  intro G _ _ _ _ _ hG
  exact moore_inverseLimit_finiteCentral_source G hG

end Papers.PedersenFellMooreRanks
