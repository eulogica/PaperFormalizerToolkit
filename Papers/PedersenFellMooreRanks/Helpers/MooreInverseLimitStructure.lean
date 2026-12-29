module
public import Papers.PedersenFellMooreRanks.Helpers.GroupAlgebras
public import Papers.PedersenFellMooreRanks.Helpers.FiniteDimensionalKernels
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# The inverse-limit description of Moore groups

The inverse limit is the actual subgroup of compatible quotient families, with its subspace
topology from the product of quotient topologies. No symbolic inverse-limit predicate is used.

A topological group is the inverse limit of its quotients by the members of a downward directed
family of compact normal subgroups with trivial intersection. The cosets that make up a compatible
family are compact and directed, so they have a common point, and every neighbourhood of 1 contains
one of the subgroups. For a Moore group the intersections of a compact normal subgroup with the
kernels of finite-dimensional unitary representations form such a family, and the quotients are
finite extensions of groups with cocompact centre. This is a theorem of Moore, *Groups with finite
dimensional irreducible representations*, Trans. Amer. Math. Soc. 166 (1972), Theorems 2 and 3.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology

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

/-- For [a family N of normal subgroups of G](hyp:N), the [homomorphism from G to the inverse limit
that sends each element to the family of its cosets](goal). -/
def toQuotientInverseLimit {ι : Type u} (N : ι → Subgroup G) [∀ i, (N i).Normal] :
    G →* quotientInverseLimitSubgroup N where
  toFun g := ⟨fun i ↦ QuotientGroup.mk' (N i) g, fun _ _ _ ↦ rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [IsTopologicalGroup G] in
/-- [The homomorphism from G to the inverse limit is continuous](goal). -/
lemma continuous_toQuotientInverseLimit {ι : Type u} (N : ι → Subgroup G) [∀ i, (N i).Normal] :
    Continuous (toQuotientInverseLimit N) :=
  (continuous_pi fun _ ↦ QuotientGroup.continuous_mk).subtype_mk _

section Directed

variable {ι : Type u} [Nonempty ι] (N : ι → Subgroup G) [∀ i, (N i).Normal]

omit [TopologicalSpace G] [IsTopologicalGroup G] [Nonempty ι] in
/-- If [the subgroups N i have trivial intersection](hyp:hsep), then [the homomorphism from G to the
inverse limit of the quotients is injective](goal). -/
lemma toQuotientInverseLimit_injective (hsep : (⨅ i, N i) = ⊥) :
    Function.Injective (toQuotientInverseLimit N) := by
  refine (injective_iff_map_eq_one _).mpr fun g hg ↦ ?_
  rw [← Subgroup.mem_bot, ← hsep, Subgroup.mem_iInf]
  exact fun i ↦ (QuotientGroup.eq_one_iff g).mp (congrFun (congrArg Subtype.val hg) i)

/-- If [the subgroups N i are compact](hyp:hcpt) and [directed downwards](hyp:hdir), then [the
homomorphism from G to the inverse limit of the quotients is surjective](goal). -/
lemma toQuotientInverseLimit_surjective [T2Space G] (hcpt : ∀ i, IsCompact (N i : Set G))
    (hdir : ∀ i j, ∃ k, N k ≤ N i ∧ N k ≤ N j) :
    Function.Surjective (toQuotientInverseLimit N) := by
  intro x
  let C (i : ι) : Set G := {g | QuotientGroup.mk' (N i) g = x.val i}
  have hC (i : ι) : ∃ g : G, g ∈ C i ∧ C i = (fun n ↦ g * n) '' (N i : Set G) := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (N i) (x.val i)
    refine ⟨g, hg, ?_⟩
    ext h
    constructor
    · intro hh
      have h1 : (g : G ⧸ N i) = h := hg.trans (Eq.symm hh)
      exact ⟨g⁻¹ * h, QuotientGroup.eq.mp h1, mul_inv_cancel_left g h⟩
    · rintro ⟨n, hn, rfl⟩
      have h1 : (g : G ⧸ N i) = ((g * n : G) : G ⧸ N i) :=
        QuotientGroup.eq.mpr (by rwa [inv_mul_cancel_left])
      exact h1.symm.trans hg
  have hCc (i : ι) : IsCompact (C i) := by
    obtain ⟨g, -, hg⟩ := hC i
    rw [hg]
    exact (hcpt i).image (continuous_const_mul g)
  have hmono {i j : ι} (h : N i ≤ N j) : C i ⊆ C j := by
    intro g hg
    change QuotientGroup.mk' (N j) g = x.val j
    rw [← x.property i j h, ← show QuotientGroup.mk' (N i) g = x.val i from hg]
    rfl
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun i j ↦ by
      obtain ⟨k, h1, h2⟩ := hdir i j
      exact ⟨k, hmono h1, hmono h2⟩)
    (fun i ↦ (hC i).imp fun _ h ↦ h.1) hCc fun i ↦ (hCc i).isClosed
  exact ⟨g, Subtype.ext (funext fun i ↦ mem_iInter.mp hg i)⟩

/-- If [the subgroups N i are compact](hyp:hcpt), [directed downwards](hyp:hdir) and [have trivial
intersection](hyp:hsep), then [the homomorphism from G to the inverse limit of the quotients is
open](goal). -/
lemma isOpenMap_toQuotientInverseLimit [T2Space G] (hcpt : ∀ i, IsCompact (N i : Set G))
    (hdir : ∀ i j, ∃ k, N k ≤ N i ∧ N k ≤ N j) (hsep : (⨅ i, N i) = ⊥) :
    IsOpenMap (toQuotientInverseLimit N) := by
  refine IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr fun W hW ↦ ?_
  -- A neighbourhood U of 1 contains some N i, and then the product of N i and a neighbourhood V.
  obtain ⟨U, hUW, hUo, hU1⟩ := mem_nhds_iff.mp (mem_map.mp hW)
  obtain ⟨i, hi⟩ : ∃ i, (N i : Set G) ⊆ U := by
    refine exists_subset_nhds_of_isCompact (fun i j ↦ ?_) hcpt fun g hg ↦ ?_
    · obtain ⟨k, h1, h2⟩ := hdir i j
      exact ⟨k, h1, h2⟩
    · have h1 : g ∈ ⨅ i, N i := Subgroup.mem_iInf.mpr fun i ↦ mem_iInter.mp hg i
      rw [hsep, Subgroup.mem_bot] at h1
      exact h1 ▸ hUo.mem_nhds hU1
  obtain ⟨V, hV, hVU⟩ := compact_open_separated_mul_left (hcpt i) hUo hi
  have h1 : QuotientGroup.mk' (N i) '' V ∈ 𝓝 (1 : G ⧸ N i) :=
    QuotientGroup.isOpenMap_coe.image_mem_nhds hV
  have h2 : Continuous fun x : quotientInverseLimitSubgroup N ↦ x.val i :=
    (continuous_apply i).comp continuous_subtype_val
  filter_upwards [h2.continuousAt.preimage_mem_nhds h1] with x hx
  obtain ⟨g, rfl⟩ := toQuotientInverseLimit_surjective N hcpt hdir x
  obtain ⟨v, hv, hvg⟩ := hx
  have h3 : v⁻¹ * g ∈ N i := QuotientGroup.eq.mp hvg
  have h4 : g ∈ U := hVU ⟨v, hv, v⁻¹ * g, h3, mul_inv_cancel_left v g⟩
  exact hUW h4

/-- If [the subgroups N i are compact](hyp:hcpt), [directed downwards](hyp:hdir) and [have trivial
intersection](hyp:hsep), then [G is isomorphic, as a topological group, to the inverse limit of its
quotients by them](goal). -/
noncomputable def quotientInverseLimitEquiv [T2Space G] (hcpt : ∀ i, IsCompact (N i : Set G))
    (hdir : ∀ i j, ∃ k, N k ≤ N i ∧ N k ≤ N j) (hsep : (⨅ i, N i) = ⊥) :
    G ≃ₜ* quotientInverseLimitSubgroup N :=
  let e := MulEquiv.ofBijective (toQuotientInverseLimit N)
    ⟨toQuotientInverseLimit_injective N hsep, toQuotientInverseLimit_surjective N hcpt hdir⟩
  { e with
    continuous_toFun := continuous_toQuotientInverseLimit N
    continuous_invFun := by
      refine continuous_def.mpr fun U hU ↦ ?_
      have h1 : e.symm ⁻¹' U = toQuotientInverseLimit N '' U := by
        exact (e.toEquiv.image_eq_preimage_symm U).symm
      change IsOpen (e.symm ⁻¹' U)
      rw [h1]
      exact isOpenMap_toQuotientInverseLimit N hcpt hdir hsep U hU }

end Directed

/-- A concrete topological group presentation by normal quotients that are finite extensions
of groups with cocompact center. The last field says the isomorphism is the canonical quotient
map. -/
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
  obtain ⟨K, hKn, hKc, hKd, hKs, hKq⟩ := exists_compact_kernels hG
  exact ⟨{  index := Finset {g : G // g ≠ 1}
            nonempty_index := inferInstance
            kernel := K
            normal := hKn
            compact := hKc
            directed := hKd
            separates := hKs
            finite_central_extension := hKq
            equivalence := quotientInverseLimitEquiv K hKc hKd hKs
            canonical := fun _ _ ↦ rfl }⟩

end Papers.PedersenFellMooreRanks
