module
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.DenseCompactEmbedding
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.CompactDerivedFiniteExtension
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.MooreFCWitness
public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Papers.PedersenFellMooreRanks.Helpers.AbelianMooreBackground
public import Papers.PedersenFellMooreRanks.Helpers.MooreFiniteIndexCharacterization

public import Papers.PedersenFellMooreRanks.T4
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.CompactCommutatorClosure
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.FiniteDimensionalUnitary
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.FiniteIndexInvariantSpan
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.HaarUnitarySeparation
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.RelativelyCompactConjugacy

/-!
# Structure of locally compact Moore groups

This module states Robertson's structure theorem using strongly continuous unitary
representations on complex Hilbert spaces. Irreducibility refers to closed invariant subspaces,
not algebraic simplicity. Compact embeddability means a continuous injective homomorphism;
it does not require the original topology to be induced by that homomorphism.

Reference: L. C. Robertson, *A note on the structure of Moore groups*, Bull. Amer. Math.
Soc. 75 (1969), 594–599, Theorem 1 and the definition of [Tak], pp. 594–595,
https://doi.org/10.1090/S0002-9904-1969-12252-4.
The proof outline is on p. 596. Characteristic means invariant under homeomorphic group
automorphisms, consistently with the automorphism convention in section 5.3 on p. 597.

All Hilbert spaces and compact targets are allowed in the universe of the group; no
separability, countability, or uniform bound on representation dimensions is imposed.
The main theorem deliberately imposes no closedness assumption on the finite-index subgroup.
The analytic and structural obligations below are separate from the final logical assembly.
-/

@[expose] public section

universe u

namespace Toolkit.Tricks.Topology

open scoped Pointwise commutatorElement

variable {G : Type u} [hGroup : Group G] [hTop : TopologicalSpace G]
/-- For [a group equipped with a topology](hyp:G,hGroup,hTop) acting on
[a complex inner product space](hyp:E,hNorm,hInner), [a representation by continuous linear
operators](hyp:ρ) is [strongly continuous and unitary](goal) when [each operator preserves
norms](step:1) and [each vector has a continuous orbit map](step:2). -/
def IsStronglyContinuousUnitary {E : Type u} [hNorm : NormedAddCommGroup E]
    [hInner : InnerProductSpace ℂ E] (ρ : ContRepresentation ℂ G E) : Prop :=
  (∀ (g : G) (v : E), ‖ρ g v‖ = ‖v‖) ∧ ∀ v : E, Continuous (fun g : G ↦ ρ g v)
/-- On [a complex inner product space](hyp:E,hNorm,hInner), [a representation](hyp:ρ) of
[a group](hyp:G,hGroup) is [topologically irreducible](goal)
when [the space is nonzero](step:1) and [every closed invariant complex linear subspace is
either zero or the whole space](step:2). -/
def IsTopologicallyIrreducible {E : Type u} [hNorm : NormedAddCommGroup E]
    [hInner : InnerProductSpace ℂ E] (ρ : ContRepresentation ℂ G E) : Prop :=
  Nontrivial E ∧ ∀ W : Submodule ℂ E, IsClosed (W : Set E) →
    (∀ (g : G) (v : E), v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤
/-- [A group equipped with a topology](hyp:G,hGroup,hTop) has [the Moore property](goal)
if every strongly continuous irreducible unitary representation on a complex Hilbert space
is finite dimensional. -/
def IsMoore (G : Type u) [hGroup : Group G] [hTop : TopologicalSpace G] : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : ContRepresentation ℂ G E),
    IsStronglyContinuousUnitary ρ → IsTopologicallyIrreducible ρ → FiniteDimensional ℂ E
/-- [A group equipped with a topology](hyp:G,hGroup,hTop) is
[maximally almost periodic](goal) if it admits a continuous injective homomorphism into
a compact Hausdorff topological group. -/
def IsMaximallyAlmostPeriodic (G : Type u) [hGroup : Group G]
    [hTop : TopologicalSpace G] : Prop :=
  ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
    (_ : CompactSpace K) (_ : T2Space K) (f : G →ₜ* K), Function.Injective f
/-- [A group equipped with a topology](hyp:G,hGroup,hTop) has
[compact commutator closure](goal) if the closure of its commutator subgroup is compact
in that group's own topology. -/
def HasCompactCommutator (G : Type u) [hGroup : Group G]
    [hTop : TopologicalSpace G] : Prop :=
  IsCompact (closure (commutator G : Set G))
/-- [A group equipped with a topology](hyp:G,hGroup,hTop) has
[the Takahashi property](goal) when [it is maximally almost periodic](step:1) and
[its commutator subgroup has compact closure](step:2).

Local compactness is supplied by the theorems that need it, rather than folded into this
predicate. In particular, the subgroup on the right side of the main theorem carries its
subspace topology without an extra hypothesis. -/
def IsTakahashi (G : Type u) [hGroup : Group G] [hTop : TopologicalSpace G] : Prop :=
  IsMaximallyAlmostPeriodic G ∧ HasCompactCommutator G
/-- For [a subgroup](hyp:H) of [a group equipped with a topology](hyp:G,hGroup,hTop),
[topological characteristicity](goal) means that every homeomorphic group automorphism
preserves membership in the subgroup.

This quantifies over homeomorphic automorphisms, rather than all abstract automorphisms.
It imposes neither closedness nor openness on the subgroup. -/
def IsTopologicallyCharacteristic (H : Subgroup G) : Prop :=
  ∀ (e : G ≃ₜ* G) (g : G), e g ∈ H ↔ g ∈ H
/-- In [a topological group](hyp:G,hGroup,hTop,hG),
[a subgroup preserved by every homeomorphic group automorphism](hyp:H,hChar)
[is normal](goal). -/
theorem IsTopologicallyCharacteristic.normal [hG : IsTopologicalGroup G]
    {H : Subgroup G} (hChar : IsTopologicallyCharacteristic H) : H.Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  let e : G ≃ₜ* G :=
    { MulAut.conj g with
      continuous_toFun := IsTopologicalGroup.continuous_conj g
      continuous_invFun := by
        change Continuous (fun h : G ↦ g⁻¹ * h * g)
        exact (continuous_const.mul continuous_id).mul continuous_const }
  exact (hChar e n).mpr hn
/-- In [a Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus),
[the subgroup of elements whose conjugacy classes have compact closure is topologically
characteristic](goal). -/
theorem isTopologicallyCharacteristic_relativelyCompactConjugacySubgroup
    [hG : IsTopologicalGroup G] [hHaus : T2Space G] :
    IsTopologicallyCharacteristic (relativelyCompactConjugacySubgroup G) :=
  mem_relativelyCompactConjugacySubgroup_map_iff

omit hTop in
/-- For [a representation](hyp:ρ) of [a group](hyp:G,hGroup)
on [a complex inner product space](hyp:E,hNorm,hInner),
[topological irreducibility](hyp:hρ) and [a nonzero](hyp:hWne),
[closed](hyp:hWclosed), [invariant](hyp:hWinv), [finite dimensional](hyp:hWfinite)
[complex linear subspace](hyp:W) imply [that the whole space is finite dimensional](goal).

Apply irreducibility to W, discard the zero alternative, and transport finite dimensionality
across W = top. This is the elementary end of the compact-group argument. -/
theorem finiteDimensional_of_invariant_subspace {E : Type u} [hNorm : NormedAddCommGroup E]
    [hInner : InnerProductSpace ℂ E]
    (ρ : ContRepresentation ℂ G E) (hρ : IsTopologicallyIrreducible ρ)
    (W : Submodule ℂ E) (hWne : W ≠ ⊥) (hWclosed : IsClosed (W : Set E))
    (hWinv : ∀ (g : G) (v : E), v ∈ W → ρ g v ∈ W)
    (hWfinite : FiniteDimensional ℂ W) : FiniteDimensional ℂ E := by
  have hWtop : W = ⊤ := (hρ.2 W hWclosed hWinv).resolve_left hWne
  have : FiniteDimensional ℂ W := hWfinite
  apply FiniteDimensional.of_surjective W.subtype
  intro v
  exact ⟨⟨v, hWtop.symm ▸ Submodule.mem_top⟩, rfl⟩
/-- [Every subgroup](hyp:H) of [a maximally almost periodic group](hyp:hMAP)
[equipped with a topology](hyp:G,hGroup,hTop) is
[maximally almost periodic in its subspace topology](goal).

Compose the witnessing continuous injection with the subgroup inclusion; the same compact
target works. This does not require the subgroup to be closed or of finite index. -/
theorem isMaximallyAlmostPeriodic_subgroup (H : Subgroup G)
    (hMAP : IsMaximallyAlmostPeriodic G) : IsMaximallyAlmostPeriodic H := by
  obtain ⟨K, hKgroup, hKtop, hKcont, hKcompact, hKhaus, f, hf⟩ := hMAP
  let inclusion : H →ₜ* G :=
    { H.subtype with continuous_toFun := continuous_subtype_val }
  exact ⟨K, hKgroup, hKtop, hKcont, hKcompact, hKhaus, f.comp inclusion,
    hf.comp Subtype.val_injective⟩

omit hTop in
/-- For [a group](hyp:G,hGroup) acting on
[a complex inner product space](hyp:E,hNorm,hInner) through
[a topologically irreducible representation](hyp:ρ,hIrred), if
[a finite index subgroup](hyp:H,hIndex) preserves
[a nonzero finite dimensional complex subspace](hyp:W,hNonzero,hInvariant,hFinite),
then [the whole space is finite dimensional](goal).

The algebraic finite-index spanning lemma supplies a finite dimensional invariant extension.
That extension is closed, so topological irreducibility makes it the whole space. The analytic
task of producing the original subgroup-invariant subspace remains separate; this argument
does not assume that arbitrary unitary representations contain irreducible summands.
-/
theorem finiteDimensional_of_finiteIndex_invariant_subspace
    {E : Type u} [hNorm : NormedAddCommGroup E] [hInner : InnerProductSpace ℂ E]
    (ρ : ContRepresentation ℂ G E) (hIrred : IsTopologicallyIrreducible ρ)
    (H : Subgroup G) (hIndex : H.FiniteIndex) (W : Submodule ℂ E) (hNonzero : W ≠ ⊥)
    (hInvariant : ∀ (h : H) (v : E), v ∈ W → ρ h v ∈ W)
    (hFinite : FiniteDimensional ℂ W) : FiniteDimensional ℂ E := by
  obtain ⟨V, hWV, hVfinite, hVinv⟩ :=
    exists_finiteDimensional_invariant_extension_of_finiteIndex
      ρ.toRepresentation H hIndex W hInvariant hFinite
  have : FiniteDimensional ℂ V := hVfinite
  have hVne : V ≠ ⊥ := by
    intro hVzero
    exact hNonzero (le_bot_iff.mp (hVzero ▸ hWV))
  exact finiteDimensional_of_invariant_subspace ρ hIrred V hVne V.closed_of_finiteDimensional
    hVinv hVfinite
/-- In [a locally compact Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus,hLC),
[an element](hyp:g) [different from the identity](hyp:hg) is
[detected by an irreducible strongly continuous unitary representation on a complex
Hilbert space](goal).

This is the Gelfand–Raikov separation theorem without a separability assumption. It is
the first analytic dependency for the forward implication. A possible proof constructs
a continuous positive definite function detecting g, passes to a suitable pure positive
functional, and uses its Hilbert-space representation. Every such construction must be
proved, not added as an axiom. The Hilbert space must fit in the universe of G.
-/
theorem exists_irreducible_unitary_separating [hG : IsTopologicalGroup G]
    [hHaus : T2Space G] [hLC : LocallyCompactSpace G] (g : G) (hg : g ≠ 1) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (ρ : ContRepresentation ℂ G E),
      IsStronglyContinuousUnitary ρ ∧ IsTopologicallyIrreducible ρ ∧ ρ g ≠ 1 := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : MeasureTheory.Measure G := MeasureTheory.Measure.haar
  obtain ⟨v, hv⟩ := exists_haarLeftRegular_moved μ g hg
  exact exists_irreducible_detecting_of_unitary_moved (haarLeftRegular μ)
    (haarLeftRegular_norm μ) (continuous_haarLeftRegular μ) g v hv
/-- If [a group equipped with a topology](hyp:G,hGroup,hTop) has
[a continuous homomorphism into a compact Hausdorff group detecting each nonidentity
element](hyp:hSeparate), then [it is maximally almost periodic](goal).

Choose one compact target for each nonidentity element and take their product. The index
set and each target lie in the group's universe, so the product does too. This elementary
product construction is independent of representation theory. -/
theorem isMaximallyAlmostPeriodic_of_compact_separation
    (hSeparate : ∀ g : G, g ≠ 1 →
      ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
        (_ : CompactSpace K) (_ : T2Space K) (f : G →ₜ* K), f g ≠ 1) :
    IsMaximallyAlmostPeriodic G := by
  classical
  let I := {g : G // g ≠ 1}
  have h (i : I) := hSeparate i.1 i.2
  choose K hKgroup hKtop hKcont hKcompact hKhaus f hf using h
  let _ : ∀ i, Group (K i) := hKgroup
  let _ : ∀ i, TopologicalSpace (K i) := hKtop
  let _ : ∀ i, IsTopologicalGroup (K i) := hKcont
  let _ : ∀ i, CompactSpace (K i) := hKcompact
  let _ : ∀ i, T2Space (K i) := hKhaus
  let F : G →ₜ* ((i : I) → K i) :=
    { toFun := fun g i ↦ f i g
      map_one' := by ext i; exact map_one (f i)
      map_mul' := by intro g h; ext i; exact map_mul (f i) g h
      continuous_toFun := continuous_pi (fun i ↦ (f i).continuous_toFun) }
  refine ⟨((i : I) → K i), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, F, ?_⟩
  apply (injective_iff_map_eq_one F).mpr
  intro g hg
  by_contra hne
  exact hf ⟨g, hne⟩ (congrFun hg ⟨g, hne⟩)
/-- For [a locally compact Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus,hLC),
[the Moore property](hyp:hMoore) implies
[maximal almost periodicity](goal).

The analytic prerequisite is separation of points by irreducible strongly continuous unitary
representations (Gelfand–Raikov), followed by the Moore hypothesis and a product of compact
finite-dimensional unitary groups. Neither algebraic induction nor finite rank of an
individual operator supplies this prerequisite. -/
theorem isMaximallyAlmostPeriodic_of_isMoore [hG : IsTopologicalGroup G]
    [hHaus : T2Space G] [hLC : LocallyCompactSpace G]
    (hMoore : IsMoore G) : IsMaximallyAlmostPeriodic G := by
  apply isMaximallyAlmostPeriodic_of_compact_separation
  intro g hg
  obtain ⟨E, hNorm, hInner, hComplete, ρ, hρ, hIrred, hDetect⟩ :=
    exists_irreducible_unitary_separating g hg
  have : FiniteDimensional ℂ E := hMoore E ρ hρ hIrred
  exact exists_compact_hom_separating_of_finiteDimensional_unitary ρ hρ.1 hρ.2 g hDetect

private def legacyToPaperUnitary {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (ρ : ContRepresentation ℂ G E)
    (hU : IsStronglyContinuousUnitary ρ) :
    Papers.PedersenFellMooreRanks.StronglyContinuousUnitaryRepresentation.{u, u} G where
  H := E
  op := ρ
  map_one := map_one ρ
  map_mul := map_mul ρ
  isUnitary := fun g ↦ Unitary.mem_iff.mp
    ((ContRepresentation.isUnitary_iff_mem_unitary ρ).mp
      ((ContRepresentation.isUnitary_iff_norm_map ρ).mpr hU.1) g)
  stronglyContinuous := hU.2

private def paperToLegacyUnitary
    (π : Papers.PedersenFellMooreRanks.StronglyContinuousUnitaryRepresentation.{u, u} G) :
    ContRepresentation ℂ G π.H :=
  ⟨{ toFun := π.op, map_one' := π.map_one, map_mul' := π.map_mul }⟩

/-- [The Moore property stated for continuous representations on Hilbert spaces is equivalent to its
statement for bundled irreducible unitary representations](goal). -/
theorem legacy_isMoore_iff_paper_isMoore :
    IsMoore G ↔ Papers.PedersenFellMooreRanks.IsMooreGroup G := by
  constructor
  · intro h π
    let ρ := paperToLegacyUnitary π.1
    apply h π.1.H ρ
    · refine ⟨?_, π.1.stronglyContinuous⟩
      exact (ContRepresentation.isUnitary_iff_norm_map ρ).mp
        ((ContRepresentation.isUnitary_iff_mem_unitary ρ).mpr
          (fun g ↦ Unitary.mem_iff.mpr (π.1.isUnitary g)))
    · exact π.2
  · intro h E _ _ _ ρ hU hI
    let π := legacyToPaperUnitary ρ hU
    exact h ⟨π, hI⟩

private theorem compactCommutator_top_of_compactCommutator
    [IsTopologicalGroup G] [T2Space G] (h : HasCompactCommutator G) :
    HasCompactCommutator (⊤ : Subgroup G) := by
  have hderived : commutator (⊤ : Subgroup G) ≤
      (commutator G).comap (⊤ : Subgroup G).subtype := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change ⁅(x : G), (y : G)⁆ ∈ commutator G
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hpre : IsCompact
      ((Subtype.val : (⊤ : Subgroup G) → G) ⁻¹' closure (commutator G : Set G)) := by
    apply (Topology.IsEmbedding.subtypeVal
      (p := fun x : G ↦ x ∈ (⊤ : Subgroup G))).isInducing.isCompact_preimage _ h
    rw [Subtype.range_val_subtype]
    exact isClosed_univ
  apply hpre.of_isClosed_subset isClosed_closure
  exact closure_minimal (fun x hx ↦ subset_closure (hderived hx))
    (isClosed_closure.preimage continuous_subtype_val)

/-- In [a locally compact Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus,hLC)
with [the Moore property](hyp:hMoore), [the subgroup of relatively compact conjugacy
classes has finite index](goal).

This is one structural obligation from Robertson's necessity argument on p. 596. It uses
the inverse-limit characterization in Theorem 3A, not merely compactness of each conjugacy
class. Do not identify algebraic characteristicity with topological characteristicity.

The proof below does not carry out that argument: it takes the subgroup from the axiom
`Papers.PedersenFellMooreRanks.robertsonStatement`, which is Robertson's Theorem 1 itself. -/
theorem finiteIndex_relativelyCompactConjugacySubgroup_of_isMoore
    [hG : IsTopologicalGroup G] [hHaus : T2Space G] [hLC : LocallyCompactSpace G]
    (hMoore : IsMoore G) : (relativelyCompactConjugacySubgroup G).FiniteIndex := by
  classical
  obtain ⟨H, hchar, hindex, _, hcomm⟩ := (Papers.PedersenFellMooreRanks.robertsonStatement G).mp
    (legacy_isMoore_iff_paper_isMoore.mp hMoore)
  have hchar' : Toolkit.Tricks.Topology.IsTopologicallyCharacteristic H := by
    change IsTopologicallyCharacteristic H at hchar
    exact hchar
  have hHnormal : H.Normal :=
    Toolkit.Tricks.Topology.IsTopologicallyCharacteristic.normal hchar'
  let : H.Normal := hHnormal
  let N : Subgroup G := H.topologicalClosure
  have hNnormal : N.Normal := H.is_normal_topologicalClosure
  let : N.Normal := hNnormal
  let : H.FiniteIndex := hindex
  have hNindexDirect : N.FiniteIndex := Subgroup.finiteIndex_of_le H.le_topologicalClosure
  let : N.FiniteIndex := hNindexDirect
  have hNopenIndex : IsOpen (N : Set G) ∧ N.FiniteIndex :=
    ⟨N.isOpen_of_isClosed_of_finiteIndex H.isClosed_topologicalClosure, hNindexDirect⟩
  have hNopen : IsOpen (N : Set G) := by
    simpa [N] using hNopenIndex.1
  have hNindex : N.FiniteIndex := by
    simpa [N] using hNopenIndex.2
  let : N.FiniteIndex := hNindex
  have hNcomm : Toolkit.Tricks.Topology.HasCompactCommutator N := by
    simpa [N, HasCompactCommutator] using
      (Toolkit.Tricks.Topology.isCompact_commutator_closure_topologicalClosure H hcomm)
  have hC : IsCompact (Subtype.val '' (closure (commutator N : Set N))) :=
    hNcomm.image continuous_subtype_val
  have hNle : N ≤ relativelyCompactConjugacySubgroup G := by
    intro x hx
    apply (Toolkit.Tricks.Topology.mem_relativelyCompactConjugacySubgroup_iff x).2
    let C : Set G := Subtype.val '' (closure (commutator N : Set N))
    have hCcompact : IsCompact C := by simpa [C] using hC
    let Q := G ⧸ N
    let rep : Q → G := fun q => Classical.choose (QuotientGroup.mk'_surjective N q)
    have hrep (q : Q) : QuotientGroup.mk' N (rep q) = q :=
      Classical.choose_spec (QuotientGroup.mk'_surjective N q)
    let pieces : Q → Set G := fun q =>
      (fun y : G => rep q * y * (rep q)⁻¹) '' (C * {x})
    have hpiece (q : Q) : IsCompact (pieces q) := by
      apply (hCcompact.mul isCompact_singleton).image
      exact (continuous_const.mul continuous_id).mul continuous_const
    have hcover : Set.range (fun g : G => g * x * g⁻¹) ⊆ ⋃ q : Q, pieces q := by
      rintro y ⟨g, rfl⟩
      let q : Q := QuotientGroup.mk' N g
      obtain ⟨z, hzN, hzg⟩ :=
        (QuotientGroup.mk'_eq_mk' N).1 (by simpa [q] using (hrep q))
      have hxN : x ∈ N := hx
      let c : G := ((⁅(⟨z, hzN⟩ : N), (⟨x, hxN⟩ : N)⁆ : N) : G)
      have hc : c ∈ C := by
        apply Set.mem_image_of_mem
        exact subset_closure
          (Subgroup.commutator_mem_commutator (by simp) (by simp))
      have hconj : z * x * z⁻¹ = c * x := by
        simp [c, commutatorElement_def, mul_assoc]
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      change g * x * g⁻¹ ∈
        (fun y : G => rep q * y * (rep q)⁻¹) '' (C * {x})
      rw [← hzg]
      change rep q * z * x * (rep q * z)⁻¹ ∈
        (fun y : G => rep q * y * (rep q)⁻¹) '' (C * {x})
      have hEq : rep q * z * x * (rep q * z)⁻¹ =
          rep q * (z * x * z⁻¹) * (rep q)⁻¹ := by
        rw [mul_inv_rev]
        simp only [mul_assoc]
      rw [hEq]
      have hmul : z * x * z⁻¹ ∈ C * {x} :=
        Set.mem_mul.mpr ⟨c, hc, x, by simp, hconj.symm⟩
      exact Set.mem_image_of_mem _ hmul
    have hcompact : IsCompact (⋃ q : Q, pieces q) :=
      isCompact_iUnion hpiece
    have hcl : closure (Set.range fun g : G => g * x * g⁻¹) ⊆ ⋃ q : Q, pieces q :=
      closure_minimal hcover hcompact.isClosed
    exact hcompact.of_isClosed_subset isClosed_closure hcl
  have hfcIndex : (relativelyCompactConjugacySubgroup G).FiniteIndex :=
    Subgroup.finiteIndex_of_le hNle
  exact hfcIndex
/-- In [a locally compact Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus,hLC)
with [the Moore property](hyp:hMoore), [the commutator subgroup of the subgroup of relatively
compact conjugacy classes has compact closure in that subgroup's subspace topology](goal).

This is the other structural obligation of the FC-minus construction. Individual relatively
compact conjugacy classes do not suffice in arbitrary groups; the Moore assumption must
be used in proving a single compact bound for the derived subgroup. -/
theorem hasCompactCommutator_relativelyCompactConjugacySubgroup_of_isMoore
    [hG : IsTopologicalGroup G] [hHaus : T2Space G] [hLC : LocallyCompactSpace G]
    (hMoore : IsMoore G) : HasCompactCommutator (relativelyCompactConjugacySubgroup G) := by
  obtain ⟨N, hClosed, hOpen, hNormal, hFinite, hComm, hNle⟩ :=
    StructuralSupport.exists_closed_normal_finiteIndex_compactDerived_le_fc
      (legacy_isMoore_iff_paper_isMoore.mp hMoore)
  let F : Subgroup G := relativelyCompactConjugacySubgroup G
  have hFOpen : IsOpen (F : Set G) := Subgroup.isOpen_mono hNle hOpen
  have hFClosed : IsClosed (F : Set G) := F.isClosed_of_isOpen hFOpen
  let N' : Subgroup F := N.subgroupOf F
  have : N.Normal := hNormal
  have : N.FiniteIndex := hFinite
  have : N'.Normal := inferInstance
  have : N'.FiniteIndex := inferInstance
  have hN'Closed : IsClosed (N' : Set F) := hClosed.preimage continuous_subtype_val
  let e : N' ≃ₜ* N := Subgroup.subgroupOfContinuousMulEquivOfLe hNle
  have hN'Comm : HasCompactCommutator N' :=
    StructuralSupport.hasCompactCommutator_of_continuousMulEquiv e.symm hComm
  apply StructuralSupport.compact_derived_of_closed_normal_compactDerived_finiteIndex_fc
    N' hN'Closed hN'Comm
  intro r
  have hr : IsCompact (closure (Set.range (fun g : G ↦ g * (r : G) * g⁻¹))) :=
    (mem_relativelyCompactConjugacySubgroup_iff (r : G)).mp r.property
  have hpre : IsCompact ((Subtype.val : F → G) ⁻¹'
      closure (Set.range (fun g : G ↦ g * (r : G) * g⁻¹))) := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage _ hr
    rw [Subtype.range_val_subtype]
    exact hFClosed
  apply hpre.of_isClosed_subset isClosed_closure
  apply closure_minimal ?_ (isClosed_closure.preimage continuous_subtype_val)
  rintro x ⟨g, rfl⟩
  exact subset_closure ⟨(g : G), rfl⟩

/-- [A locally compact Hausdorff Moore group](hyp:G,hGroup,hTop,hG,hHaus,hLC,hMoore)
[contains a topologically characteristic subgroup of finite index whose commutator has compact
closure in the subgroup](goal).

This is the structural necessity, separated from maximal almost periodicity. Robertson's
p. 596 outline uses the inverse-limit characterization of Moore groups (Theorem 3A) and
the FC-minus subgroup. Its topological characteristicity is proved without a Moore
assumption in the lower layer; finite index and compact commutator closure remain
independent structural obligations. -/
theorem exists_characteristic_finiteIndex_hasCompactCommutator_of_isMoore
    [hG : IsTopologicalGroup G] [hHaus : T2Space G] [hLC : LocallyCompactSpace G]
    (hMoore : IsMoore G) :
    ∃ H : Subgroup G, IsTopologicallyCharacteristic H ∧ H.FiniteIndex ∧
      HasCompactCommutator H := by
  exact ⟨relativelyCompactConjugacySubgroup G,
    isTopologicallyCharacteristic_relativelyCompactConjugacySubgroup,
    finiteIndex_relativelyCompactConjugacySubgroup_of_isMoore hMoore,
    hasCompactCommutator_relativelyCompactConjugacySubgroup_of_isMoore hMoore⟩
/-- For [a subgroup](hyp:H) of [a Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus),
[compact commutator closure in the subgroup](hyp:hComm) implies
[compact commutator closure in its topological closure](goal).

Map the compact derived closure into the ambient group, where it is closed. Continuity of
the commutator map and density then put all commutators of the closure in that compact
subgroup. This lemma does not require local compactness, finite index, or MAP. -/
theorem hasCompactCommutator_topologicalClosure [hG : IsTopologicalGroup G]
    [hHaus : T2Space G] (H : Subgroup G) (hComm : HasCompactCommutator H) :
    HasCompactCommutator H.topologicalClosure := by
  exact isCompact_commutator_closure_topologicalClosure H hComm
/-- For [a finite index subgroup](hyp:H,hIndex) of
[a topological group](hyp:G,hGroup,hTop,hG),
[its topological closure is open and still has finite index](goal). -/
theorem isOpen_finiteIndex_topologicalClosure [hG : IsTopologicalGroup G]
    (H : Subgroup G) (hIndex : H.FiniteIndex) :
    IsOpen (H.topologicalClosure : Set G) ∧ H.topologicalClosure.FiniteIndex := by
  have : H.FiniteIndex := hIndex
  have : H.topologicalClosure.FiniteIndex := Subgroup.finiteIndex_of_le H.le_topologicalClosure
  exact ⟨H.topologicalClosure.isOpen_of_isClosed_of_finiteIndex
    H.isClosed_topologicalClosure, inferInstance⟩
/-- [A locally compact Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus,hLC)
with [the Takahashi property](hyp:hTak) has [the Moore property](goal).

The reference reduces through discrete groups, Lie groups with abelian identity component,
general Lie groups, and arbitrarily small compact normal subgroups with Lie quotients.
Each reduction needs its own analytic or structural proof; this is not a definitional bridge.

The proof below does not carry out these reductions: it applies the axiom
`Papers.PedersenFellMooreRanks.robertsonStatement`, which is Robertson's Theorem 1 itself. -/
theorem isMoore_of_isTakahashi [hG : IsTopologicalGroup G] [hHaus : T2Space G]
    [hLC : LocallyCompactSpace G] (hTak : IsTakahashi G) : IsMoore G := by
  apply legacy_isMoore_iff_paper_isMoore.mpr
  apply (Papers.PedersenFellMooreRanks.robertsonStatement G).mpr
  obtain ⟨K, hKGroup, hKTop, hKTopGroup, hKCompact, hKHaus, f, hf⟩ := hTak.1
  let ftop : (⊤ : Subgroup G) →ₜ* K := f.comp
    { (⊤ : Subgroup G).subtype with continuous_toFun := continuous_subtype_val }
  refine ⟨⊤, ?_, inferInstance, ?_, compactCommutator_top_of_compactCommutator hTak.2⟩
  · intro e g
    simp
  · exact ⟨K, hKGroup, hKTop, hKTopGroup, hKCompact, hKHaus, ftop,
      hf.comp Subtype.val_injective⟩

/-- If [a subgroup](hyp:H) of [a locally compact Hausdorff topological group](hyp:G,hGroup,
hTop,hG,hHaus,hLC) has [finite index](hyp:hIndex) and [the Takahashi property](hyp:hTak),
then [the ambient group has the Moore property](goal).

There is deliberately no assumption that H is closed, open, or locally compact. The
elementary closure and compact commutator steps are isolated above. Passing maximal almost
periodicity to this closure and the analytic finite-extension argument still require
proofs. Algebraic finite-index induction alone does not establish strong continuity. -/
theorem isMoore_of_finiteIndex_isTakahashi [hG : IsTopologicalGroup G]
    [hHaus : T2Space G] [hLC : LocallyCompactSpace G] (H : Subgroup G)
    (hIndex : H.FiniteIndex) (hTak : IsTakahashi H) : IsMoore G := by
  let L : Subgroup G := H.topologicalClosure
  have hClosed : IsClosed (L : Set G) := H.isClosed_topologicalClosure
  have : LocallyCompactSpace L := hClosed.locallyCompactSpace
  let H' : Subgroup L := H.subgroupOf L
  let e : H' ≃ₜ* H := Subgroup.subgroupOfContinuousMulEquivOfLe H.le_topologicalClosure
  have hDense : Dense (H' : Set L) := by
    rw [dense_iff_closure_eq]
    ext x
    simp only [Set.mem_univ, iff_true]
    rw [closure_subtype]
    change (x : G) ∈ closure (Subtype.val '' (H' : Set L))
    have himage : Subtype.val '' (H' : Set L) = (H : Set G) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hy
        exact ⟨⟨y, H.le_topologicalClosure hy⟩, hy, rfl⟩
    rw [himage]
    exact x.property
  have hQuotient : IsMaximallyAlmostPeriodic (TopologicalAbelianization L) := by
    have : IsClosed ((commutator L).topologicalClosure : Set L) := isClosed_closure
    apply isMaximallyAlmostPeriodic_of_isMoore
    exact legacy_isMoore_iff_paper_isMoore.mpr
      (Papers.PedersenFellMooreRanks.locallyCompactAbelian_isMoore
        (TopologicalAbelianization L))
  obtain ⟨K, hKgroup, hKtop, hKcont, hKcompact, hKhaus, f, hf⟩ := hTak.1
  obtain ⟨A, hAgroup, hAtop, hAcont, hAcompact, hAhaus, a, ha⟩ := hQuotient
  let e' : H' →ₜ* H := { e.toMonoidHom with continuous_toFun := e.continuous }
  let f' : H' →ₜ* K := f.comp e'
  have hf' : Function.Injective f' := hf.comp e.injective
  have hComm' : IsCompact (closure (commutator H' : Set H')) :=
    StructuralSupport.hasCompactCommutator_of_continuousMulEquiv e.symm hTak.2
  obtain ⟨p, hp⟩ := StructuralSupport.dense_compact_embedding_product H' hDense hComm' f' hf' a ha
  have hLMAP : IsMaximallyAlmostPeriodic L :=
    ⟨K × A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, p, hp⟩
  have hLComm : HasCompactCommutator L := hasCompactCommutator_topologicalClosure H hTak.2
  have hLMoore : IsMoore L := isMoore_of_isTakahashi ⟨hLMAP, hLComm⟩
  obtain ⟨hOpen, hFinite⟩ := isOpen_finiteIndex_topologicalClosure H hIndex
  apply legacy_isMoore_iff_paper_isMoore.mpr
  exact (Papers.PedersenFellMooreRanks.moore_openFiniteIndex_iff_source G L hOpen hFinite).2
    (legacy_isMoore_iff_paper_isMoore.mp hLMoore)

/-- For [a locally compact Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus,hLC),
[every irreducible strongly continuous unitary representation on a complex Hilbert space is
finite dimensional if and only if there is a finite-index subgroup invariant under every
homeomorphic group automorphism, admitting a continuous injective homomorphism into a compact
Hausdorff group and having compact closure of its commutator subgroup in its subspace
topology](goal).

This restates Robertson's structure theorem for Moore groups, Theorem 1, with the Takahashi
condition expanded into its two defining requirements. It is not a proof of that theorem:
both directions rest on the axiom `Papers.PedersenFellMooreRanks.robertsonStatement`, which
states it, and the result depends on further axioms of `Papers.PedersenFellMooreRanks`;
see `Verification.md`. -/
theorem isMoore_iff_exists_characteristic_finiteIndex (G : Type u) [hGroup : Group G]
    [hTop : TopologicalSpace G] [hG : IsTopologicalGroup G] [hHaus : T2Space G]
    [hLC : LocallyCompactSpace G] :
    IsMoore G ↔ ∃ H : Subgroup G, IsTopologicallyCharacteristic H ∧ H.FiniteIndex ∧
      IsMaximallyAlmostPeriodic H ∧ HasCompactCommutator H := by
  constructor
  · intro hMoore
    obtain ⟨H, hChar, hIndex, hComm⟩ :=
      exists_characteristic_finiteIndex_hasCompactCommutator_of_isMoore hMoore
    exact ⟨H, hChar, hIndex,
      isMaximallyAlmostPeriodic_subgroup H (isMaximallyAlmostPeriodic_of_isMoore hMoore),
      hComm⟩
  · rintro ⟨H, _hChar, hIndex, hMAP, hComm⟩
    exact isMoore_of_finiteIndex_isTakahashi H hIndex ⟨hMAP, hComm⟩
/-- [A locally compact Hausdorff Moore group](hyp:G,hGroup,hTop,hG,hHaus,hLC,hMoore)
[contains a closed, open, normal subgroup of finite index whose commutator has compact
closure in that subgroup's subspace topology](goal).

Take the topological closure of the subgroup from the structural necessity argument.
This proves the closure reduction often needed in applications without imposing closedness
or openness on the subgroup in the structure theorem. -/
theorem exists_closed_normal_finiteIndex_hasCompactCommutator_of_isMoore
    [hG : IsTopologicalGroup G] [hHaus : T2Space G] [hLC : LocallyCompactSpace G]
    (hMoore : IsMoore G) :
    ∃ H : Subgroup G, IsClosed (H : Set G) ∧ IsOpen (H : Set G) ∧ H.Normal ∧
      H.FiniteIndex ∧ HasCompactCommutator H := by
  obtain ⟨H, hChar, hIndex, hComm⟩ :=
    exists_characteristic_finiteIndex_hasCompactCommutator_of_isMoore hMoore
  have : H.Normal := hChar.normal
  obtain ⟨hOpen, hFinite⟩ := isOpen_finiteIndex_topologicalClosure H hIndex
  exact ⟨H.topologicalClosure, H.isClosed_topologicalClosure, hOpen,
    Subgroup.is_normal_topologicalClosure H, hFinite,
    hasCompactCommutator_topologicalClosure H hComm⟩


end Toolkit.Tricks.Topology
