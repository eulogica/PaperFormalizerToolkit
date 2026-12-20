module
public import Papers.PedersenFellMooreRanks.Helpers.FiniteIndexFrobenius
public import Papers.PedersenFellMooreRanks.Helpers.FCSubgroup
public import Papers.PedersenFellMooreRanks.T4
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.MooreGroups
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.RelativelyCompactConjugacy

/-!
# Archbold–Kaniuth upper multiplicity gate
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open scoped ContRepresentation Pointwise commutatorElement
-- @env: S3
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- For [a locally compact Hausdorff topological group G](hyp:G), the [FC⁻ subgroup](goal)
consists of the elements whose conjugacy classes have compact closure. -/
abbrev fcSubgroup := Toolkit.Tricks.Topology.relativelyCompactConjugacySubgroup G
  -- @realizes G_\mathrm{FC}(relatively compact conjugacy classes)

omit [LocallyCompactSpace G] in
-- keep: Preserve the verified public fcSubgroup_eq_fellConstraintFCSubgroup interface in CitedMultiplicity from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- [The FC⁻ subgroup agrees with the subgroup used in the Fell-rank constraints](goal). -/
lemma fcSubgroup_eq_fellConstraintFCSubgroup : fcSubgroup G = fellConstraintFCSubgroup G := rfl

/-- If [G is a Moore group](hyp:hMoore), [its FC⁻ subgroup is open and has finite index](goal).

Robertson's
finite-index subgroup with compact commutator closure gives an open finite-index closure;
its conjugacy classes are relatively compact within that closure, and finitely many cosets
control conjugation by the whole group. -/
-- @node: lem:fc-subgroup-open-finite-index
lemma fcSubgroup_open_finiteIndex_of_isMoore (hMoore : IsMooreGroup G) :
    IsOpen (fcSubgroup G : Set G) ∧ (fcSubgroup G).FiniteIndex := by
  classical
  obtain ⟨H, hchar, hindex, _, hcomm⟩ := (robertsonStatement G).mp hMoore
  have hchar' : Toolkit.Tricks.Topology.IsTopologicallyCharacteristic H := by
    change IsTopologicallyCharacteristic G H at hchar
    exact hchar
  have hHnormal : H.Normal :=
    Toolkit.Tricks.Topology.IsTopologicallyCharacteristic.normal hchar'
  letI : H.Normal := hHnormal
  let N : Subgroup G := H.topologicalClosure
  have hNnormal : N.Normal := H.is_normal_topologicalClosure
  letI : N.Normal := hNnormal
  have hNopenIndex :=
    Toolkit.Tricks.Topology.isOpen_finiteIndex_topologicalClosure H hindex
  have hNopen : IsOpen (N : Set G) := by
    simpa [N] using hNopenIndex.1
  have hNindex : N.FiniteIndex := by
    simpa [N] using hNopenIndex.2
  letI : N.FiniteIndex := hNindex
  have hNcomm : Toolkit.Tricks.Topology.HasCompactCommutator N := by
    simpa [N] using
      (Toolkit.Tricks.Topology.hasCompactCommutator_topologicalClosure H hcomm)
  have hC : IsCompact (Subtype.val '' (closure (commutator N : Set N))) :=
    hNcomm.image continuous_subtype_val
  have hNle : N ≤ fcSubgroup G := by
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
  have hfcIndex : (fcSubgroup G).FiniteIndex :=
    Subgroup.finiteIndex_of_le hNle
  have hfcOpen : IsOpen (fcSubgroup G : Set G) := by
    have hcover : (fcSubgroup G : Set G) =
        ⋃ y : fcSubgroup G, (Homeomorph.mulLeft (y : G)) '' (N : Set G) := by
      ext x
      constructor
      · intro hx
        refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
        simpa using
          (Set.mem_image_of_mem (Homeomorph.mulLeft (x:G))
            (show (1:G) ∈ (N:Set G) by simp))
      · intro hx
        simp only [Set.mem_iUnion] at hx
        rcases hx with ⟨y, hy⟩
        simp only [Set.mem_image] at hy
        rcases hy with ⟨z, hz, hzx⟩
        rw [← hzx]
        exact (fcSubgroup G).mul_mem y.property (hNle hz)
    rw [hcover]
    exact isOpen_iUnion fun y => (Homeomorph.isOpen_image _).2 hNopen
  exact ⟨hfcOpen, hfcIndex⟩
  -- @realizes G_\mathrm{FC}(relatively compact conjugacy classes)

/-- For [a locally compact Hausdorff topological group G](hyp:G) and [a subgroup H](hyp:H),
the [continuous inclusion homomorphism](goal) sends each element of H to the same element
of G. -/
def subgroupContinuousInclusion (H : Subgroup G) : H →ₜ* G :=
  {H.subtype with continuous_toFun := continuous_subtype_val}

/-- For [a locally compact Hausdorff topological group G](hyp:G) and [an irreducible unitary
representation π](hyp:π), the [group upper multiplicity](goal) is obtained by
[forming the integrated group-algebra representation](step:1) and [taking its upper
multiplicity if it is irreducible, and zero otherwise](step:2). -/
noncomputable def groupUpperMultiplicity (π : GroupIrreducibleRepresentation G) : ℕ∞ := by
  classical
  let R := groupIntegratedRepresentation G π.1
  exact if hR : R.IsIrreducible then upperMultiplicity ⟨R, hR⟩ else 0

/-- For [a locally compact Hausdorff topological group G](hyp:G), [a unitary representation
π of G](hyp:π), and [a unitary representation σ of its FC⁻ subgroup](hyp:σ), the
[subrepresentation condition](goal) means that σ embeds complex-linearly and isometrically
into π by a map that intertwines the subgroup actions. -/
def ContainsSubrepresentation (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation (fcSubgroup G)) : Prop :=
  ∃ U : σ.H →ₗᵢ[ℂ] π.H, ∀ h ξ, U (σ.op h ξ) = π.op h.1 (U ξ)

/-- For [a locally compact Hausdorff topological group G](hyp:G), [a unitary representation
π of G](hyp:π), and [a unitary representation σ of its FC⁻ subgroup](hyp:σ), the
[FC⁻ induced multiplicity](goal) is the dimension of the space of continuous intertwiners
from the coinduced representation of σ to π, with infinite dimension recorded as infinity.

It uses the source orientation
`Hom_G(V^σ, π)` from Moore's Frobenius reciprocity theorem. The standard unitary adjoint
identification with the opposite multiplicity orientation is included in the composite
Archbold–Kaniuth source gate below. -/
noncomputable def fcInducedMultiplicity (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation (fcSubgroup G)) : ℕ∞ :=
  linearDimension (((unitaryToCont σ).coind
    (subgroupContinuousInclusion G (fcSubgroup G))) →ⁱL unitaryToCont π)
/-- For [a locally compact Hausdorff topological group G](hyp:G), [a unitary representation
π of G](hyp:π), and [a unitary representation σ of its FC⁻ subgroup](hyp:σ), the
[restricted intertwiner space](goal) is the complex vector space of bounded linear maps
from σ to π that intertwine the FC⁻ subgroup actions. -/
def fcRestrictedHomSpace (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation (fcSubgroup G)) :
    Submodule ℂ (σ.H →L[ℂ] π.H) where
  carrier := {T | ∀ h ξ, T (σ.op h ξ) = π.op h.1 (T ξ)}
  zero_mem' := by intro h ξ; simp
  add_mem' := by
    intro S T hS hT h ξ
    simp only [ContinuousLinearMap.add_apply, hS h, hT h, map_add]
  smul_mem' := by
    intro c T hT h ξ
    simp only [ContinuousLinearMap.smul_apply, hT h, map_smul]

/-- If [σ is irreducible](hyp:hσ) and [ξ is a nonzero vector in its Hilbert space](hyp:hξ),
[two bounded intertwiners from σ into the restriction of π that agree at ξ agree
everywhere](goal). -/
lemma fcRestrictedHomSpace_eval_injective (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation (fcSubgroup G)) (hσ : σ.IsIrreducible)
    (ξ : σ.H) (hξ : ξ ≠ 0) :
    Function.Injective (fun T : fcRestrictedHomSpace G π σ ↦ T.1 ξ) := by
  intro S T hEval
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro y
  let D : Submodule ℂ σ.H := (S.1 - T.1).ker
  have hDclosed : IsClosed (D : Set σ.H) := by
    change IsClosed ((S.1 - T.1) ⁻¹' ({0} : Set π.H))
    exact isClosed_singleton.preimage (S.1 - T.1).continuous
  have hDinv (h : fcSubgroup G) (z : σ.H) (hz : z ∈ D) : σ.op h z ∈ D := by
    have hz' : (S.1 - T.1) z = 0 := by simpa [D] using hz
    change (S.1 - T.1) (σ.op h z) = 0
    calc
      (S.1 - T.1) (σ.op h z) = S.1 (σ.op h z) - T.1 (σ.op h z) := rfl
      _ = π.op h.1 (S.1 z) - π.op h.1 (T.1 z) := by rw [S.2 h z, T.2 h z]
      _ = π.op h.1 ((S.1 - T.1) z) := by simp only [ContinuousLinearMap.sub_apply, map_sub]
      _ = 0 := by rw [hz']; simp
  rcases hσ.2 D hDclosed hDinv with hbot | htop
  · have hξD : ξ ∈ D := by
      change (S.1 - T.1) ξ = 0
      exact sub_eq_zero.mpr hEval
    rw [hbot] at hξD
    have hzero : ξ = 0 := by simpa using hξD
    exact (hξ hzero).elim
  · have hyD : y ∈ D := by rw [htop]; simp
    change (S.1 - T.1) y = 0 at hyD
    exact sub_eq_zero.mp (by simpa only [ContinuousLinearMap.sub_apply] using hyD)

private def fcRestrictedHomSpace_eval (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation (fcSubgroup G)) (ξ : σ.H) :
    fcRestrictedHomSpace G π σ →ₗ[ℂ] π.H where
  toFun T := T.1 ξ
  map_add' := by intro S T; rfl
  map_smul' := by intro c T; rfl

-- keep: Preserve the verified public fcRestrictedHomSpace_linearDimension_le interface in CitedMultiplicity from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- If [π has a finite-dimensional Hilbert space](hyp:hπ) and [σ is irreducible](hyp:hσ),
[the dimension of the bounded intertwiner space from σ into the restriction of π is at
most the dimension of π](goal). -/
lemma fcRestrictedHomSpace_linearDimension_le (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation (fcSubgroup G)) (hπ : FiniteDimensional ℂ π.H)
    (hσ : σ.IsIrreducible) :
    linearDimension (fcRestrictedHomSpace G π σ) ≤ (Module.finrank ℂ π.H : ℕ∞) := by
  classical
  letI : Nontrivial σ.H := hσ.1
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : σ.H)
  let ev := fcRestrictedHomSpace_eval G π σ ξ
  have hev : Function.Injective ev :=
    fcRestrictedHomSpace_eval_injective G π σ hσ ξ hξ
  have hfd : FiniteDimensional ℂ (fcRestrictedHomSpace G π σ) :=
    FiniteDimensional.of_injective ev hev
  letI : FiniteDimensional ℂ π.H := hπ
  letI := hfd
  rw [linearDimension, if_pos hfd]
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective hev
private def fcContinuousRestrictedHomToSubmodule (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation (fcSubgroup G)) :
    (unitaryToCont σ →ⁱL (unitaryToCont π).restrict (fcSubgroup G).subtype) →ₗ[ℂ]
      fcRestrictedHomSpace G π σ where
  toFun T := ⟨T.toContinuousLinearMap, fun h ξ ↦ T.isIntertwining h ξ⟩
  map_add' S T := rfl
  map_smul' c T := rfl

private lemma fcContinuousRestrictedHomToSubmodule_injective (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation (fcSubgroup G)) :
    Function.Injective (fcContinuousRestrictedHomToSubmodule G π σ) := by
  intro S T hST
  apply ContIntertwiningMap.ext
  exact congrArg Subtype.val hST
/-- If [the FC⁻ subgroup is open](hyp:hOpen) and [has finite index](hyp:hindex),
[π is finite-dimensional](hyp:hπ), [σ is irreducible](hyp:hσ), and [σ occurs as a
subrepresentation of the restriction of π](hyp:hcontains), [the FC⁻ induced multiplicity
of π relative to σ is at most the dimension of π](goal).

The continuous coinduction carrier
is identified with algebraic coinduction on open cosets; Mathlib's proved finite-index
induction/coinduction isomorphism and algebraic Frobenius reciprocity give the restricted-Hom
injection. Evaluation at a nonzero irreducible inducing vector then bounds its dimension by `π.H`.
Moore, "On the Frobenius reciprocity theorem for locally compact groups," Pacific J. Math. 12
(1962), §2, printed p. 361 and §4, printed pp. 364–365 motivates this orientation. No result from
that source is postulated here; the former source-axiom registration is retained historically. -/
-- @node: lem:moore-frobenius-multiplicity-bound
lemma mooreFrobeniusMultiplicityBound
    (hOpen : IsOpen (fcSubgroup G : Set G))
    (hindex : (fcSubgroup G).FiniteIndex)
    (π : GroupUnitaryRepresentation G) (σ : GroupUnitaryRepresentation (fcSubgroup G))
    (hπ : FiniteDimensional ℂ π.H) (hσ : σ.IsIrreducible)
    (hcontains : ContainsSubrepresentation G π σ) :
    fcInducedMultiplicity G π σ ≤ (Module.finrank ℂ π.H : ℕ∞) := by
  classical
  letI : FiniteDimensional ℂ π.H := hπ
  obtain ⟨U, _⟩ := hcontains
  letI : FiniteDimensional ℂ σ.H :=
    FiniteDimensional.of_injective U.toLinearMap U.injective
  letI : (fcSubgroup G).FiniteIndex := hindex
  let F := (fcContinuousRestrictedHomToSubmodule G π σ).comp
    (openFiniteIndexCoindHomToRestricted (fcSubgroup G) hOpen σ π)
  have hF : Function.Injective F :=
    (fcContinuousRestrictedHomToSubmodule_injective G π σ).comp
      (openFiniteIndexCoindHomToRestricted_injective (fcSubgroup G) hOpen σ π)
  letI : Nontrivial σ.H := hσ.1
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : σ.H)
  let ev := fcRestrictedHomSpace_eval G π σ ξ
  have hev : Function.Injective ev :=
    fcRestrictedHomSpace_eval_injective G π σ hσ ξ hξ
  let E := ev.comp F
  have hE : Function.Injective E := hev.comp hF
  letI : FiniteDimensional ℂ
      (((unitaryToCont σ).coind (subgroupContinuousInclusion G (fcSubgroup G))) →ⁱL
        unitaryToCont π) := FiniteDimensional.of_injective E hE
  rw [fcInducedMultiplicity, linearDimension, if_pos (inferInstance : FiniteDimensional ℂ _)]
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective hE

/-- R. J. Archbold and E. Kaniuth (1999), "Upper and lower multiplicity for irreducible
representations of SIN-groups," Theorem 2.1, journal p. 695 / published-scan PDF p. 4,
DOI 10.1215/ijm/1256044611. This is a composite source gate: Archbold–Kaniuth identifies upper
multiplicity with multiplicity in induction from the FC⁻ subgroup; Moore's §2 Frobenius theorem
(printed p. 361) and §4 finite-measure proposition (printed pp. 364–365) supply the finite-index
continuous-coinduction Hom model used by `fcInducedMultiplicity`. Thus the Lean conclusion is the
source theorem under the explicit coded coinduction model, not a verbatim statement of Theorem 2.1.
-/
-- @source-axiom: lem:archbold-kaniuth-upper-multiplicity
axiom archboldKaniuthMultiplicityStatement :
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G], IsMooreGroup G →
    IsOpen (fcSubgroup G : Set G) → (fcSubgroup G).FiniteIndex →
    ∀ (π : GroupIrreducibleRepresentation G)
      (σ : GroupIrreducibleRepresentation (fcSubgroup G)),
      ContainsSubrepresentation G π.1 σ.1 →
      groupUpperMultiplicity G π = fcInducedMultiplicity G π.1 σ.1

-- @node: helper:archbold-kaniuth-multiplicity-coinduction
/-- If [G is a Moore group](hyp:hMoore), [its FC⁻ subgroup is open](hyp:hOpen) and
[has finite index](hyp:hindex), and [the irreducible σ occurs in the restriction of the
irreducible π](hyp:hcontains), [the upper multiplicity of π equals the dimension of the
intertwiner space from the coinduction of σ to π](goal). -/
lemma archboldKaniuthMultiplicityStatement_coinduction
    (hMoore : IsMooreGroup G) (hOpen : IsOpen (fcSubgroup G : Set G))
    (hindex : (fcSubgroup G).FiniteIndex) (π : GroupIrreducibleRepresentation G)
    (σ : GroupIrreducibleRepresentation (fcSubgroup G))
    (hcontains : ContainsSubrepresentation G π.1 σ.1) :
    groupUpperMultiplicity G π = fcInducedMultiplicity G π.1 σ.1 :=
  archboldKaniuthMultiplicityStatement G hMoore hOpen hindex π σ hcontains

end Papers.PedersenFellMooreRanks
