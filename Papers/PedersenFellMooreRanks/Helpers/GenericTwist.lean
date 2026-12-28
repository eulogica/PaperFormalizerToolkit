module

public import Papers.PedersenFellMooreRanks.Helpers.CharacterAnnihilator
public import Papers.PedersenFellMooreRanks.Helpers.CharacterTwist
public import Papers.PedersenFellMooreRanks.Helpers.CitedMultiplicity
public import Papers.PedersenFellMooreRanks.Helpers.NormalRestrictionCliffordOrbit
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Baire.Lemmas

/-!
# Generic characters of the subgroup of relatively compact conjugacy classes

Let N be the subgroup of the elements of a locally compact group G with relatively compact conjugacy
classes. Suppose that N is open and of finite index and that its commutator subgroup has compact
closure. If an element g of G fixes all characters of N in a neighbourhood of the trivial character,
then the commutators of g with elements of N form a relatively compact set and g belongs to N.

Consequently, for a finite-dimensional irreducible representation σ of N and finitely many elements
g outside N, there are characters χ of N arbitrarily close to the trivial one for which σ ⊗ χ is not
equivalent to its conjugate by any of the elements g.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology

/-- [The preimage of a compact set under the quotient map by a compact normal subgroup](hyp:hK,hC)
[is compact](goal). -/
lemma isCompact_preimage_quotient {N : Type u} [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] {K : Subgroup N} (hK : IsCompact (K : Set N)) {C : Set (N ⧸ K)}
    (hC : IsCompact C) : IsCompact ((QuotientGroup.mk : N → N ⧸ K) ⁻¹' C) := by
  refine (isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨QuotientGroup.continuous_mk,
    QuotientGroup.isClosedMap_coe hK, fun y ↦ ?_⟩).isCompact_preimage hC
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  have h1 : (QuotientGroup.mk : N → N ⧸ K) ⁻¹' {(x : N ⧸ K)} = (fun k ↦ x * k) '' (K : Set N) := by
    ext z
    rw [mem_preimage, mem_singleton_iff, eq_comm, QuotientGroup.eq]
    exact ⟨fun h ↦ ⟨x⁻¹ * z, h, by group⟩, by rintro ⟨k, hk, rfl⟩; simpa using hk⟩
  rw [h1]
  exact hK.image (continuous_const.mul continuous_id)

/-- For [a group N whose commutator subgroup has compact closure](hyp:hN), let [W be a neighbourhood
of the trivial character](hyp:hW) and [D a set of elements on which all characters in W are equal to
1](hyp:hD). [Then D has compact closure](goal). -/
theorem isCompact_closure_of_characters_eq_one' {N : Type u} [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] [LocallyCompactSpace N] [T2Space N]
    (hN : IsCompact (closure (commutator N : Set N))) {W : Set (PontryaginDual N)} (hW : W ∈ 𝓝 1)
    {D : Set N} (hD : ∀ χ ∈ W, ∀ x ∈ D, χ x = 1) : IsCompact (closure D) := by
  let K := (commutator N).topologicalClosure
  have hK : IsCompact (K : Set N) := hN
  have : IsClosed (K : Set N) := isClosed_closure
  let q : N →ₜ* TopologicalAbelianization N :=
    { toMonoidHom := QuotientGroup.mk' K, continuous_toFun := QuotientGroup.continuous_mk }
  have hW' : PontryaginDual.map q ⁻¹' W ∈ 𝓝 1 :=
    (map_continuous (PontryaginDual.map q)).continuousAt.preimage_mem_nhds
      (by simpa only [map_one] using hW)
  have h1 := isCompact_closure_of_characters_eq_one hW' (D := q '' D) (by
    rintro χ hχ _ ⟨x, hx, rfl⟩
    exact hD _ hχ x hx)
  refine (isCompact_preimage_quotient hK h1).of_isClosed_subset isClosed_closure ?_
  exact closure_minimal (fun x hx ↦ subset_closure ⟨x, hx, rfl⟩)
    (isClosed_closure.preimage QuotientGroup.continuous_mk)

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- [Suppose that the subgroup N of relatively compact conjugacy classes is open, has finite index
and has relatively compact commutator subgroup](hyp:hOpen,hindex,hcomm). [If an element g fixes the
characters of N in a neighbourhood of the trivial character](hyp:hW,hg), [then g belongs to
N](goal). -/
theorem mem_fcSubgroup_of_fixes_characters (hOpen : IsOpen (fcSubgroup G : Set G))
    (hindex : (fcSubgroup G).FiniteIndex) [(fcSubgroup G).Normal]
    (hcomm : IsCompact (closure (commutator (fcSubgroup G) : Set (fcSubgroup G)))) {g : G}
    {W : Set (PontryaginDual (fcSubgroup G))} (hW : W ∈ 𝓝 1)
    (hg : ∀ χ ∈ W, ∀ h, χ (normalSubgroupConjugationHom (fcSubgroup G) g h) = χ h) :
    g ∈ fcSubgroup G := by
  let N := fcSubgroup G
  have hclosed : IsClosed (N : Set G) := N.isClosed_of_isOpen hOpen
  have : LocallyCompactSpace N := hOpen.locallyCompactSpace
  let D : Set N := range fun h : N ↦ normalSubgroupConjugationHom N g h * h⁻¹
  have h1 : IsCompact (closure D) := isCompact_closure_of_characters_eq_one' hcomm hW (by
    rintro χ hχ _ ⟨h, rfl⟩
    rw [map_mul, hg χ hχ, map_inv, mul_inv_cancel])
  have h2 : IsCompact (Subtype.val '' closure D) := h1.image continuous_subtype_val
  refine (Toolkit.Tricks.Topology.mem_relativelyCompactConjugacySubgroup_iff g).mpr ?_
  have := N.fintypeQuotientOfFiniteIndex
  let C : Set G := ⋃ q : G ⧸ N, (fun y ↦ q.out * (g * y) * q.out⁻¹) '' (Subtype.val '' closure D)
  have hC : IsCompact C := isCompact_iUnion fun q ↦ h2.image (by fun_prop)
  refine hC.of_isClosed_subset isClosed_closure (closure_minimal ?_ hC.isClosed)
  rintro _ ⟨x, rfl⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N x
  refine mem_iUnion.mpr ⟨(x : G ⧸ N), _,
    ⟨_, subset_closure ⟨h⁻¹, rfl⟩, rfl⟩, ?_⟩
  change (x : G ⧸ N).out * (g * (g⁻¹ * (h⁻¹ : N).1 * g * ((h⁻¹)⁻¹ : N).1)) * (x : G ⧸ N).out⁻¹ = _
  rw [hh, inv_inv, Subgroup.coe_inv]
  group

/-- [Suppose that the subgroup N of relatively compact conjugacy classes is open, has finite index
and has relatively compact commutator subgroup](hyp:hOpen,hindex,hcomm), let σ be a
finite-dimensional unitary representation of N, and let g₁, …, gₙ be [elements outside N](hyp:hg).
[Every neighbourhood W of the trivial character](hyp:hW) [contains a character χ such that, for
all i, no nonzero operator intertwines σ ⊗ χ and its conjugate by gᵢ](goal). -/
theorem exists_generic_twist (hOpen : IsOpen (fcSubgroup G : Set G))
    (hindex : (fcSubgroup G).FiniteIndex) [(fcSubgroup G).Normal]
    (hcomm : IsCompact (closure (commutator (fcSubgroup G) : Set (fcSubgroup G))))
    (σ : GroupUnitaryRepresentation (fcSubgroup G)) [FiniteDimensional ℂ σ.H] {ι : Type*} [Finite ι]
    {g : ι → G} (hg : ∀ i, g i ∉ fcSubgroup G) {W : Set (PontryaginDual (fcSubgroup G))}
    (hW : W ∈ 𝓝 1) :
    ∃ χ ∈ W, ∀ i, ∀ S : σ.H →L[ℂ] σ.H,
      (∀ h v, S ((twistUnitary σ χ).op h v) =
        (twistUnitary σ χ).op (normalSubgroupConjugationHom (fcSubgroup G) (g i) h) (S v)) →
      S = 0 := by
  let N := fcSubgroup G
  have : LocallyCompactSpace N := hOpen.locallyCompactSpace
  let c (i : ι) : N →ₜ* N :=
    { toMonoidHom := normalSubgroupConjugationHom N (g i)
      continuous_toFun := normalSubgroupConjugationHom_continuous N (g i) }
  let θ (i : ι) : PontryaginDual N →ₜ* PontryaginDual N :=
    ContinuousMonoidHom.id _ * (PontryaginDual.map (c i))⁻¹
  have hθ (i : ι) (χ : PontryaginDual N) (h : N) :
      θ i χ h = χ h * (χ (normalSubgroupConjugationHom N (g i) h))⁻¹ := rfl
  let F (i : ι) : Set (PontryaginDual N) := {ψ | ∃ S : σ.H →L[ℂ] σ.H, S ≠ 0 ∧ ∀ h v,
    (ψ h : ℂ) • S (σ.op h v) = (normalConjugateUnitaryRepresentation N (g i) σ).op h (S v)}
  have hF (i : ι) : (F i).Finite := by
    have : FiniteDimensional ℂ (normalConjugateUnitaryRepresentation N (g i) σ).H :=
      inferInstanceAs (FiniteDimensional ℂ σ.H)
    exact finite_twist_intertwiners σ (normalConjugateUnitaryRepresentation N (g i) σ)
  -- The kernel of θ is not a neighbourhood of the trivial character.
  have hdense (i : ι) (ψ : PontryaginDual N) : Dense (θ i ⁻¹' {ψ})ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl, ← Set.not_nonempty_iff_eq_empty]
    rintro ⟨χ₁, hχ₁⟩
    refine hg i (mem_fcSubgroup_of_fixes_characters G hOpen hindex hcomm
      (W := (fun χ ↦ χ₁ * χ) ⁻¹' (θ i ⁻¹' {ψ})) ?_ fun χ hχ h ↦ ?_)
    · refine (continuous_const_mul χ₁).continuousAt.preimage_mem_nhds ?_
      rw [mul_one]
      exact mem_interior_iff_mem_nhds.mp hχ₁
    · have h1 : θ i (χ₁ * χ) = ψ := hχ
      have h2 : χ₁ ∈ θ i ⁻¹' {ψ} := interior_subset hχ₁
      rw [mem_preimage, mem_singleton_iff] at h2
      have h3 : θ i χ = 1 := by
        rw [map_mul, h2] at h1
        exact mul_eq_left.mp h1
      have h4 := DFunLike.congr_fun h3 h
      rw [hθ] at h4
      exact (mul_inv_eq_one.mp h4).symm
  have hopen (i : ι) (ψ : PontryaginDual N) : IsOpen (θ i ⁻¹' {ψ})ᶜ :=
    (isClosed_singleton.preimage (map_continuous (θ i))).isOpen_compl
  let J := Σ i, F i
  have : ∀ i, Finite (F i) := hF
  have hdenseAll : Dense (⋂ j : J, (θ j.1 ⁻¹' {j.2.1})ᶜ) :=
    dense_iInter_of_isOpen (fun j ↦ hopen j.1 j.2.1) fun j ↦ hdense j.1 j.2.1
  obtain ⟨χ, hχ, hχW⟩ := hdenseAll.inter_nhds_nonempty hW
  refine ⟨χ, hχW, fun i S hS ↦ ?_⟩
  by_contra hS0
  have h1 : θ i χ ∈ F i := by
    refine ⟨S, hS0, fun h v ↦ ?_⟩
    have h2 := hS h v
    rw [twistUnitary_op, twistUnitary_op, map_smul] at h2
    rw [hθ, mul_comm, Circle.coe_mul, mul_smul, h2, smul_smul, Circle.coe_inv,
      inv_mul_cancel₀ (Circle.coe_ne_zero _), one_smul]
    rfl
  exact mem_iInter.mp hχ ⟨i, ⟨_, h1⟩⟩ rfl

end Papers.PedersenFellMooreRanks
