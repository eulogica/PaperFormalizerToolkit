module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.ClosedCosetCover
public import Papers.ComplexityPolishSubgroups20261115.Foundations.GDeltaSubgroup
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitAction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitPointclasses
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Relativize
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic

/-!
# The additive collapse for non-Archimedean Polish groups

If the range of a continuous homomorphism from a non-Archimedean Polish group to a Polish group is
of additive class three, then it is of additive class two. This is the direct argument: a set of
multiplicative class two in the range is dense in the closure of the image of an open subgroup, and
a subgroup that contains a dense `G_δ` set is the whole group, so this closure lies in the range.
The range is therefore a countable union of cosets of a closed subgroup.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy
open scoped Pointwise

/-- A subgroup of a Baire topological group that contains a dense `G_δ` set is the whole group. -/
theorem subgroup_eq_top_of_subset_dense_isGδ {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BaireSpace G] (S : Subgroup G) {E : Set G} (hE : IsGδ E) (hd : Dense E)
    (hES : E ⊆ S) : S = ⊤ := by
  apply top_unique
  intro g _
  have hT : IsGδ ((fun x : G ↦ g * x) ⁻¹' E) :=
    IsGδ.preimage (continuous_const.mul continuous_id) hE
  obtain ⟨x, hx, hgx⟩ :=
    (Dense.inter_of_Gδ hE hT hd (hd.preimage (isOpenMap_mul_left g))).nonempty
  have h : (g * x) * x⁻¹ ∈ S := S.mul_mem (hES hgx) (S.inv_mem (hES hx))
  simpa only [mul_inv_cancel_right] using h

/-- The range of a continuous homomorphism of Polish groups is of additive class two if it contains
a closed set whose preimage is a neighbourhood of the identity. -/
theorem isSigma_two_range_of_isClosed_subset {N K : Type*} [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] [SeparableSpace N] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (φ : N →* K) {L : Set K} (hL : IsClosed L) (hLφ : L ⊆ φ.range)
    (h1 : φ ⁻¹' L ∈ 𝓝 (1 : N)) : IsSigma K 2 (φ.range : Set K) := by
  have hcos : (⋃ i : ℕ, (fun x : K ↦ (φ (denseSeq N i))⁻¹ * x) ⁻¹' L) = (φ.range : Set K) := by
    refine subset_antisymm (iUnion_subset fun i x hx ↦ ?_) ?_
    · have h1 := φ.range.mul_mem ⟨denseSeq N i, rfl⟩ (hLφ hx)
      rwa [mul_inv_cancel_left] at h1
    · rintro _ ⟨x, rfl⟩
      have hopen : IsOpen ((fun y : N ↦ y⁻¹ * x) ⁻¹' interior (φ ⁻¹' L)) :=
        isOpen_interior.preimage (continuous_inv.mul continuous_const)
      obtain ⟨i, hi⟩ := (denseRange_denseSeq N).exists_mem_open hopen
        ⟨x, by
          change x⁻¹ * x ∈ interior (φ ⁻¹' L)
          rw [inv_mul_cancel]
          exact mem_interior_iff_mem_nhds.mpr h1⟩
      refine mem_iUnion.mpr ⟨i, ?_⟩
      have h2 : (denseSeq N i)⁻¹ * x ∈ φ ⁻¹' L := interior_subset (s := φ ⁻¹' L) hi
      change (φ (denseSeq N i))⁻¹ * φ x ∈ L
      rw [← map_inv, ← map_mul]
      exact h2
  rw [← hcos]
  exact isSigma_two_iUnion_of_isClosed _ fun i ↦
    hL.preimage (continuous_const.mul continuous_id)

/-- The range of a continuous homomorphism from a non-Archimedean Polish group is of additive class
two if it is of additive class three. -/
theorem isSigma_two_range_of_isSigma_three {N K : Type*} [Group N] [TopologicalSpace N]
    [NonarchimedeanGroup N] [PolishSpace N] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [PolishSpace K] (φ : N →* K) (hφ : Continuous φ) (h : IsSigma K 3 (φ.range : Set K)) :
    IsSigma K 2 (φ.range : Set K) := by
  let : PseudoMetricSpace K := pseudoMetrizableSpacePseudoMetric K
  obtain ⟨D, r, hr, hD⟩ := h.exists_iUnion_lowerPi (by norm_num : (1 : Ordinal.{0}) < 3)
  have hDG (j : ℕ) : IsGδ (D j) := by
    have hj : r j < (2 : Ordinal.{0}) + 1 := by
      simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using (hr j).2.1
    exact isGδ_of_isPi_two ((hr j).2.2.mono (hr j).1 (Order.lt_add_one_iff.mp hj))
  have hcover : ⋃ j, closure (φ ⁻¹' D j) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    have hx : φ x ∈ (φ.range : Set K) := ⟨x, rfl⟩
    rw [hD] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨j, subset_closure hj⟩
  obtain ⟨j, a, ha⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_closure) hcover
  have hnhd : (fun x : N ↦ a * x) ⁻¹' interior (closure (φ ⁻¹' D j)) ∈ 𝓝 (1 : N) :=
    (isOpen_interior.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using ha)
  obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean _ hnhd
  let C : Subgroup K := (V.toSubgroup.map φ).topologicalClosure
  have : PolishSpace C := (Subgroup.isClosed_topologicalClosure _).polishSpace
  let E : Set C := {x | φ a * x.val ∈ D j}
  have hEG : IsGδ E :=
    IsGδ.preimage (f := fun x : C ↦ φ a * x.val) (continuous_const.mul continuous_subtype_val)
      (hDG j)
  have hED : Dense E := by
    apply IsInducing.subtypeVal.dense_iff.2
    intro x
    refine closure_minimal ?_ isClosed_closure x.property
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_closure_iff_nhds]
    intro U hU
    have h1 : a * v ∈ closure (φ ⁻¹' D j) := interior_subset (hV hv)
    have hO : (fun y : N ↦ a⁻¹ * y) ⁻¹' ((V : Set N) ∩ φ ⁻¹' interior U) ∈ 𝓝 (a * v) := by
      refine ((V.isOpen.inter (isOpen_interior.preimage hφ)).preimage
        (continuous_const.mul continuous_id)).mem_nhds ?_
      change a⁻¹ * (a * v) ∈ (V : Set N) ∩ φ ⁻¹' interior U
      rw [inv_mul_cancel_left]
      exact ⟨hv, mem_interior_iff_mem_nhds.mpr hU⟩
    obtain ⟨y, hy, hyD⟩ := mem_closure_iff_nhds.mp h1 _ hO
    have hyC : φ (a⁻¹ * y) ∈ C := Subgroup.le_topologicalClosure _ ⟨a⁻¹ * y, hy.1, rfl⟩
    refine ⟨φ (a⁻¹ * y), interior_subset hy.2, ⟨φ (a⁻¹ * y), hyC⟩, ?_, rfl⟩
    change φ a * φ (a⁻¹ * y) ∈ D j
    rwa [← map_mul, mul_inv_cancel_left]
  have htop : φ.range.comap C.subtype = ⊤ := by
    refine subgroup_eq_top_of_subset_dense_isGδ _ hEG hED fun x hx ↦ ?_
    have h1 : φ a * x.val ∈ (φ.range : Set K) := hD ▸ mem_iUnion.mpr ⟨j, hx⟩
    have h2 := φ.range.mul_mem (φ.range.inv_mem ⟨a, rfl⟩) h1
    change x.val ∈ φ.range
    rwa [inv_mul_cancel_left] at h2
  have hC : C ≤ φ.range := fun x hx ↦ by
    have h1 : (⟨x, hx⟩ : C) ∈ φ.range.comap C.subtype := htop ▸ Subgroup.mem_top _
    exact h1
  exact isSigma_two_range_of_isClosed_subset φ (Subgroup.isClosed_topologicalClosure _) hC
    (Filter.mem_of_superset V.mem_nhds_one fun v hv ↦
      Subgroup.le_topologicalClosure _ ⟨v, hv, rfl⟩)

/-- The relative form for two Polish subgroups, the smaller one non-Archimedean. -/
theorem relative_isSigma_two_of_nonarchimedean {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] {N K : PolishSubgroup G} (hNK : N.subgroup ≤ K.subgroup)
    (hNA : @NonarchimedeanGroup N.subgroup _ N.topology)
    (hN : @IsSigma K.subgroup K.topology 3
      ((PolishSubgroup.inclusion hNK).range : Set K.subgroup)) :
    @IsSigma K.subgroup K.topology 2 ((PolishSubgroup.inclusion hNK).range : Set K.subgroup) := by
  let _ : TopologicalSpace N.subgroup := N.topology
  let _ : TopologicalSpace K.subgroup := K.topology
  have : PolishSpace N.subgroup := N.polish
  have : PolishSpace K.subgroup := K.polish
  have : IsTopologicalGroup K.subgroup := K.topologicalGroup
  exact isSigma_two_range_of_isSigma_three (PolishSubgroup.inclusion hNK)
    (PolishSubgroup.continuous_subgroup_inclusion hNK) hN

end Papers.ComplexityPolishSubgroups20261115

#print axioms Papers.ComplexityPolishSubgroups20261115.relative_isSigma_two_of_nonarchimedean
