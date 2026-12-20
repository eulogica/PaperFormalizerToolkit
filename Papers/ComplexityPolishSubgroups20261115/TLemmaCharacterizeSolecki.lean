module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceSoleckiSuccessorCriterion

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology BorelHierarchy
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

private theorem sigmaTwo_superset_residual_of_closure_neighborhoods
    (N H : PolishSubgroup G) (hNH : N.subgroup ≤ H.subgroup)
    (hDense : @Dense H.subgroup H.topology (range (PolishSubgroup.inclusion hNH)))
    (hNhds : ∀ V : Set N.subgroup, @IsOpen N.subgroup N.topology V →
      (1 : N.subgroup) ∈ V →
      {x : H.subgroup | (x : G) ∈ Solecki.ambientClosure N V} ∈
        @nhds H.subgroup H.topology 1)
    {A : Set G} (hA : IsSigma G 2 A) (hNA : (N.subgroup : Set G) ⊆ A) :
    {x : H.subgroup | (x : G) ∈ A} ∈ @residual H.subgroup H.topology := by
  let _ : TopologicalSpace N.subgroup := N.topology
  let _ : IsTopologicalGroup N.subgroup := N.topologicalGroup
  let _ : PolishSpace N.subgroup := N.polish
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  obtain ⟨L, hL, hAeq⟩ := isSigma_two_iff_exists_closed.mp hA
  let K (i : ℕ) : Set N.subgroup := {x | (x : G) ∈ L i}
  have hClosedK (i : ℕ) : IsClosed (K i) :=
    (hL i).preimage N.continuous_inclusion
  have hCover : ⋃ i, K i = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : (x : G) ∈ A := hNA x.property
    rw [hAeq, mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hDK := dense_iUnion_interior_of_closed hClosedK hCover
  let E (i : ℕ) : Set H.subgroup := {x | (x : G) ∈ L i}
  let openPart : Set H.subgroup := ⋃ i, interior (E i)
  have hOpen : IsOpen openPart := isOpen_iUnion fun _ ↦ isOpen_interior
  have hD : Dense openPart := by
    apply dense_iff_inter_open.mpr
    intro U hU hUne
    let U' := (PolishSubgroup.inclusion hNH) ⁻¹' U
    have hU' : IsOpen U' := hU.preimage (PolishSubgroup.continuous_subgroup_inclusion hNH)
    have hU'ne : U'.Nonempty := by
      obtain ⟨_, hy, ⟨x, rfl⟩⟩ := hDense.inter_open_nonempty U hU hUne
      exact ⟨x, hy⟩
    obtain ⟨x, hxU, hxi⟩ := hDK.inter_open_nonempty U' hU' hU'ne
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxi
    let V : Set N.subgroup := (· * x) ⁻¹' interior (K i)
    have hV : IsOpen V := isOpen_interior.preimage (continuous_id.mul continuous_const)
    have hVone : (1 : N.subgroup) ∈ V := by
      change 1 * x ∈ interior (K i)
      simpa only [one_mul] using hi
    let y := PolishSubgroup.inclusion hNH x
    let C : Set H.subgroup := {z | (z : G) ∈ Solecki.ambientClosure N V}
    have hC : C ∈ 𝓝 (1 : H.subgroup) := hNhds V hV hVone
    have hMaps : MapsTo (fun z : G ↦ z * (x : G))
        ((fun z : N.subgroup ↦ (z : G)) '' V) (L i) := by
      rintro _ ⟨z, hz, rfl⟩
      have hzx : z * x ∈ K i := interior_subset (show z * x ∈ interior (K i) from hz)
      exact hzx
    have hClosure : MapsTo (fun z : G ↦ z * (x : G))
        (Solecki.ambientClosure N V) (L i) :=
      hMaps.closure_left (continuous_id.mul continuous_const) (hL i)
    have hPre : (fun z : H.subgroup ↦ z * y⁻¹) ⁻¹' C ∈ 𝓝 y := by
      have hc : Continuous (fun z : H.subgroup ↦ z * y⁻¹) := continuous_id.mul continuous_const
      apply hc.continuousAt
      change C ∈ 𝓝 (y * y⁻¹)
      simpa only [mul_inv_cancel] using hC
    have hE : E i ∈ 𝓝 y := by
      refine mem_of_superset hPre fun z hz ↦ ?_
      have hv := hClosure hz
      change ((z : G) * (y : G)⁻¹) * (x : G) ∈ L i at hv
      change (z : G) ∈ L i
      have hyx : (y : G) = (x : G) := rfl
      simpa only [hyx, inv_mul_cancel_right] using hv
    exact ⟨y, hxU, mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr hE⟩⟩
  apply mem_of_superset (residual_of_dense_open hOpen hD)
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hxE : x ∈ E i := interior_subset hi
  rw [mem_ofPred_eq, hAeq]
  exact mem_iUnion.mpr ⟨i, hxE⟩

/-- The full closure-neighborhood criterion from Lemma 4.2, including
comeagerness for every third multiplicative superset of the source. -/
-- @node: lem:lemma-characterize-solecki
lemma characterize_solecki (N H : PolishSubgroup G) (hNH : N.subgroup ≤ H.subgroup)
    (hDense : @Dense H.subgroup H.topology (range (PolishSubgroup.inclusion hNH)))
    (hNhds : ∀ V : Set N.subgroup, @IsOpen N.subgroup N.topology V →
      (1 : N.subgroup) ∈ V →
      {x : H.subgroup | (x : G) ∈ Solecki.ambientClosure N V} ∈
        @nhds H.subgroup H.topology 1) :
    (∀ A : Set G, IsPi G 3 A → (N.subgroup : Set G) ⊆ A →
      {x : H.subgroup | (x : G) ∈ A} ∈ @residual H.subgroup H.topology) ∧
    H.subgroup ≤ (soleckiFirstPolishSubgroup N).subgroup ∧
    (IsPi G 3 (H.subgroup : Set G) → H = soleckiFirstPolishSubgroup N) := by
  refine ⟨?_, le_soleckiFirstPolishSubgroup_of_closure_neighborhoods N H hNH hDense hNhds, ?_⟩
  · intro A hA hNA
    let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric G
    let _ : TopologicalSpace H.subgroup := H.topology
    have hOneThree : (1 : Ordinal.{0}) < 3 := by
      exact_mod_cast (show (1 : ℕ) < 3 by decide)
    have hAC : IsSigma G 3 Aᶜ := hA
    obtain ⟨L, q, hq, hEq⟩ := hAC.exists_iUnion_lowerPi hOneThree
    have hBig i : (N.subgroup : Set G) ⊆ (L i)ᶜ := by
      intro x hx hL
      have hxc : x ∈ Aᶜ := by rw [hEq]; exact mem_iUnion.mpr ⟨i, hL⟩
      exact hxc (hNA hx)
    have hSigma i : IsSigma G 2 (L i)ᶜ := by
      have hTwo : q i ≤ 2 := by
        by_contra hn
        have h3 : (2 : Ordinal.{0}) + 1 ≤ q i := Order.add_one_le_of_lt (lt_of_not_ge hn)
        have hThree : (3 : Ordinal.{0}) ≤ q i := by
          simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using h3
        exact (not_lt_of_ge hThree) (hq i).2.1
      exact (hq i).2.2.mono (hq i).1 hTwo
    have hAll i : {x : H.subgroup | (x : G) ∈ (L i)ᶜ} ∈ residual H.subgroup :=
      sigmaTwo_superset_residual_of_closure_neighborhoods N H hNH hDense hNhds (hSigma i) (hBig i)
    refine mem_of_superset (countable_iInter_mem.mpr hAll) fun x hx ↦ ?_
    change (x : G) ∈ A
    by_contra h
    have hxc : (x : G) ∈ Aᶜ := h
    rw [hEq, mem_iUnion] at hxc
    obtain ⟨i, hi⟩ := hxc
    exact (mem_iInter.mp hx i) hi
  · intro hH
    have h1 := le_soleckiFirstPolishSubgroup_of_closure_neighborhoods N H hNH hDense hNhds
    have h2 := soleckiFirstPolishSubgroup_le_of_isPi_three N H.subgroup hNH hH
    exact PolishSubgroup.eq_of_subgroup_eq H (soleckiFirstPolishSubgroup N) (le_antisymm h1 h2)

end Papers.ComplexityPolishSubgroups20261115
