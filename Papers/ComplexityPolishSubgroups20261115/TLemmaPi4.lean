module

public import Papers.ComplexityPolishSubgroups20261115.TPropPi3Local
public import Papers.ComplexityPolishSubgroups20261115.TTheoremCharacterizeSolecki
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiIntermediateSubgroups
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Relativize
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Pointclasses

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open BorelHierarchy Set Filter Topology

/-- Lemma 6.3. The identity neighborhoods are literal traces on the subgroup of
ambient second multiplicative class sets. -/
-- @node: lem:lemma-pi4
lemma lemma_pi4 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] (H : PolishSubgroup G) (hH : IsPi G 4 (H.subgroup : Set G)) :
    ∃ V : ℕ → Set H.subgroup, (@nhds H.subgroup H.topology 1).HasBasis (fun _ ↦ True) V ∧
      ∀ n, ∃ A : Set G, IsPi G 2 A ∧ (fun x : H.subgroup ↦ (x : G)) ⁻¹' A = V n := by
  let zero := CountableOrdinal.zero
  let one := zero.succ
  let B := soleckiStage H one
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : TopologicalSpace B.subgroup := B.topology
  let _ : IsTopologicalGroup B.subgroup := B.topologicalGroup
  let _ : PolishSpace B.subgroup := B.polish
  have hHB : H.subgroup ≤ B.subgroup := soleckiStage_contains H one
  let Q := H.inIntermediate B hHB
  let _ : TopologicalSpace Q.subgroup := Q.topology
  have hStage : (soleckiStage H one.succ).subgroup = H.subgroup := by
    apply le_antisymm _ (soleckiStage_contains H one.succ)
    apply (theorem_characterize_solecki H one.succ).2.2
    refine ⟨le_rfl, ?_⟩
    have hIndex : (1 + one.succ.val + 1 : Ordinal) = 4 := by
      change (1 + ((0 + 1) + 1) + 1 : Ordinal) = 4
      norm_num
    rwa [hIndex]
  have hFirstMap := soleckiStage_succ_subgroup_eq_firstInIntermediate H one hHB
  change (soleckiStage H one.succ).subgroup =
      (soleckiFirstPolishSubgroup Q).subgroup.map B.subgroup.subtype at hFirstMap
  have hQMap : Q.subgroup.map B.subgroup.subtype = H.subgroup := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (H.mem_inIntermediate B hHB y).mp hy
    · intro hx
      let y : B.subgroup := ⟨x, hHB hx⟩
      exact ⟨y, (H.mem_inIntermediate B hHB y).mpr hx, rfl⟩
  have hFirst : (soleckiFirstPolishSubgroup Q).subgroup = Q.subgroup := by
    apply Subgroup.map_injective (f := B.subgroup.subtype) Subtype.val_injective
    exact hFirstMap.symm.trans (hStage.trans hQMap.symm)
  have hQ : IsPi B.subgroup 3 (Q.subgroup : Set B.subgroup) := by
    rw [← hFirst]
    exact soleckiFirstPolishSubgroup_isPi3 Q
  obtain ⟨W, hW⟩ := exists_regularLocalBasis_of_isPi_three Q hQ
  let e : H.subgroup ≃ₜ Q.subgroup := H.intermediateHomeomorph B hHB
  have heVal (x : H.subgroup) : ((e x : Q.subgroup) : B.subgroup) = PolishSubgroup.inclusion hHB x :=
    H.coe_intermediateHomeomorph B hHB x
  have heOne : e 1 = 1 := by
    apply Subtype.ext
    rw [heVal]
    rfl
  refine ⟨fun n ↦ e ⁻¹' W n, ?_, ?_⟩
  · have hBasis := hW.1.comap e
    rw [← heOne, ← e.nhds_eq_comap] at hBasis
    exact hBasis
  · intro n
    let C := localClosure Q (W n)
    have hC : IsPi B.subgroup (1 + zero.val) C := by
      change IsPi B.subgroup (1 + 0) C
      rw [add_zero]
      exact (isPi_one_iff B.subgroup).mpr isClosed_closure
    obtain ⟨A, hA, hTrace⟩ := (unrelativize H one zero).2 C hC
    have hTrace' : B.subgroup.subtype ⁻¹' A = C := hTrace
    refine ⟨A, ?_, ?_⟩
    · have hIndex : (1 + one.val + zero.val : Ordinal) = 2 := by
        change (1 + (0 + 1) + 0 : Ordinal) = 2
        norm_num
      simpa only [hIndex] using hA
    · ext x
      change (x : G) ∈ A ↔ e x ∈ W n
      have hxTrace : (x : G) ∈ A ↔ ((e x : Q.subgroup) : B.subgroup) ∈ C := by
        rw [← hTrace', heVal]
        rfl
      rw [hxTrace]
      constructor
      · intro hx
        have hxW : ((e x : Q.subgroup) : B.subgroup) ∈
            (fun y : Q.subgroup ↦ (y : B.subgroup)) '' W n := by
          rw [hW.2 n]
          exact ⟨hx, (e x).property⟩
        obtain ⟨y, hy, he⟩ := hxW
        rwa [Subtype.val_injective he] at hy
      · intro hx
        exact subset_closure ⟨e x, hx, rfl⟩

end Papers.ComplexityPolishSubgroups20261115
