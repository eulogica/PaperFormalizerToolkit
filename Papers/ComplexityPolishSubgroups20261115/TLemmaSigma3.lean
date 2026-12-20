module

public import Papers.ComplexityPolishSubgroups20261115.TLemmaPi4
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBounds
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiClosedTransform

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open BorelHierarchy Set Filter Topology TopologicalSpace VaughtTransforms
open scoped Ordinal

/-- Lemma 6.4. The relative first-stage identity, the increasing closed cover, and
the actual Vaught transforms forming a basis of intrinsic identity neighborhoods. -/
-- @node: lem:lemma-sigma3
lemma lemma_sigma3 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] (H : PolishSubgroup G) (hH : IsSigma G 3 (H.subgroup : Set G)) :
    let one := CountableOrdinal.zero.succ
    let B := soleckiStage H one
    let _ : TopologicalSpace B.subgroup := B.topology
    let _ : IsTopologicalGroup B.subgroup := B.topologicalGroup
    let _ : PolishSpace B.subgroup := B.polish
    let _ : TopologicalSpace H.subgroup := H.topology
    let _ : MulAction H.subgroup G := H.intrinsicLeftAction
    let Q := H.inIntermediate B (soleckiStage_contains H one)
    soleckiFirstPolishSubgroup Q = Q ∧
      (∃ F : ℕ → Set G, Monotone F ∧ (⋃ n, F n) = (H.subgroup : Set G) ∧
        ∀ n, IsPi G 2 (F n) ∧ IsClosed (B.subgroup.subtype ⁻¹' F n)) ∧
      (∃ (W : ℕ → Set H.subgroup) (V : ℕ → Set G),
        (∀ n, IsOpen (W n) ∧ (1 : H.subgroup) ∈ W n ∧ IsPi G 2 (V n) ∧
          V n ⊆ (H.subgroup : Set G) ∧ H.subgroup.subtype ⁻¹' V n ∈ 𝓝 (1 : H.subgroup)) ∧
        (𝓝 (1 : H.subgroup)).HasBasis (fun _ ↦ True)
          (fun n ↦ H.subgroup.subtype ⁻¹' star (W n) (V n))) := by
  classical
  let zero := CountableOrdinal.zero
  let one := zero.succ
  let two := one.succ
  let B := soleckiStage H one
  let _ : TopologicalSpace B.subgroup := B.topology
  let _ : IsTopologicalGroup B.subgroup := B.topologicalGroup
  let _ : PolishSpace B.subgroup := B.polish
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let _ : PolishSpace H.subgroup := H.polish
  let _ : MulAction H.subgroup G := H.intrinsicLeftAction
  let _ : ContinuousSMul H.subgroup G := H.intrinsicLeftAction_continuous
  let _ : PseudoMetricSpace G := pseudoMetrizableSpacePseudoMetric G
  let hHB := soleckiStage_contains H one
  let Q := H.inIntermediate B hHB
  have hPi4 : IsPi G 4 (H.subgroup : Set G) := by
    simpa only [show (3 : Ordinal) + 1 = 4 by norm_num] using hH.to_pi_succ (by norm_num)
  have hTwo : two.val = 2 := by
    change (0 + 1) + 1 = (2 : Ordinal)
    norm_num
  have hIndex : (1 + one.val + zero.val : Ordinal) = 2 := by
    change 1 + (0 + 1) + 0 = (2 : Ordinal)
    norm_num
  have hStage : (soleckiStage H two).subgroup = H.subgroup := by
    apply le_antisymm _ (soleckiStage_contains H two)
    apply (theorem_characterize_solecki H two).2.2
    refine ⟨le_rfl, ?_⟩
    simpa only [hTwo, show (1 : Ordinal) + 2 + 1 = 4 by norm_num] using hPi4
  have hFirstMap := soleckiStage_succ_subgroup_eq_firstInIntermediate H one hHB
  change (soleckiStage H two).subgroup =
    (soleckiFirstPolishSubgroup Q).subgroup.map B.subgroup.subtype at hFirstMap
  have hQMap : Q.subgroup.map B.subgroup.subtype = H.subgroup := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (H.mem_inIntermediate B hHB y).mp hy
    · intro hx
      let y : B.subgroup := ⟨x, hHB hx⟩
      exact ⟨y, (H.mem_inIntermediate B hHB y).mpr hx, rfl⟩
  have hFirst : soleckiFirstPolishSubgroup Q = Q := by
    apply PolishSubgroup.eq_of_subgroup_eq
    apply Subgroup.map_injective (f := B.subgroup.subtype) Subtype.val_injective
    exact hFirstMap.symm.trans (hStage.trans hQMap.symm)
  obtain ⟨D, r, hr, hD⟩ := hH.exists_iUnion_lowerPi (by norm_num : (1 : Ordinal) < 3)
  have hDPi (j : ℕ) : IsPi G 2 (D j) := by
    have hj : r j < (2 : Ordinal) + 1 := by
      simpa only [show (2 : Ordinal) + 1 = 3 by norm_num] using (hr j).2.1
    exact (hr j).2.2.mono (hr j).1 (Order.lt_add_one_iff.mp hj)
  let I₀ := BasicWithin (univ : Set H.subgroup)
  let U (i : I₀) : Set H.subgroup := univ ∩ (i.1 : Set H.subgroup)
  let A (k : ℕ × I₀) : Set G := star (U k.2) (D k.1)
  have hU (i : I₀) : IsOpen (U i) := isOpen_univ.inter (isOpen_of_mem_countableBasis i.1.2)
  have hACover : (⋃ k, A k) = (H.subgroup : Set G) := by
    have hDelta : delta (univ : Set H.subgroup) (H.subgroup : Set G) = (H.subgroup : Set G) := by
      ext x
      have hFixed (g : H.subgroup) : g • x ∈ (H.subgroup : Set G) ↔ x ∈ (H.subgroup : Set G) := by
        change (g : G) * x ∈ H.subgroup ↔ x ∈ H.subgroup
        constructor
        · intro hx
          simpa only [inv_mul_cancel_left] using H.subgroup.mul_mem (H.subgroup.inv_mem g.property) hx
        · exact H.subgroup.mul_mem g.property
      change (¬ IsMeagre {g : H.subgroup | g ∈ univ ∧ g • x ∈ (H.subgroup : Set G)}) ↔
        x ∈ (H.subgroup : Set G)
      by_cases hx : x ∈ (H.subgroup : Set G)
      · simpa only [hFixed, hx, and_true, ofPred_mem_eq, iff_true] using
          not_isMeagre_of_isOpen (isOpen_univ : IsOpen (univ : Set H.subgroup)) univ_nonempty
      · simp [hFixed, hx, IsMeagre.empty]
    have hSections (j : ℕ) (x : G) : BaireMeasurableSet {g : H.subgroup | g • x ∈ D j} := by
      let _ : MeasurableSpace H.subgroup := borel H.subgroup
      let _ : BorelSpace H.subgroup := ⟨rfl⟩
      exact (IsGδ.preimage (continuous_id.smul continuous_const)
        (BorelHierarchy.isGδ_of_isPi_two (hDPi j))).measurableSet.baireMeasurableSet
    rw [iUnion_prod', ← hDelta, hD, delta_iUnion]
    exact iUnion_congr (fun j ↦
      (delta_eq_iUnion_star univ isOpen_univ (D j) (hSections j)).symm)
  have hAProps (k : ℕ × I₀) : IsPi G 2 (A k) ∧ IsClosed (B.subgroup.subtype ⁻¹' A k) := by
    constructor
    · have hPi : IsPi G two.val (D k.1) := hTwo ▸ hDPi k.1
      have hBound := isPi_star two (by rw [hTwo]; norm_num) (U k.2) (hU k.2) k.2.property (D k.1) hPi
      simpa only [hTwo] using hBound
    · have hPi : IsPi G (1 + one.val + zero.val) (D k.1) := hIndex ▸ hDPi k.1
      have hBound := ((relativize H one zero) (U k.2) (hU k.2)).2 (D k.1) hPi
      apply (isPi_one_iff B.subgroup).mp
      simpa only [show zero.val = 0 by rfl, add_zero] using hBound
  have hINonempty : Nonempty (ℕ × I₀) := by
    obtain ⟨U₀, hU₀, hxU₀, _⟩ :=
      (isBasis_countableBasis H.subgroup).exists_subset_of_mem_open
        (mem_univ (1 : H.subgroup)) isOpen_univ
    exact ⟨0, ⟨⟨U₀, hU₀⟩, ⟨1, trivial, hxU₀⟩⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × I₀)
  let F : ℕ → Set G := Nat.rec (A (e 0)) (fun n S ↦ S ∪ A (e (n + 1)))
  have hMono : Monotone F := monotone_nat_of_le_succ fun _ ↦ subset_union_left
  have hF (n : ℕ) : IsPi G 2 (F n) ∧ IsClosed (B.subgroup.subtype ⁻¹' F n) := by
    induction n with
    | zero => exact hAProps (e 0)
    | succ n hn =>
      obtain ⟨h₁, h₂⟩ := hAProps (e (n + 1))
      change IsPi G 2 (F n ∪ A (e (n + 1))) ∧ IsClosed (B.subgroup.subtype ⁻¹' (F n ∪ A (e (n + 1))))
      rw [preimage_union]
      exact ⟨isPi_two_of_isGδ ((BorelHierarchy.isGδ_of_isPi_two hn.1).union
        (BorelHierarchy.isGδ_of_isPi_two h₁)), hn.2.union h₂⟩
  have hFSub : ∀ n, F n ⊆ (H.subgroup : Set G) := by
    have hASub (k : ℕ × I₀) : A k ⊆ (H.subgroup : Set G) := hACover ▸ subset_iUnion A k
    intro n
    induction n with
    | zero => exact hASub (e 0)
    | succ n hn => exact union_subset hn (hASub (e (n + 1)))
  have hFCover : (⋃ n, F n) = (H.subgroup : Set G) := by
    refine subset_antisymm (iUnion_subset hFSub) ?_
    rw [← hACover, ← he.iUnion_comp A]
    apply iUnion_mono
    intro n
    cases n with
    | zero => exact subset_rfl
    | succ n => exact subset_union_right
  refine ⟨hFirst, ⟨F, hMono, hFCover, hF⟩, ?_⟩
  let F' (k : ℕ) : Set H.subgroup := H.subgroup.subtype ⁻¹' F k
  have hF'Closed (k : ℕ) : IsClosed (F' k) :=
    (hF k).2.preimage (PolishSubgroup.continuous_subgroup_inclusion hHB)
  have hF'Cover : ⋃ k, F' k = univ := by
    change (⋃ k, H.subgroup.subtype ⁻¹' F k) = univ
    rw [← preimage_iUnion, hFCover]
    exact eq_univ_of_forall Subtype.property
  obtain ⟨k, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hF'Closed hF'Cover
  let E : Set G := (fun x : G ↦ (a : G) * x) ⁻¹' F k
  have hEGδ : IsGδ E := IsGδ.preimage (continuous_const.mul continuous_id)
    (BorelHierarchy.isGδ_of_isPi_two (hF k).1)
  have hESub : E ⊆ (H.subgroup : Set G) := by
    intro x hx
    have hax := H.subgroup.mul_mem (H.subgroup.inv_mem a.property) (hFSub k hx)
    change x ∈ H.subgroup
    simpa only [inv_mul_cancel_left] using hax
  have hENhd : H.subgroup.subtype ⁻¹' E ∈ 𝓝 (1 : H.subgroup) := by
    have hOpen : IsOpen ((fun x : H.subgroup ↦ a * x) ⁻¹' interior (F' k)) :=
      isOpen_interior.preimage (continuous_const.mul continuous_id)
    refine Filter.mem_of_superset (hOpen.mem_nhds (by simpa using ha)) ?_
    intro x hx
    have hax : a * x ∈ interior (F' k) := hx
    have hax' : a * x ∈ F' k := interior_subset hax
    exact hax'
  obtain ⟨S, hS, hSV⟩ := lemma_pi4 H hPi4
  have hRefine (P : Set H.subgroup) (hP : P ∈ 𝓝 (1 : H.subgroup)) :
      ∃ (W : Set H.subgroup) (V : Set G),
        IsOpen W ∧ (1 : H.subgroup) ∈ W ∧ IsPi G 2 V ∧ V ⊆ (H.subgroup : Set G) ∧
        H.subgroup.subtype ⁻¹' V ∈ 𝓝 (1 : H.subgroup) ∧
        H.subgroup.subtype ⁻¹' star W V ∈ 𝓝 (1 : H.subgroup) ∧
        H.subgroup.subtype ⁻¹' star W V ⊆ P := by
    obtain ⟨O, hO, hOneO, hOO⟩ := exists_open_nhds_one_split hP
    let R := O ∩ (fun x : H.subgroup ↦ x⁻¹) ⁻¹' O
    have hR : IsOpen R := hO.inter (hO.preimage continuous_inv)
    have hOneR : (1 : H.subgroup) ∈ R := ⟨hOneO, by simpa using hOneO⟩
    obtain ⟨n, -, hn⟩ := hS.mem_iff.mp (inter_mem (hR.mem_nhds hOneR) hENhd)
    obtain ⟨C, hC, hCEq⟩ := hSV n
    change H.subgroup.subtype ⁻¹' C = S n at hCEq
    let V := C ∩ E
    have hVeq : H.subgroup.subtype ⁻¹' V = S n := by
      rw [preimage_inter, hCEq]
      exact inter_eq_left.mpr (hn.trans inter_subset_right)
    have hV : H.subgroup.subtype ⁻¹' V ∈ 𝓝 (1 : H.subgroup) :=
      hVeq ▸ hS.mem_of_mem (i := n) trivial
    obtain ⟨W₀, hW₀, hOneW₀, hWprod⟩ := exists_open_nhds_one_split hV
    let W := W₀ ∩ R
    have hW := hW₀.inter hR
    have hOneW : (1 : H.subgroup) ∈ W := ⟨hOneW₀, hOneR⟩
    refine ⟨W, V, hW, hOneW, isPi_two_of_isGδ ((BorelHierarchy.isGδ_of_isPi_two hC).inter hEGδ),
      inter_subset_right.trans hESub, hV, ?_, ?_⟩
    · refine Filter.mem_of_superset (hW.mem_nhds hOneW) ?_
      intro x hx
      change IsMeagre {g : H.subgroup | g ∈ W ∧ (g : G) * (x : G) ∉ V}
      have hEmpty : {g : H.subgroup | g ∈ W ∧ (g : G) * (x : G) ∉ V} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro g hg
        exact hg.2 (hWprod g hg.1.1 x hx.1)
      rw [hEmpty]
      exact IsMeagre.empty
    · intro x hx
      change IsMeagre {g : H.subgroup | g ∈ W ∧ (g : G) * (x : G) ∉ V} at hx
      have hHit : ∃ g ∈ W, (g : G) * (x : G) ∈ V := by
        by_contra! hEmpty
        apply not_isMeagre_of_isOpen hW ⟨1, hOneW⟩
        apply hx.mono
        intro g hg
        exact ⟨hg, hEmpty g hg⟩
      obtain ⟨g, hg, hgx⟩ := hHit
      have hgx' : g * x ∈ H.subgroup.subtype ⁻¹' V := hgx
      rw [hVeq] at hgx'
      have hgInv : g⁻¹ ∈ O := hg.2.2
      have hProd : g * x ∈ O := (hn hgx').1.1
      simpa only [inv_mul_cancel_left] using hOO g⁻¹ hgInv (g * x) hProd
  obtain ⟨P, hP⟩ := Filter.exists_antitone_basis (𝓝 (1 : H.subgroup))
  choose W V hW hOne hV hSub hVN hStarN hStarSub using
    fun n ↦ hRefine (P n) (hP.toHasBasis.mem_of_mem (i := n) trivial)
  refine ⟨W, V, fun n ↦ ⟨hW n, hOne n, hV n, hSub n, hVN n⟩, ⟨fun T ↦ ?_⟩⟩
  constructor
  · intro hT
    obtain ⟨n, -, hn⟩ := hP.toHasBasis.mem_iff.mp hT
    exact ⟨n, trivial, (hStarSub n).trans hn⟩
  · rintro ⟨n, -, hn⟩
    exact Filter.mem_of_superset (hStarN n) hn

end Papers.ComplexityPolishSubgroups20261115
