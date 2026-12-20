module

public import Papers.ComplexityPolishSubgroups20261115.TPropLocal
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LocalVaughtRegularization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceSoleckiSuccessorCriterion
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OrbitPointclassRestriction

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open BorelHierarchy Set Filter Topology TopologicalSpace Order
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Every member of the basis is recovered by taking its ambient closure and then its
trace on the original subgroup. The members themselves need not be open. -/
def IsRegularLocalBasis (H : PolishSubgroup G) (V : ℕ → Set H.subgroup) : Prop :=
  (@nhds H.subgroup H.topology 1).HasBasis (fun _ ↦ True) V ∧
  ∀ n, (fun x : H.subgroup ↦ (x : G)) '' V n = localClosure H (V n) ∩ (H.subgroup : Set G)

/-- The first-stage description supplies these real ambient closed traces when the
source is itself multiplicative of level three. -/
theorem exists_regularLocalBasis_of_isPi_three (H : PolishSubgroup G)
    (hH : IsPi G 3 (H.subgroup : Set G)) :
    ∃ V : ℕ → Set H.subgroup, IsRegularLocalBasis H V := by
  classical
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : PolishSpace H.subgroup := H.polish
  have hEq : soleckiFirstPolishSubgroup H = H :=
    PolishSubgroup.eq_of_subgroup_eq _ _
      (le_antisymm (soleckiFirstPolishSubgroup_le_of_isPi_three H H.subgroup le_rfl hH)
        (soleckiFirstPolishSubgroup_contains H))
  let i : H.subgroup → G := fun x ↦ (x : G)
  have hBasis : (𝓝 (1 : H.subgroup)).HasBasis
      (fun W : Set H.subgroup ↦ IsOpen W ∧ (1 : H.subgroup) ∈ W)
      (fun W ↦ i ⁻¹' localClosure H W) := by
    have h := soleckiFirstPolishSubgroup_hasBasis H 1
    dsimp only at h
    rw [hEq] at h
    simpa only [i, Set.preimage, localClosure, Solecki.translatedAmbientClosure, Subgroup.coe_one,
      mul_one] using h
  obtain ⟨S, hS⟩ := Filter.exists_antitone_basis (𝓝 (1 : H.subgroup))
  choose W hW hSub using fun n ↦ hBasis.mem_iff.mp (hS.toHasBasis.mem_of_mem (i := n) trivial)
  let V (n : ℕ) : Set H.subgroup := i ⁻¹' localClosure H (W n)
  refine ⟨V, ⟨fun T ↦ ?_⟩, fun n ↦ ?_⟩
  · constructor
    · intro hT
      obtain ⟨n, -, hn⟩ := hS.toHasBasis.mem_iff.mp hT
      exact ⟨n, trivial, (hSub n).trans hn⟩
    · rintro ⟨n, -, hn⟩
      exact Filter.mem_of_superset (hBasis.mem_of_mem (hW n)) hn
  · have hImage : i '' V n = localClosure H (W n) ∩ (H.subgroup : Set G) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, y.property⟩
      · rintro ⟨hxK, hxH⟩
        exact ⟨⟨x, hxH⟩, hxK, rfl⟩
    change i '' V n = closure (i '' V n) ∩ (H.subgroup : Set G)
    have hCl : closure (i '' V n) = localClosure H (W n) := by
      apply le_antisymm
      · exact closure_minimal (hImage ▸ inter_subset_left) isClosed_closure
      · exact closure_mono (image_mono fun _ hy ↦ subset_closure ⟨_, hy, rfl⟩)
    rwa [hCl]

omit [Group G] [IsTopologicalGroup G] in
private lemma isSigma_three_of_isDifferencePi_two {S : Set G}
    (hS : IsDifferencePi G 2 S) : IsSigma G 3 S := by
  obtain ⟨U, C, hU, hC, hEq⟩ := hS
  obtain ⟨F, hF, hCF⟩ := isSigma_two_iff_exists_closed.mp hC
  rw [hEq, Set.sdiff_eq, hCF, inter_iUnion]
  have hTwoThree : (2 : Ordinal) < 3 := by
    rw [← show (2 : Ordinal) + 1 = 3 by norm_num]
    rw [← Order.succ_eq_add_one]
    exact Order.lt_succ _
  exact IsSigma.lowerUnion (fun _ ↦ 2) (fun n ↦ U ∩ F n)
    (fun _ ↦ ⟨by norm_num, hTwoThree⟩) fun n ↦
      isPi_two_of_isGδ ((BorelHierarchy.isGδ_of_isPi_two hU).inter (hF n).isGδ)

/-- Proposition 6.2, including the basis existence, the equivalence for every regular
basis, and the last statement in the manuscript about the ambient intersection. -/
-- @node: prop:prop-pi3-local
lemma prop_pi3_local (H : PolishSubgroup G) (hH : IsPi G 3 (H.subgroup : Set G)) :
    (∃ V : ℕ → Set H.subgroup, IsRegularLocalBasis H V) ∧
    (∀ V : ℕ → Set H.subgroup, IsRegularLocalBasis H V →
      List.TFAE [IsSigma G 3 (H.subgroup : Set G), IsDifferencePi G 2 (H.subgroup : Set G),
        ∃ n, IsPi G 2 ((fun x : H.subgroup ↦ (x : G)) '' V n)]) ∧
    (IsSigma G 3 (H.subgroup : Set G) → ∃ A B : Set G, IsSigma G 2 A ∧ IsPi G 2 B ∧
      (H.subgroup : Set G) = A ∩ B) := by
  classical
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : PolishSpace H.subgroup := H.polish
  let i : H.subgroup → G := fun x ↦ (x : G)
  have hVExists := exists_regularLocalBasis_of_isPi_three H hH
  have hLocal (V : ℕ → Set H.subgroup) (hV : IsRegularLocalBasis H V) :
      IsDifferencePi G 2 (H.subgroup : Set G) ↔ ∃ n, IsPi G 2 (i '' V n) := by
    obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense H.subgroup
    have hT := (prop_local H V D hV.1 hD hDense).2
    have hIff : IsDifferencePi G 2 (H.subgroup : Set G) ↔
        ∃ n, IsGδ (Subtype.val ⁻¹' (H.subgroup : Set G) : Set (localClosure H (V n))) :=
      hT.out 0 1
    rw [hIff]
    apply exists_congr
    intro n
    let K := localClosure H (V n)
    have hReg : i '' V n = K ∩ (H.subgroup : Set G) := hV.2 n
    constructor
    · intro hGδ
      obtain ⟨B, hB, hTrace⟩ := (isPi_two_of_isGδ hGδ).exists_ambient
      have hDecomp : i '' V n = K ∩ B := by
        rw [hReg]
        ext x
        constructor
        · rintro ⟨hxK, hxH⟩
          have hx : (⟨x, hxK⟩ : K) ∈ Subtype.val ⁻¹' (H.subgroup : Set G) := hxH
          rw [← hTrace] at hx
          exact ⟨hxK, hx⟩
        · rintro ⟨hxK, hxB⟩
          have hx : (⟨x, hxK⟩ : K) ∈ Subtype.val ⁻¹' B := hxB
          rw [hTrace] at hx
          exact ⟨hxK, hx⟩
      rw [hDecomp]
      exact isPi_two_of_isGδ ((isClosed_closure : IsClosed K).isGδ.inter
        (BorelHierarchy.isGδ_of_isPi_two hB))
    · intro hPi
      have hPre : (Subtype.val ⁻¹' (H.subgroup : Set G) : Set K) = Subtype.val ⁻¹' (i '' V n) := by
        rw [hReg]
        ext x
        exact ⟨fun hx ↦ ⟨x.property, hx⟩, And.right⟩
      rw [hPre]
      exact IsGδ.preimage continuous_subtype_val (BorelHierarchy.isGδ_of_isPi_two hPi)
  have hSigma (V : ℕ → Set H.subgroup) (hV : IsRegularLocalBasis H V)
      (hS : IsSigma G 3 (H.subgroup : Set G)) : ∃ n, IsPi G 2 (i '' V n) := by
    let _ : PseudoMetricSpace G := TopologicalSpace.pseudoMetrizableSpacePseudoMetric G
    obtain ⟨B, r, hr, hEq⟩ := IsSigma.exists_iUnion_lowerPi (by norm_num : (1 : Ordinal) < 3) hS
    have hB (n : ℕ) : IsGδ (B n) := by
      have hn : r n < (2 : Ordinal) + 1 := by
        simpa only [show (2 : Ordinal) + 1 = 3 by norm_num] using (hr n).2.1
      exact BorelHierarchy.isGδ_of_isPi_two ((hr n).2.2.mono (hr n).1 (lt_add_one_iff.mp hn))
    obtain ⟨A, hA, hAH, hN⟩ := exists_isGδ_intrinsic_identity_nhds_of_cover H B hB hEq
    obtain ⟨n, -, hn⟩ := hV.1.mem_iff.mp hN
    have hClaim : i '' V n = localClosure H (V n) ∩ A := by
      rw [hV.2 n]
      refine subset_antisymm ?_ (inter_subset_inter Subset.rfl hAH)
      intro x hx
      have hxV : x ∈ i '' V n := by rw [hV.2 n]; exact hx
      obtain ⟨y, hy, rfl⟩ := hxV
      exact ⟨hx.1, hn hy⟩
    refine ⟨n, ?_⟩
    rw [hClaim]
    exact isPi_two_of_isGδ (isClosed_closure.isGδ.inter hA)
  refine ⟨hVExists, ?_, ?_⟩
  · intro V hV
    tfae_have 1 → 3 := hSigma V hV
    tfae_have 2 ↔ 3 := hLocal V hV
    tfae_have 2 → 1 := isSigma_three_of_isDifferencePi_two
    tfae_finish
  · intro hS
    obtain ⟨V, hV⟩ := hVExists
    obtain ⟨B, C, hB, hC, hEq⟩ := (hLocal V hV).mpr (hSigma V hV hS)
    exact ⟨Cᶜ, B, hC, hB, by simpa only [Set.sdiff_eq, inter_comm] using hEq⟩

end Papers.ComplexityPolishSubgroups20261115
