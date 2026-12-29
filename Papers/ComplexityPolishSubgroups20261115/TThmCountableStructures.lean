module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureRealizationAll
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactFractionalIndices
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchAdditiveCollapse
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRelativeStabilization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiExactAmbientPointclass
public import Papers.ComplexityPolishSubgroups20261115.Literature.CountableStructurePublishedInputs
public import Papers.ComplexityPolishSubgroups20261115.TTheoremCharacterizeSolecki

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace Order BorelHierarchy FractionalOrdinal CountableStructures CosetComplexity
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

private theorem zero_or_isSuccLimit_of_not_successor (a : Ordinal.{0})
    (h : ¬ ∃ b : Ordinal.{0}, a = b + 1) : a = 0 ∨ IsSuccLimit a := by
  revert h
  induction a using Ordinal.limitRecOn with
  | zero => exact fun _ ↦ Or.inl rfl
  | add_one b _ => exact fun hn ↦ (hn ⟨b, rfl⟩).elim
  | limit l hl _ => exact fun _ ↦ Or.inr hl

/-- The local additive collapse of a Polish subgroup: in each of its Solecki stages, additive class
three implies additive class two. -/
def StageAdditiveCollapse (N : PolishSubgroup G) : Prop :=
  ∀ a : CountableOrdinal, let K := soleckiStage N a
    @IsSigma K.subgroup K.topology 3 (soleckiSourceSlice N a : Set K.subgroup) →
      @IsSigma K.subgroup K.topology 2 (soleckiSourceSlice N a : Set K.subgroup)

/-- A non-Archimedean Polish subgroup has the local additive collapse. -/
theorem stageAdditiveCollapse_of_nonarchimedean (N : PolishSubgroup G)
    (hNA : @NonarchimedeanGroup N.subgroup _ N.topology) : StageAdditiveCollapse N := by
  intro a K hThree
  have hNK : N.subgroup ≤ K.subgroup := soleckiStage_contains N a
  have hEq : ((PolishSubgroup.inclusion hNK).range : Set K.subgroup) =
      (soleckiSourceSlice N a : Set K.subgroup) :=
    Set.ext (mem_inclusion_range_iff hNK)
  have h := relative_isSigma_two_of_nonarchimedean hNK hNA (hEq ▸ hThree)
  rwa [hEq] at h

/-- A Polish subgroup with coset relation classifiable by countable structures has the local
additive collapse. -/
theorem stageAdditiveCollapse_of_classifiable (N : PolishSubgroup G)
    (hClass : @CountableStructuresClassifiability G (borel G)
      (fun x y ↦ (x, y) ∈ relation N.subgroup)) :
    StageAdditiveCollapse N := by
  intro a K hThree
  have hNK : N.subgroup ≤ K.subgroup := soleckiStage_contains N a
  have hEq : ((PolishSubgroup.inclusion hNK).range : Set K.subgroup) =
      (soleckiSourceSlice N a : Set K.subgroup) :=
    Set.ext (mem_inclusion_range_iff hNK)
  have h := (relativeCountableStructureCollapse hNK hClass (hEq ▸ hThree)).1
  rwa [hEq] at h

private theorem not_least_lower_of_collapse (N : PolishSubgroup G)
    (hCollapse : StageAdditiveCollapse N)
    (σ : CountableOrdinal) (hσ : ∃ b : Ordinal.{0}, σ.val = b + 1) :
    cosetBorelIndex N ≠ lower σ hσ := by
  intro hIndex
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  have hLeast := borelIndex_isLeast G (N.subgroup : Set G) N.borel_carrier
  change IsLeast {ξ | Cumulative G ξ (N.subgroup : Set G)} (cosetBorelIndex N) at hLeast
  rw [hIndex] at hLeast
  obtain ⟨hSigma, hNotPi⟩ := sigma_not_pi_of_isLeast_lower G σ hσ _ hLeast
  obtain ⟨b, hb⟩ := hσ
  let a : CountableOrdinal := ⟨b, ((lt_add_one b).trans_eq hb.symm).trans σ.property⟩
  have hSucc : a.succ = σ := Subtype.ext hb.symm
  let two := CountableOrdinal.one.succ
  have hTwo : two.val = 2 := one_add_one_eq_two
  have hRank : 1 + σ.val + 1 = 1 + a.val + two.val := by
    rw [← hSucc, CountableOrdinal.succ_val, hTwo]
    simp only [add_assoc, one_add_one_eq_two]
  rw [hRank] at hSigma
  have hThree := (corollary_relativize N a two N.subgroup le_rfl N.borel_carrier).1 hSigma
  have hSmall := hCollapse a
    (by simpa only [hTwo, show (1 : Ordinal.{0}) + 2 = 3 by norm_num,
      soleckiSourceSlice, Subgroup.coe_comap] using hThree)
  let K := soleckiStage N a
  let _ : TopologicalSpace K.subgroup := K.topology
  have hStageEq : soleckiStage N a.succ = N := by
    apply soleckiStage_succ_eq_of_relative_isPi_three N a
    change @IsPi K.subgroup K.topology 3 (K.subgroup.subtype ⁻¹' (N.subgroup : Set G))
    simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num,
      soleckiSourceSlice, Subgroup.coe_comap] using
      hSmall.to_pi_succ (show (0 : Ordinal.{0}) < 2 by norm_num)
  have hStagePi := (theorem_characterize_solecki N a.succ).2.1.2
  rw [hStageEq] at hStagePi
  exact hNotPi (hSucc ▸ hStagePi)

private theorem not_least_upper_of_collapse (N : PolishSubgroup G)
    (hCollapse : StageAdditiveCollapse N) (a : CountableOrdinal) :
    cosetBorelIndex N ≠ upper a := by
  intro hIndex
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  have hDelta : IsDeltaIndex (cosetBorelIndex N) := borelIndex_isDeltaIndex G _ N.borel_carrier
  have hNoSucc : ¬ ∃ b : Ordinal.{0}, a.val = b + 1 := by
    intro h
    apply hDelta
    rw [hIndex]
    exact ⟨rfl, h⟩
  have hLeast := borelIndex_isLeast G (N.subgroup : Set G) N.borel_carrier
  change IsLeast {ξ | Cumulative G ξ (N.subgroup : Set G)} (cosetBorelIndex N) at hLeast
  rw [hIndex] at hLeast
  have hDiff : IsDifferencePi G (1 + a.val + 1) (N.subgroup : Set G) :=
    (cumulative_upper G a _).mp hLeast.1
  have hRel := (corollary_relativize N a CountableOrdinal.one N.subgroup le_rfl N.borel_carrier).2.2 hDiff
  let K := soleckiStage N a
  let _ : TopologicalSpace K.subgroup := K.topology
  let _ : PolishSpace K.subgroup := K.polish
  let _ : PseudoMetricSpace K.subgroup := pseudoMetrizableSpacePseudoMetric _
  have hTwo : IsDifferencePi K.subgroup 2 (soleckiSourceSlice N a : Set K.subgroup) := by
    simpa only [CountableOrdinal.one, one_add_one_eq_two, soleckiSourceSlice,
      Subgroup.coe_comap] using hRel
  have hThree := hTwo.to_sigma_succ (show (0 : Ordinal.{0}) < 2 by norm_num)
  have hSmall := hCollapse a
    (by simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using hThree)
  have hBound := (unrelativize_subgroup N a (soleckiSourceSlice N a)).2.2
    (zero_or_isSuccLimit_of_not_successor a.val hNoSucc) hSmall
  rw [soleckiSourceSlice_image N a] at hBound
  exact (not_le_of_gt (half_lt_upper a))
    (hLeast.2 ((cumulative_half_of_not_successor G a hNoSucc _).mpr hBound))

/-- The local additive collapse excludes both exceptional epsilon indices. -/
theorem only_whole_and_half_of_collapse (N : PolishSubgroup G)
    (hCollapse : StageAdditiveCollapse N) :
    ∃ a : CountableOrdinal, cosetBorelIndex N = whole a ∨ cosetBorelIndex N = half a := by
  let ξ := cosetBorelIndex N
  have hTag := fin4_eq_cases (tag ξ)
  rcases hTag with h0 | h1 | h2 | h3
  · exact ⟨base ξ, Or.inl (eq_whole_of_tag_zero h0)⟩
  · exact (not_least_lower_of_collapse N hCollapse (base ξ) (ξ.property h1)
      (eq_lower_of_tag_one h1)).elim
  · exact ⟨base ξ, Or.inr (eq_half_of_tag_two h2)⟩
  · exact (not_least_upper_of_collapse N hCollapse (base ξ) (eq_upper_of_tag_three h3)).elim

/-- For a coset relation classifiable by countable structures, the local
relative collapse excludes both exceptional epsilon indices. -/
theorem countableStructures_only_whole_and_half (N : PolishSubgroup G)
    (hClass : @CountableStructuresClassifiability G (borel G)
      (fun x y ↦ (x, y) ∈ relation N.subgroup)) :
    ∃ a : CountableOrdinal, cosetBorelIndex N = whole a ∨ cosetBorelIndex N = half a :=
  only_whole_and_half_of_collapse N (stageAdditiveCollapse_of_classifiable N hClass)

/-- The upper list, its integer-power realization, and the equivalent relative
collapse conclusions of Theorem 7.7. The realization is independent of the
ambient classifiability hypothesis. -/
-- @node: thm:thm-countable-structures
theorem thm_countable_structures (N : PolishSubgroup G) :
    (∀ ξ : FractionalOrdinal, (∃ a : CountableOrdinal, ξ = whole a ∨ ξ = half a) →
      ∃ M : PolishSubgroup (ℕ → Multiplicative ℤ),
        ¬ IsOpen (M.subgroup : Set (ℕ → Multiplicative ℤ)) ∧
        @NonarchimedeanGroup M.subgroup _ M.topology ∧ cosetBorelIndex M = ξ ∧
        @CountableStructuresClassifiability (ℕ → Multiplicative ℤ) (borel _)
          (fun x y ↦ (x, y) ∈ relation M.subgroup)) ∧
    (¬ IsOpen (N.subgroup : Set G) →
      @CountableStructuresClassifiability G (borel G)
        (fun x y ↦ (x, y) ∈ relation N.subgroup) →
      (∃ a : CountableOrdinal, cosetBorelIndex N = whole a ∨ cosetBorelIndex N = half a) ∧
      ∀ (K : PolishSubgroup G) (hNK : N.subgroup ≤ K.subgroup),
        @IsSigma K.subgroup K.topology 3 ((PolishSubgroup.inclusion hNK).range : Set K.subgroup) →
        @IsSigma K.subgroup K.topology 2 ((PolishSubgroup.inclusion hNK).range : Set K.subgroup) ∧
          intrinsicCosetBorelIndex hNK ≤ half CountableOrdinal.zero) := by
  refine ⟨CountableStructures.Realization.exists_classified_intPower_at_halfScale, ?_⟩
  intro _ hClass
  exact ⟨countableStructures_only_whole_and_half N hClass,
    fun _ hNK hSigma ↦ relativeCountableStructureCollapse hNK hClass hSigma⟩

end Papers.ComplexityPolishSubgroups20261115
