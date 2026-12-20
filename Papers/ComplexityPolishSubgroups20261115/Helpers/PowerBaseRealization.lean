module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchSequence
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactFractionalIndices
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Pointclasses
public import Papers.ComplexityPolishSubgroups20261115.Foundations.GDeltaSubgroup
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRangeHomeomorph
public import Papers.ComplexityPolishSubgroups20261115.TTheoremPolishableComplexity

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology BorelHierarchy FractionalOrdinal CosetComplexity SequenceGroups
open scoped Ordinal

namespace PowerRealization

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The identity singleton in the natural-number power is never open for a nontrivial base. -/
theorem not_isOpen_bot_natPower [Nontrivial G] :
    ¬ IsOpen ((⊥ : Subgroup (ℕ → G)) : Set (ℕ → G)) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let pulse (n k : ℕ) : G := if k = n then g else 1
  have hLim : Tendsto pulse atTop (𝓝 (1 : ℕ → G)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_const_nhds.congr'
    refine eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩
    have hkn : k ≠ n := by omega
    simp [pulse, hkn]
  intro hOpen
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    (hLim.eventually (hOpen.mem_nhds (Subgroup.one_mem _)))
  have hEq : pulse n = (1 : ℕ → G) := Subgroup.mem_bot.mp (hn n le_rfl)
  exact hg (by simpa [pulse] using congrFun hEq n)

theorem nondiscrete_natPower [Nontrivial G] : ¬ DiscreteTopology (ℕ → G) := by
  intro h
  let _ : DiscreteTopology (ℕ → G) := h
  exact not_isOpen_bot_natPower (G := G) (isOpen_discrete _)

/-- The actual finitely supported sequences in the natural-number power. -/
def finiteSupportPower : Subgroup (ℕ → G) where
  carrier := {x | ∃ n : ℕ, ∀ k ≥ n, x k = 1}
  one_mem' := ⟨0, fun _ _ ↦ rfl⟩
  mul_mem' := by
    rintro x y ⟨m, hx⟩ ⟨n, hy⟩
    refine ⟨max m n, fun k hk ↦ ?_⟩
    change x k * y k = 1
    rw [hx k ((le_max_left m n).trans hk), hy k ((le_max_right m n).trans hk), mul_one]
  inv_mem' := by
    rintro x ⟨n, hx⟩
    refine ⟨n, fun k hk ↦ ?_⟩
    change (x k)⁻¹ = 1
    rw [hx k hk, inv_one]

private theorem finiteSupportPower_carrier :
    (finiteSupportPower (G := G) : Set (ℕ → G)) = ⋃ n : ℕ, {x | ∀ k ≥ n, x k = 1} := by
  ext x
  change (∃ n : ℕ, ∀ k ≥ n, x k = 1) ↔ x ∈ ⋃ n : ℕ, {x | ∀ k ≥ n, x k = 1}
  rw [mem_iUnion] <;> rfl

theorem countable_finiteSupportPower [Countable G] : Countable (finiteSupportPower (G := G)) := by
  change (finiteSupportPower (G := G) : Set (ℕ → G)).Countable
  rw [finiteSupportPower_carrier]
  apply countable_iUnion
  intro n
  let R : Set (ℕ → G) := {x | ∀ k ≥ n, x k = 1}
  let read : R → Fin n → G := fun x k ↦ x.val k
  have hInj : Function.Injective read := by
    intro x y h
    apply Subtype.ext
    funext k
    by_cases hk : k < n
    · exact congrFun h ⟨k, hk⟩
    · rw [x.property k (le_of_not_gt hk), y.property k (le_of_not_gt hk)]
  exact hInj.countable

theorem dense_finiteSupportPower : Dense (finiteSupportPower (G := G) : Set (ℕ → G)) := by
  intro x
  let truncate (n k : ℕ) : G := if k < n then x k else 1
  have hLim : Tendsto truncate atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_const_nhds.congr'
    refine eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩
    simp [truncate, (Nat.lt_succ_self k).trans_le hn]
  exact mem_closure_of_tendsto hLim (Eventually.of_forall fun n ↦
    ⟨n, fun k hk ↦ by simp [truncate, not_lt_of_ge hk]⟩)

theorem not_isClosed_finiteSupportPower [Nontrivial G] :
    ¬ IsClosed (finiteSupportPower (G := G) : Set (ℕ → G)) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  intro hc
  have hAll := hc.closure_eq.symm.trans (dense_finiteSupportPower (G := G)).closure_eq
  have hx : (fun _ : ℕ ↦ g) ∈ finiteSupportPower := by
    change (fun _ : ℕ ↦ g) ∈ (finiteSupportPower (G := G) : Set (ℕ → G))
    rw [hAll]
    trivial
  obtain ⟨n, hn⟩ := hx
  exact hg (hn n le_rfl)

theorem isSigma_two_finiteSupportPower [T2Space G] :
    IsSigma (ℕ → G) 2 (finiteSupportPower (G := G) : Set (ℕ → G)) := by
  refine isSigma_two_iff_exists_closed.mpr
    ⟨fun n ↦ {x | ∀ k ≥ n, x k = 1}, ?_, finiteSupportPower_carrier⟩
  intro n
  change IsClosed {x : ℕ → G | ∀ k ≥ n, x k = 1}
  have hEq : {x : ℕ → G | ∀ k ≥ n, x k = 1} =
      ⋂ k : {k : ℕ // n ≤ k}, {x | x k.val = 1} := by
    ext x
    exact ⟨fun hx ↦ mem_iInter.mpr fun k ↦ hx k.val k.property,
      fun hx k hk ↦ mem_iInter.mp hx ⟨k, hk⟩⟩
  rw [hEq]
  exact isClosed_iInter fun k ↦ isClosed_eq (continuous_apply k.val) continuous_const

variable [IsTopologicalGroup G] [PolishSpace G]

private noncomputable def discretePowerSubgroup (S : Subgroup (ℕ → G)) (hS : Countable S) :
    PolishSubgroup (ℕ → G) := by
  let _ : TopologicalSpace S := ⊥
  let _ : DiscreteTopology S := discreteTopology_bot _
  let _ : Countable S := hS
  let _ : PolishSpace S := inferInstance
  let _ : IsTopologicalGroup S := inferInstance
  exact PolishSubgroup.ofContinuousInjectiveHom S.subtype continuous_of_discreteTopology
    Subtype.val_injective

private theorem discretePowerSubgroup_carrier (S : Subgroup (ℕ → G)) (hS : Countable S) :
    ((discretePowerSubgroup S hS).subgroup : Set (ℕ → G)) = S := by
  change range (S.subtype : S → ℕ → G) = (S : Set (ℕ → G))
  exact Subtype.range_coe

private theorem discretePowerSubgroup_discrete (S : Subgroup (ℕ → G)) (hS : Countable S) :
    @DiscreteTopology (discretePowerSubgroup S hS).subgroup
      (discretePowerSubgroup S hS).topology := by
  let N := discretePowerSubgroup S hS
  let _ : TopologicalSpace S := ⊥
  let _ : DiscreteTopology S := discreteTopology_bot _
  let _ : Countable S := hS
  let _ : PolishSpace S := inferInstance
  let _ : IsTopologicalGroup S := inferInstance
  let _ : TopologicalSpace N.subgroup := N.topology
  let e : S ≃ₜ N.subgroup := PolishSubgroup.rangeHomeomorph S.subtype
    continuous_of_discreteTopology Subtype.val_injective
  exact e.symm.isEmbedding.discreteTopology

private theorem discretePowerSubgroup_properties (S : Subgroup (ℕ → G)) (hS : Countable S) :
    let N := discretePowerSubgroup S hS
    @NonarchimedeanGroup N.subgroup _ N.topology ∧
      @HasCompatibleCompleteLeftInvariantMetric N.subgroup _ N.topology := by
  let N := discretePowerSubgroup S hS
  let _ : TopologicalSpace N.subgroup := N.topology
  let _ : DiscreteTopology N.subgroup := discretePowerSubgroup_discrete S hS
  refine ⟨nonarchimedean_of_discrete, nonarchDiscreteGroupMetric,
    nonarchDiscreteGroupMetric_topology _, nonarchDiscreteGroupMetric_complete, ?_⟩
  exact nonarchDiscreteGroupMetric_mul_left_isometry

private theorem zero_not_successor : ¬ ∃ b : Ordinal.{0}, CountableOrdinal.zero.val = b + 1 := by
  rintro ⟨b, hb⟩
  exact (ne_of_gt (add_pos_of_right (zero_lt_one' Ordinal) b)) hb.symm

/-- The trivial closed subgroup realizes index zero in every nontrivial
Polish group's natural-number power. -/
theorem exists_natPower_trivialExample [Nontrivial G] :
    ∃ N : PolishSubgroup (ℕ → G), N.subgroup = ⊥ ∧
      ¬ IsOpen (N.subgroup : Set (ℕ → G)) ∧
      @NonarchimedeanGroup N.subgroup _ N.topology ∧
      @HasCompatibleCompleteLeftInvariantMetric N.subgroup _ N.topology ∧
      cosetBorelIndex N = whole CountableOrdinal.zero := by
  let _ : PseudoMetricSpace (ℕ → G) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  let _ : MeasurableSpace (ℕ → G) := borel _
  let _ : BorelSpace (ℕ → G) := ⟨rfl⟩
  let S : Subgroup (ℕ → G) := ⊥
  let N := discretePowerSubgroup S inferInstance
  obtain ⟨hNA, hCLI⟩ := discretePowerSubgroup_properties S inferInstance
  have hCarrier := discretePowerSubgroup_carrier S inferInstance
  have hNot : ¬ IsOpen (N.subgroup : Set (ℕ → G)) :=
    fun h ↦ not_isOpen_bot_natPower (G := G) (hCarrier ▸ h)
  have hBot : N.subgroup = ⊥ := Subgroup.ext (Set.ext_iff.mp hCarrier)
  refine ⟨N, hBot, hNot, hNA, hCLI, ?_⟩
  change borelIndex _ _ N.borel_carrier = whole CountableOrdinal.zero
  have hRank : wholeRank CountableOrdinal.zero = 1 := by
    rw [wholeRank, if_neg zero_not_successor]
    exact add_zero 1
  apply borelIndex_eq_whole_of_exact_pi N.borel_carrier
  · rw [hRank, isPi_one_iff, hCarrier, Subgroup.coe_bot]
    exact isClosed_singleton
  · rwa [hRank, isSigma_one_iff]

/-- The exact zero and half base cases for any nontrivial countable group.
The two subgroups carry their intrinsic discrete topology. -/
theorem exists_natPower_baseExample [Countable G] [Nontrivial G] (ξ : FractionalOrdinal)
    (hξ : ξ = whole CountableOrdinal.zero ∨ ξ = half CountableOrdinal.zero) :
    ∃ N : PolishSubgroup (ℕ → G),
      ¬ IsOpen (N.subgroup : Set (ℕ → G)) ∧
      @NonarchimedeanGroup N.subgroup _ N.topology ∧
      @HasCompatibleCompleteLeftInvariantMetric N.subgroup _ N.topology ∧
      cosetBorelIndex N = ξ := by
  let _ : PseudoMetricSpace (ℕ → G) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  let _ : MeasurableSpace (ℕ → G) := borel _
  let _ : BorelSpace (ℕ → G) := ⟨rfl⟩
  rcases hξ with rfl | rfl
  · obtain ⟨N, _, hNot, hNA, hCLI, hIndex⟩ := exists_natPower_trivialExample (G := G)
    exact ⟨N, hNot, hNA, hCLI, hIndex⟩
  · let S := finiteSupportPower (G := G)
    let N := discretePowerSubgroup S countable_finiteSupportPower
    obtain ⟨hNA, hCLI⟩ := discretePowerSubgroup_properties S countable_finiteSupportPower
    have hCarrier := discretePowerSubgroup_carrier S countable_finiteSupportPower
    have hNot : ¬ IsOpen (N.subgroup : Set (ℕ → G)) := fun h ↦
      not_isClosed_finiteSupportPower (G := G) (S.isClosed_of_isOpen (hCarrier ▸ h))
    refine ⟨N, hNot, hNA, hCLI, ?_⟩
    change borelIndex _ _ N.borel_carrier = half CountableOrdinal.zero
    have hRank : successorRank CountableOrdinal.zero.val = 2 := by
      simp [successorRank, CountableOrdinal.zero, one_add_one_eq_two]
    apply borelIndex_eq_half_of_exact_nonsuccessor_sigma N.borel_carrier _ zero_not_successor
    · rw [hRank, hCarrier]
      exact isSigma_two_finiteSupportPower
    · rw [hRank]
      intro h
      exact not_isClosed_finiteSupportPower (G := G)
        (hCarrier ▸ isClosed_subgroup_of_isGδ N.subgroup (CosetComplexity.isGδ_of_isPi_two h))

end PowerRealization

end Papers.ComplexityPolishSubgroups20261115
