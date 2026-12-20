module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchActionClassificationCosets
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelSecondLevel
public import Mathlib.Topology.Instances.Int

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.Realization

open Set Filter Topology BorelHierarchy CosetComplexity

/-- The ambient product of discrete copies of ℤ with its usual product topology.
The multiplicative type tag gives the notation used for Polish subgroups. -/
abbrev IntPower := ℕ → Multiplicative ℤ

/-- Sequences equal to the identity from the given position onward. -/
def tailOne (n : ℕ) : Set IntPower := {x | ∀ k ≥ n, x k = 1}

/-- The subgroup of finitely supported integer sequences. -/
def finiteSupportSubgroup : Subgroup IntPower where
  carrier := {x | ∃ n, x ∈ tailOne n}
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

theorem mem_finiteSupportSubgroup_iff (x : IntPower) :
    x ∈ finiteSupportSubgroup ↔ {k : ℕ | x k ≠ 1}.Finite := by
  change (∃ n, x ∈ tailOne n) ↔ _
  constructor
  · rintro ⟨n, hn⟩
    refine (Set.finite_Iio n).subset ?_
    intro k hk
    exact lt_of_not_ge fun h ↦ hk (hn k h)
  · intro hx
    obtain ⟨n, hn⟩ := hx.bddAbove
    refine ⟨n + 1, fun k hk ↦ ?_⟩
    by_contra h
    exact (not_lt_of_ge (hn h)) ((Nat.lt_succ_self n).trans_le hk)

private theorem finiteSupport_carrier :
    (finiteSupportSubgroup : Set IntPower) = ⋃ n, tailOne n := by
  ext x
  change (∃ n, x ∈ tailOne n) ↔ _
  exact mem_iUnion.symm

private theorem isClosed_tailOne (n : ℕ) : IsClosed (tailOne n) := by
  have hEq : tailOne n = ⋂ k : {k : ℕ // n ≤ k}, {x : IntPower | x k.val = 1} := by
    ext x
    exact ⟨fun hx ↦ mem_iInter.mpr fun k ↦ hx k.val k.property,
      fun hx k hk ↦ mem_iInter.mp hx ⟨k, hk⟩⟩
  rw [hEq]
  exact isClosed_iInter fun k ↦ isClosed_eq (continuous_apply k.val) continuous_const

theorem isSigma_two_finiteSupportSubgroup :
    IsSigma IntPower 2 (finiteSupportSubgroup : Set IntPower) :=
  isSigma_two_iff_exists_closed.mpr ⟨tailOne, isClosed_tailOne, finiteSupport_carrier⟩

theorem countable_finiteSupportSubgroup : Countable finiteSupportSubgroup := by
  change (finiteSupportSubgroup : Set IntPower).Countable
  rw [finiteSupport_carrier]
  apply countable_iUnion
  intro n
  let take : tailOne n → Fin n → ℤ := fun x k ↦ (x.val k.val).toAdd
  have hInj : Function.Injective take := by
    intro x y h
    apply Subtype.ext
    funext k
    by_cases hk : k < n
    · exact congrArg Multiplicative.ofAdd (congrFun h ⟨k, hk⟩)
    · rw [x.property k (le_of_not_gt hk), y.property k (le_of_not_gt hk)]
  exact hInj.countable

private def truncate (x : IntPower) (n k : ℕ) : Multiplicative ℤ :=
  if k < n then x k else 1

theorem dense_finiteSupportSubgroup : Dense (finiteSupportSubgroup : Set IntPower) := by
  intro x
  have hLim : Tendsto (truncate x) atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_const_nhds.congr'
    refine eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩
    simp [truncate, (Nat.lt_succ_self k).trans_le hn]
  exact mem_closure_of_tendsto hLim (Eventually.of_forall fun n ↦ by
    change ∃ m, truncate x n ∈ tailOne m
    exact ⟨n, fun k hk ↦ by simp [truncate, not_lt_of_ge hk]⟩)

private theorem constOne_not_mem_finiteSupport :
    (fun _ : ℕ ↦ Multiplicative.ofAdd (1 : ℤ)) ∉ finiteSupportSubgroup := by
  change ¬ ∃ n, (fun _ : ℕ ↦ Multiplicative.ofAdd (1 : ℤ)) ∈ tailOne n
  rintro ⟨n, hn⟩
  have h := hn n le_rfl
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg Multiplicative.toAdd h)

theorem not_isClosed_finiteSupportSubgroup : ¬ IsClosed (finiteSupportSubgroup : Set IntPower) := by
  intro h
  have hAll : (finiteSupportSubgroup : Set IntPower) = univ :=
    h.closure_eq.symm.trans dense_finiteSupportSubgroup.closure_eq
  apply constOne_not_mem_finiteSupport
  change _ ∈ (finiteSupportSubgroup : Set IntPower)
  rw [hAll]
  trivial

theorem not_isOpen_finiteSupportSubgroup : ¬ IsOpen (finiteSupportSubgroup : Set IntPower) :=
  fun h ↦ not_isClosed_finiteSupportSubgroup (finiteSupportSubgroup.isClosed_of_isOpen h)

private def spike (n k : ℕ) : Multiplicative ℤ :=
  if k = n then Multiplicative.ofAdd (1 : ℤ) else 1

theorem not_isOpen_bot_intPower : ¬ IsOpen ((⊥ : Subgroup IntPower) : Set IntPower) := by
  intro hOpen
  have hLim : Tendsto spike atTop (𝓝 (1 : IntPower)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_const_nhds.congr'
    refine eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩
    have hkn : k ≠ n := by omega
    simp [spike, hkn]
  have hEventually : ∀ᶠ n in atTop, spike n ∈ (⊥ : Subgroup IntPower) :=
    hLim.eventually (hOpen.mem_nhds (Subgroup.one_mem _))
  obtain ⟨n, hn⟩ := eventually_atTop.mp hEventually
  have hEq : spike n = (1 : IntPower) := Subgroup.mem_bot.mp (hn n le_rfl)
  have hInt : (spike n n).toAdd = (0 : ℤ) :=
    congrArg (fun x : IntPower ↦ (x n).toAdd) hEq
  rw [spike, if_pos (Eq.refl n)] at hInt
  exact (one_ne_zero : (1 : ℤ) ≠ 0) hInt

/-- Equip the actual carrier of a countable subgroup with its discrete topology.
The continuous inclusion is a measurable embedding, giving the required equality
with the inherited Borel structure. -/
noncomputable def discretePolishSubgroup (S : Subgroup IntPower) (hS : Countable S) :
    PolishSubgroup IntPower := by
  let _ : TopologicalSpace S := ⊥
  let _ : DiscreteTopology S := discreteTopology_bot _
  let _ : Countable S := hS
  let _ : PolishSpace S := inferInstance
  let _ : MeasurableSpace S := borel _
  let _ : BorelSpace S := ⟨rfl⟩
  let _ : MeasurableSpace IntPower := borel _
  let _ : BorelSpace IntPower := ⟨rfl⟩
  have hIncl : Continuous (Subtype.val : S → IntPower) := continuous_of_discreteTopology
  have hEmbed := hIncl.measurableEmbedding Subtype.val_injective
  refine ⟨S, ⊥, inferInstance, inferInstance, ?_, hEmbed.comap_eq.symm⟩
  have hRange : Set.range (Subtype.val : S → IntPower) = (S : Set IntPower) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  exact hRange ▸ hEmbed.measurableSet_range

theorem discretePolishSubgroup_nonarchimedean (S : Subgroup IntPower) (hS : Countable S) :
    @NonarchimedeanGroup (discretePolishSubgroup S hS).subgroup _
      (discretePolishSubgroup S hS).topology := by
  change @NonarchimedeanGroup S _ ⊥
  let _ : TopologicalSpace S := ⊥
  let _ : DiscreteTopology S := discreteTopology_bot _
  refine { toIsTopologicalGroup := inferInstance, is_nonarchimedean := ?_ }
  intro U hU
  refine ⟨{ (⊥ : Subgroup S) with isOpen' := isOpen_discrete _ }, fun x hx ↦ ?_⟩
  change x ∈ (⊥ : Subgroup S) at hx
  simpa only [Subgroup.mem_bot.mp hx] using mem_of_mem_nhds hU

/-- The trivial subgroup of the ambient product. -/
noncomputable def trivialIntPolishSubgroup : PolishSubgroup IntPower :=
  discretePolishSubgroup ⊥ inferInstance

/-- The finite-support subgroup with its intrinsic discrete Polish topology. -/
noncomputable def finiteSupportIntPolishSubgroup : PolishSubgroup IntPower :=
  discretePolishSubgroup finiteSupportSubgroup countable_finiteSupportSubgroup

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.Realization
