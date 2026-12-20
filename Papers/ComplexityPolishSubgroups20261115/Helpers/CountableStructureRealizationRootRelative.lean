module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchSequence
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelSecondLevel

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology BorelHierarchy

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
  {H : Type*} [NormedCommGroup H] [CompleteSpace H] [SecondCountableTopology H]
  (s : CofinalSystem) {α : CountableOrdinal} (hα : α.val ≠ 0)
  (eH : H ≃* (PNat → G)) (heHsymm : Continuous eH.symm)

/-- The actual `Z_α` carrier pulled back to the intrinsic strict-before model. -/
noncomputable def nonarchRelativeStage : Subgroup (s.NonarchBefore H α) :=
  (s.nonarchStage hα eH heHsymm).subgroup.comap s.beforeProjection

/-- In the intrinsic strict-before group, membership is exactly eventual
identity in the first column of the root row. -/
theorem mem_nonarchRelativeStage_iff (x : s.NonarchBefore H α) :
    x ∈ s.nonarchRelativeStage hα eH heHsymm ↔
      ∀ᶠ n : ℕ in atTop, eH (s.nonarchRootRowHom hα x n) 1 = 1 := by
  have hCarrier : ((s.nonarchStage hα eH heHsymm).subgroup : Set (s.Ambient α H)) =
      range (s.graphProjection hα eH) := rfl
  change s.beforeProjection x ∈ ((s.nonarchStage hα eH heHsymm).subgroup : Set (s.Ambient α H)) ↔ _
  rw [hCarrier, s.graphProjection_range, range_nonarchSigmaRowHomInto]
  change (s.beforeProjection x ∈ s.beforeCarrier α.val ∧
    (∀ᶠ n : ℕ in atTop, eH (s.nonarchRootRowHom hα x n) 1 = 1)) ↔ _
  refine and_iff_right ?_
  rw [← s.range_beforeProjection (G := H) (α := α) (γ := α)]
  exact ⟨x, rfl⟩

/-- The finite support condition applies to the first column only. -/
theorem mem_nonarchRelativeStage_iff_finite_first_column (x : s.NonarchBefore H α) :
    x ∈ s.nonarchRelativeStage hα eH heHsymm ↔
      {n : ℕ | eH (s.nonarchRootRowHom hα x n) 1 ≠ 1}.Finite := by
  rw [s.mem_nonarchRelativeStage_iff hα eH heHsymm x, eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    refine (Set.finite_Iio N).subset ?_
    intro n hn
    exact lt_of_not_ge fun h ↦ hn (hN n h)
  · intro hFin
    obtain ⟨N, hN⟩ := hFin.bddAbove
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    by_contra h
    exact (not_lt_of_ge (hN h)) ((Nat.lt_succ_self N).trans_le hn)

/-- The finite first-column test gives the relative second additive class
in the checked intrinsic projective topology. -/
theorem isSigma_two_nonarchRelativeStage (heH : Continuous eH) :
    IsSigma (s.NonarchBefore H α) 2
      (s.nonarchRelativeStage hα eH heHsymm : Set (s.NonarchBefore H α)) := by
  let zeroAt (n : ℕ) : Set (s.NonarchBefore H α) :=
    {x | eH (s.nonarchRootRowHom hα x n) 1 = 1}
  let tail (N : ℕ) : Set (s.NonarchBefore H α) :=
    ⋂ n : {n : ℕ // N ≤ n}, zeroAt n.val
  have hClosed (n : ℕ) : IsClosed (zeroAt n) :=
    isClosed_eq ((continuous_apply (1 : PNat)).comp
      (heH.comp ((continuous_apply n).comp (s.nonarchRootRowHom_continuous hα)))) continuous_const
  refine isSigma_two_iff_exists_closed.mpr ⟨tail, fun N ↦ isClosed_iInter fun n ↦ hClosed n.val, ?_⟩
  ext x
  change x ∈ s.nonarchRelativeStage hα eH heHsymm ↔ x ∈ ⋃ N, tail N
  rw [s.mem_nonarchRelativeStage_iff hα eH heHsymm x, eventually_atTop, mem_iUnion]
  exact exists_congr fun N ↦ ⟨fun h ↦ mem_iInter.mpr fun n ↦ h n.val n.property,
    fun h n hn ↦ mem_iInter.mp h ⟨n, hn⟩⟩

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
