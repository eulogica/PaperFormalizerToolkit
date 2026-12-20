module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureRealizationRootRelative
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureRealizationRootInsertion
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitPointclasses

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology BorelHierarchy

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
  {H : Type*} [NormedCommGroup H] [CompleteSpace H] [SecondCountableTopology H]
  (s : CofinalSystem) {α : CountableOrdinal} (hα : α.val ≠ 0)
  (eH : H ≃* (PNat → G)) (heHsymm : Continuous eH.symm)

private def truncateRootRow (r : ℕ → H) (n k : ℕ) : H :=
  if k < n then r k else 1

omit [CompleteSpace H] [SecondCountableTopology H] in
private theorem tendsto_truncateRootRow (r : ℕ → H) :
    Tendsto (truncateRootRow r) atTop (𝓝 r) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_const_nhds.congr'
  refine eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩
  simp [truncateRootRow, (Nat.lt_succ_self k).trans_le hn]

/-- Truncate the root row and use the section to change that row continuously
while preserving convergence of the original point in the strict-before model. -/
theorem dense_nonarchRelativeStage :
    Dense (s.nonarchRelativeStage hα eH heHsymm : Set (s.NonarchBefore H α)) := by
  intro x
  let r := s.nonarchRootRowHom hα x
  let sectionMap : (ℕ → H) →* s.NonarchBefore H α := s.rootInsert
  let xₙ (n : ℕ) := x * (sectionMap r)⁻¹ * sectionMap (truncateRootRow r n)
  have hInsert : Tendsto (fun n : ℕ ↦ sectionMap (truncateRootRow r n)) atTop
      (𝓝 (sectionMap r)) :=
    (s.continuous_rootInsert (H := H) (α := α)).continuousAt.tendsto.comp
      (tendsto_truncateRootRow r)
  have hLimit : Tendsto xₙ atTop (𝓝 x) := by
    have hConst : Tendsto (fun _ : ℕ ↦ x * (sectionMap r)⁻¹) atTop
        (𝓝 (x * (sectionMap r)⁻¹)) := tendsto_const_nhds
    simpa only [xₙ, mul_assoc, inv_mul_cancel, mul_one] using hConst.mul hInsert
  refine mem_closure_of_tendsto hLimit (Eventually.of_forall fun n ↦ ?_)
  apply (s.mem_nonarchRelativeStage_iff hα eH heHsymm (xₙ n)).mpr
  have hRow : s.nonarchRootRowHom hα (xₙ n) = truncateRootRow r n := by
    simp only [xₙ, sectionMap, map_mul, map_inv, s.nonarchRootRowHom_rootInsert]
    change r * r⁻¹ * truncateRootRow r n = truncateRootRow r n
    rw [mul_inv_cancel, one_mul]
  rw [hRow]
  exact eventually_atTop.mpr ⟨n, fun k hk ↦ by simp [truncateRootRow, not_lt_of_ge hk]⟩

/-- A row whose first column is constantly nonidentity gives a point outside
the actual relative `Z_α` subgroup. -/
theorem nonarchRelativeStage_ne_top [Nontrivial G] :
    s.nonarchRelativeStage hα eH heHsymm ≠ ⊤ := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let r : ℕ → H := fun _ ↦ eH.symm (fun _ ↦ g)
  intro hTop
  have hMem : s.rootInsert r ∈ s.nonarchRelativeStage hα eH heHsymm := by
    rw [hTop]
    exact Subgroup.mem_top _
  have h := (s.mem_nonarchRelativeStage_iff hα eH heHsymm (s.rootInsert r)).mp hMem
  rw [s.nonarchRootRowHom_rootInsert] at h
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  exact hg (by simpa only [r, MulEquiv.apply_symm_apply] using hn n le_rfl)

/-- A proper dense subgroup of the strict-before Polish group cannot be in
the second multiplicative class. -/
theorem not_isPi_two_nonarchRelativeStage [Nontrivial G] :
    ¬ IsPi (s.NonarchBefore H α) 2
      (s.nonarchRelativeStage hα eH heHsymm : Set (s.NonarchBefore H α)) := by
  intro h
  exact s.nonarchRelativeStage_ne_top hα eH heHsymm
    (subgroup_eq_top_of_dense_isGδ (s.nonarchRelativeStage hα eH heHsymm)
      (CosetComplexity.isGδ_of_isPi_two h) (s.dense_nonarchRelativeStage hα eH heHsymm))

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
