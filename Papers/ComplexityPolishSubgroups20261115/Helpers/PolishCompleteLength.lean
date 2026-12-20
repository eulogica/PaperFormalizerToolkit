module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.PolishInvariantMetric
public import Papers.ComplexityPolishSubgroups20261115.Helpers.PolishUniformGroupCompleteness
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLengthBase

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open SequenceGroups

section GroupNorm

variable {G : Type*} [Group G]

/-- Distance from the identity in a left-invariant metric is a group norm. -/
private noncomputable def groupNormOfInvariantMetric (m : MetricSpace G)
    (hInv : ∀ a x y : G, @dist G m.toDist (a * x) (a * y) = @dist G m.toDist x y) :
    GroupNorm G := by
  letI : MetricSpace G := m
  refine
    { toFun := fun x ↦ dist (1 : G) x
      map_one' := dist_self _
      mul_le' := ?_
      inv' := ?_
      eq_one_of_map_eq_zero' := fun _ h ↦ (eq_of_dist_eq_zero h).symm }
  · intro x y
    have h : dist x (x * y) = dist (1 : G) y := by
      simpa only [mul_one] using hInv x 1 y
    exact (dist_triangle 1 x (x * y)).trans (by rw [h])
  · intro x
    calc
      dist 1 x⁻¹ = dist x 1 := by
        simpa only [mul_one, mul_inv_cancel] using (hInv x 1 x⁻¹).symm
      _ = dist 1 x := dist_comm x 1

end GroupNorm

/-- Every abelian Polish group admits a complete invariant length
compatible with its given topology. -/
theorem exists_compatibleCompleteGroupNorm_of_polishCommGroup (G : Type*)
    [CommGroup G] [t : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] :
    ∃ L : GroupNorm G, CompatibleCompleteGroupNorm L := by
  obtain ⟨m, hm, hInv⟩ := exists_leftInvariantMetric_of_commTopologicalGroup G
  have hTop : m.toUniformSpace.toTopologicalSpace = t := by
    rw [hm]
    rfl
  have hComplete : @CompleteSpace G (IsTopologicalGroup.rightUniformSpace G) :=
    completeSpace_rightUniformSpace_of_commPolish
  refine ⟨groupNormOfInvariantMetric m hInv, m, hTop, ?_, hm.symm ▸ hComplete⟩
  intro x y
  change @dist G m.toDist x y = @dist G m.toDist 1 (x⁻¹ * y)
  simpa only [inv_mul_cancel] using (hInv x⁻¹ x y).symm

/-- The countable power of an abelian Polish group admits a complete
invariant length for the product topology. -/
theorem exists_compatibleCompleteGroupNorm_natPower (G : Type*) [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] :
    ∃ L : GroupNorm (ℕ → G), CompatibleCompleteGroupNorm L :=
  exists_compatibleCompleteGroupNorm_of_polishCommGroup (ℕ → G)

end Papers.ComplexityPolishSubgroups20261115
