module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceScalarZeroSum
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceAssemblyClassification

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Set Filter Topology

noncomputable section

section CoordinateCopy

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  (u : ∀ n, E n) (hu : ∀ n, ‖u n‖ = 1)

/-- The isometric coordinate copy of scalar ℓ₁ determined by the chosen unit vectors. -/
def scalarCoordinateIsometry : ScalarL1 →ₗᵢ[ℝ] lp E 1 where
  toFun x := ⟨fun n ↦ x n • u n, memℓp_one_iff_summable_norm.mpr (by
    simpa only [norm_smul, hu, mul_one] using memℓp_one_iff_summable_norm.mp x.property)⟩
  map_add' x y := by
    apply lp.ext
    funext n
    change (x n + y n) • u n = x n • u n + y n • u n
    exact add_smul _ _ _
  map_smul' r x := by
    apply lp.ext
    funext n
    change (r * x n) • u n = r • (x n • u n)
    exact mul_smul _ _ _
  norm_map' x := by
    rw [lpOne_norm_eq_tsum_norm, lpOne_norm_eq_tsum_norm x]
    change (∑' n, ‖x n • u n‖) = ∑' n, ‖x n‖
    simp only [norm_smul, hu, mul_one]

theorem scalarCoordinateIsometry_apply (x : ScalarL1) (n : ℕ) :
    scalarCoordinateIsometry u hu x n = x n • u n := rfl

/-- The coordinate copy is exactly the closed linear span of the unit block directions. -/
theorem scalarCoordinateIsometry_range :
    (scalarCoordinateIsometry u hu).toLinearMap.range =
      (Submodule.span ℝ (range fun n ↦ lp.single 1 n (u n))).topologicalClosure := by
  let T := scalarCoordinateIsometry u hu
  let L := Submodule.span ℝ (range fun n ↦ lp.single 1 n (u n))
  let S := L.topologicalClosure
  have hSingle (n : ℕ) (a : ℝ) :
      T (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n a) = a • lp.single 1 n (u n) := by
    apply lp.ext
    funext i
    change (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n a) i • u i =
      a • (lp.single 1 n (u n)) i
    by_cases hi : i = n
    · subst i
      rw [lp.single_apply_self, lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ hi, lp.single_apply_ne _ _ _ hi, zero_smul, smul_zero]
  have hGenerator (n : ℕ) : lp.single 1 n (u n) ∈ L :=
    Submodule.subset_span (mem_range_self n)
  change T.toLinearMap.range = S
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hSum := (lp.hasSum_single (p := 1) (by norm_num) x).map T T.continuous
    apply L.isClosed_topologicalClosure.mem_of_tendsto hSum
    exact Eventually.of_forall fun s ↦ S.sum_mem fun n _ ↦ by
      change T (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (x n)) ∈ S
      rw [hSingle]
      exact S.smul_mem _ (L.le_topologicalClosure (hGenerator n))
  · apply L.topologicalClosure_minimal _ T.isometry.isClosedEmbedding.isClosed_range
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    refine ⟨lp.single 1 n 1, ?_⟩
    change T (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1) = lp.single 1 n (u n)
    rw [hSingle, one_smul]

variable (f : ∀ n, StrongDual ℝ (E n)) (hf : ∀ n, ‖f n‖ ≤ 1)
  (hEval : ∀ n, f n (u n) = 1)

include hEval in
theorem limitFunctional_scalarCoordinateIsometry (x : ScalarL1) :
    limitHyperplaneSeriesFunctional f hf (scalarCoordinateIsometry u hu x) = scalarL1Sum x := by
  change (∑' n, f n (x n • u n)) = ∑' n, x n
  simp only [map_smul, hEval, smul_eq_mul, mul_one]

include hEval in
/-- In the original kernel, the scalar zero-sum copy uses the same unit block directions. -/
def scalarZeroSumCopy : ScalarZeroSum →ₗᵢ[ℝ] (limitHyperplaneSeriesFunctional f hf).ker where
  toLinearMap :=
    ((scalarCoordinateIsometry u hu).toLinearMap.comp scalarL1Sum.ker.subtype).codRestrict
      (limitHyperplaneSeriesFunctional f hf).ker fun x ↦ by
        change limitHyperplaneSeriesFunctional f hf (scalarCoordinateIsometry u hu x.val) = 0
        rw [limitFunctional_scalarCoordinateIsometry u hu f hf hEval]
        exact x.property
  norm_map' x := (scalarCoordinateIsometry u hu).norm_map x.val

/-- The image of scalar zero-sum sequences is the intersection of the actual
hyperplane with the closed coordinate span. -/
theorem scalarZeroSumCopy_image :
    Subtype.val '' range (scalarZeroSumCopy u hu f hf hEval) =
      ((Submodule.span ℝ (range fun n ↦ lp.single 1 n (u n))).topologicalClosure : Set (lp E 1)) ∩
        ((limitHyperplaneSeriesFunctional f hf).ker : Set (lp E 1)) := by
  rw [← scalarCoordinateIsometry_range u hu]
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨x.val, rfl⟩, (scalarZeroSumCopy u hu f hf hEval x).property⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    change limitHyperplaneSeriesFunctional f hf (scalarCoordinateIsometry u hu x) = 0 at hx
    rw [limitFunctional_scalarCoordinateIsometry u hu f hf hEval] at hx
    exact ⟨scalarZeroSumCopy u hu f hf hEval ⟨x, hx⟩, ⟨_, rfl⟩, rfl⟩

include u hu hEval in
/-- The closed ℓ₁ copy in the actual kernel and its linear homeomorphism to scalar ℓ₁. -/
theorem exists_closedL1_copy_in_limitKernel :
    ∃ L : Submodule ℝ (limitHyperplaneSeriesFunctional f hf).ker,
      IsClosed (L : Set (limitHyperplaneSeriesFunctional f hf).ker) ∧
        Nonempty (ScalarL1 ≃L[ℝ] L) := by
  let T := scalarZeroSumCopy u hu f hf hEval
  let : CompleteSpace ScalarZeroSum := scalarL1Sum.isClosed_ker.completeSpace_coe
  exact ⟨T.toLinearMap.range, T.isometry.isClosedEmbedding.isClosed_range,
    ⟨scalarZeroSumEquiv.trans T.equivRange.toContinuousLinearEquiv⟩⟩

end CoordinateCopy

namespace CofinalAssembly

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)
  (u : ∀ n, A.sourceBlock n) (hu : ∀ n, ‖u n‖ = 1)

include hu in
/-- The actual cofinal construction's norming hyperplane contains a closed copy of ℓ₁. -/
theorem normingHyperplane_contains_closedL1 (H : A.NormingHyperplane u) :
    ∃ L : Submodule ℝ (limitHyperplaneSeriesFunctional H.coordinate H.coordinateBound).ker,
      IsClosed (L : Set (limitHyperplaneSeriesFunctional H.coordinate H.coordinateBound).ker) ∧
        Nonempty (ScalarL1 ≃L[ℝ] L) :=
  exists_closedL1_copy_in_limitKernel u hu H.coordinate H.coordinateBound H.coordinateEval

end CofinalAssembly

end

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
