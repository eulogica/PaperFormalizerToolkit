module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Normed.Operator.Bilinear

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations

open Filter Function Set Topology
open scoped ZeroAtInfty

noncomputable section

variable {I J : Type*} [TopologicalSpace I] [TopologicalSpace J]
  [DiscreteTopology I] [DiscreteTopology J]

/-- Extend a discrete `c₀` function by zero to a larger set of coordinates. -/
def insertCoordinates (e : I ↪ J) (f : C₀(I, ℝ)) : C₀(J, ℝ) where
  toFun := Function.extend e f 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    refine tendsto_def.mpr fun s hs ↦ mem_cofinite.mpr ?_
    have hf := zero_at_infty f
    rw [cocompact_eq_cofinite] at hf
    have hFin := mem_cofinite.mp (tendsto_def.mp hf s hs)
    refine (hFin.image e).subset ?_
    intro j hj
    by_cases h : j ∈ range e
    · obtain ⟨i, rfl⟩ := h
      exact ⟨i, by simpa only [mem_compl_iff, mem_preimage,
        e.injective.extend_apply] using hj, rfl⟩
    · exfalso
      apply hj
      change Function.extend e f 0 j ∈ s
      rw [Function.extend_apply' _ _ _ h]
      exact mem_of_mem_nhds hs

@[simp] theorem insertCoordinates_apply (e : I ↪ J) (f : C₀(I, ℝ)) (i : I) :
    insertCoordinates e f (e i) = f i := e.injective.extend_apply _ _ _

theorem insertCoordinates_apply_of_notMem (e : I ↪ J) (f : C₀(I, ℝ))
    {j : J} (hj : j ∉ range e) : insertCoordinates e f j = 0 :=
  Function.extend_apply' _ _ _ hj

theorem norm_insertCoordinates_le (e : I ↪ J) (f : C₀(I, ℝ)) :
    ‖insertCoordinates e f‖ ≤ ‖f‖ := by
  change ‖(insertCoordinates e f).toBCF‖ ≤ ‖f.toBCF‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro j
  by_cases h : j ∈ range e
  · obtain ⟨i, rfl⟩ := h
    change ‖insertCoordinates e f (e i)‖ ≤ ‖f.toBCF‖
    rw [insertCoordinates_apply]
    exact f.toBCF.norm_coe_le_norm i
  · change ‖insertCoordinates e f j‖ ≤ ‖f.toBCF‖
    rw [insertCoordinates_apply_of_notMem e f h, norm_zero]
    exact norm_nonneg _

/-- Extension by zero is linear and continuous in the supremum norm. -/
def insertCoordinatesCLM (e : I ↪ J) : C₀(I, ℝ) →L[ℝ] C₀(J, ℝ) :=
  LinearMap.mkContinuous
    { toFun := insertCoordinates e
      map_add' := by
        intro x y
        ext j
        by_cases h : j ∈ range e
        · obtain ⟨i, rfl⟩ := h
          change insertCoordinates e (x + y) (e i) =
            insertCoordinates e x (e i) + insertCoordinates e y (e i)
          simp
        · change insertCoordinates e (x + y) j =
            insertCoordinates e x j + insertCoordinates e y j
          simp [insertCoordinates_apply_of_notMem e _ h]
      map_smul' := by
        intro c x
        ext j
        by_cases h : j ∈ range e
        · obtain ⟨i, rfl⟩ := h
          change insertCoordinates e (c • x) (e i) = c • insertCoordinates e x (e i)
          simp
        · change insertCoordinates e (c • x) j = c • insertCoordinates e x j
          simp [insertCoordinates_apply_of_notMem e _ h] }
    1 (fun f ↦ by simp only [one_mul]; exact norm_insertCoordinates_le e f)

@[simp] theorem insertCoordinatesCLM_apply (e : I ↪ J) (f : C₀(I, ℝ)) (i : I) :
    insertCoordinatesCLM e f (e i) = f i :=
  insertCoordinates_apply e f i

theorem insertCoordinatesCLM_apply_of_notMem (e : I ↪ J) (f : C₀(I, ℝ))
    {j : J} (hj : j ∉ range e) : insertCoordinatesCLM e f j = 0 :=
  insertCoordinates_apply_of_notMem e f hj

def pointEmbedding (j : J) : PUnit.{1} ↪ J :=
  ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩

def constantUnitCLM : ℝ →L[ℝ] C₀(PUnit.{1}, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun r ↦
        { toFun := fun _ ↦ r
          continuous_toFun := continuous_const
          zero_at_infty' := by simp }
      map_add' := by
        intro _ _
        ext _
        rfl
      map_smul' := by
        intro _ _
        ext _
        rfl }
    1 (fun r ↦ by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun _ ↦ le_rfl)

/-- Insert a scalar at a single coordinate, with all other coordinates zero. -/
def insertScalar (j : J) : ℝ →L[ℝ] C₀(J, ℝ) :=
  (insertCoordinatesCLM (pointEmbedding j)).comp constantUnitCLM

@[simp] theorem insertScalar_apply_self (j : J) (r : ℝ) :
    insertScalar j r j = r := by
  change insertCoordinatesCLM (pointEmbedding j) (constantUnitCLM r) (pointEmbedding j PUnit.unit) = _
  rw [insertCoordinatesCLM_apply]
  rfl

theorem insertScalar_apply_ne {i j : J} (h : i ≠ j) (r : ℝ) :
    insertScalar j r i = 0 := by
  apply insertCoordinatesCLM_apply_of_notMem (pointEmbedding j) (constantUnitCLM r)
  rintro ⟨_, hi⟩
  exact h hi.symm

end

end Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations
