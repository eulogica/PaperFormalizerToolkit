module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SaintRaymondCompactTruncation

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations

open Function Set
open scoped ZeroAtInfty

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {I J : Type*} [TopologicalSpace I] [DiscreteTopology I]
  [TopologicalSpace J] [DiscreteTopology J]

/-- Relabel the discrete coordinates of a `c₀` function by a bijection. -/
@[simp] theorem insertCoordinatesCLM_apply_equiv (e : I ≃ J) (f : C₀(I, ℝ)) (j : J) :
    insertCoordinatesCLM e.toEmbedding f j = f (e.symm j) := by
  simpa only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using
    insertCoordinatesCLM_apply e.toEmbedding f (e.symm j)

/-- Relabeling either way preserves compactness. -/
theorem isCompactOperator_relabelCoordinates_iff (e : I ≃ J) (T : X →L[ℝ] C₀(I, ℝ)) :
    IsCompactOperator ((insertCoordinatesCLM e.toEmbedding).comp T) ↔ IsCompactOperator T := by
  constructor
  · intro h
    have hc := h.clm_comp (insertCoordinatesCLM e.symm.toEmbedding)
    change IsCompactOperator ((insertCoordinatesCLM e.symm.toEmbedding).comp
      ((insertCoordinatesCLM e.toEmbedding).comp T)) at hc
    have hEq : (insertCoordinatesCLM e.symm.toEmbedding).comp
        ((insertCoordinatesCLM e.toEmbedding).comp T) = T := by
      ext x i
      change insertCoordinatesCLM e.symm.toEmbedding (insertCoordinatesCLM e.toEmbedding (T x)) i = _
      simp
    rw [hEq] at hc
    exact hc
  · intro h
    exact h.clm_comp (insertCoordinatesCLM e.toEmbedding)

/-- The base's ordinary scalar coordinates and one extra point identify with
the scalar part of the general recursion with empty blocks. -/
def scalarOnlyCoordinatesEquiv (q : ℕ ↪ J) (jInf : J) (hDisjoint : jInf ∉ range q)
    (hCover : ∀ j : J, j = jInf ∨ j ∈ range q) :
    RecursiveCoordinates (fun _ : ℕ ↦ Empty) ≃ J := by
  let e : RecursiveCoordinates (fun _ : ℕ ↦ Empty) → J
    | Sum.inl ⟨_, i⟩ => Empty.elim i
    | Sum.inr (Sum.inl n) => q n
    | Sum.inr (Sum.inr _) => jInf
  apply Equiv.ofBijective e
  constructor
  · rintro (⟨_, i⟩ | (n | ⟨⟩)) (⟨_, j⟩ | (m | ⟨⟩)) h
    · cases i
    · cases i
    · cases i
    · cases j
    · exact congrArg (fun k : ℕ ↦ Sum.inr (Sum.inl k)) (q.injective h)
    · exact (hDisjoint ⟨n, h⟩).elim
    · cases j
    · exact (hDisjoint ⟨m, h.symm⟩).elim
    · rfl
  · intro j
    obtain rfl | ⟨n, rfl⟩ := hCover j
    · exact ⟨infinityCoordinate, rfl⟩
    · exact ⟨scalarCoordinate n, rfl⟩

/-- The diagonal base map is compact from its (1/n) decay, with no
assumption on the operator other than the actual coordinate estimates. -/
theorem compact_of_scalarBaseFormulas (q : ℕ ↪ J) (jInf : J) (hDisjoint : jInf ∉ range q)
    (hCover : ∀ j : J, j = jInf ∨ j ∈ range q)
    (T : X →L[ℝ] C₀(J, ℝ))
    (hInfinity : ∀ x, T x jInf = 0)
    (hScalar : ∀ x n, ‖T x (q n)‖ ≤ 2 / ((n : ℝ) + 1) * ‖x‖) :
    IsCompactOperator T := by
  let e := scalarOnlyCoordinatesEquiv q jInf hDisjoint hCover
  let A : (n : ℕ) → X →L[ℝ] C₀(Empty, ℝ) := fun _ ↦ 0
  let s : ℕ → X →L[ℝ] ℝ := fun n ↦ (coordinateEval (q n)).comp T
  let T' := (insertCoordinatesCLM e.symm.toEmbedding).comp T
  have hc : IsCompactOperator T' := by
    refine compact_of_recursiveCoordinateFormulas A s T' (fun _ ↦ isCompactOperator_zero) ?_ ?_ ?_ ?_ ?_
    · intro _ _ i
      cases i
    · intro x n
      simpa [T', s] using (show T x (e (scalarCoordinate n)) = T x (q n) from rfl)
    · intro x
      simpa [T'] using (show T x (e infinityCoordinate) = 0 from hInfinity x)
    · intro _ _ i
      cases i
    · intro n x
      exact hScalar x n
  exact (isCompactOperator_relabelCoordinates_iff e.symm T).mp hc

end

end Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations
