module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseAFUnitaryApproximation
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseMatrixCoalescence
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseRepresentedMatrixInvariance

/-!
# Coalescence for a nested family of full matrix stages

This applies the unitary transitivity and the invariance of each finite
average to a nested family with norm-dense stage unitaries. The CAR
instance still requires its specific embeddings and their density.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2IrreducibleRepresentationGDelta
open Filter
open scoped CStarAlgebra Topology
open Toolkit.Foundations.Operator.Schatten

universe u v

variable {D : Type u} [CStarAlgebra D]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H] [Nontrivial H]

/-- The unitaries in the image of a full matrix stage in the source algebra. -/
def matrixStageUnitaries {d : ℕ}
    (ι : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] D) : Set (unitary D) :=
  {U | ∃ V : unitary (Matrix (Fin d) (Fin d) ℂ),
    ι (V : Matrix (Fin d) (Fin d) ℂ) = (U : D)}

private noncomputable def representedUnitaryIsometry (π : RepOn D H) (U : unitary D) :
    H ≃ₗᵢ[ℂ] H :=
  Unitary.linearIsometryEquiv ⟨π (U : D), Unitary.map_mem π U.property⟩

private theorem representedUnitaryIsometry_apply (π : RepOn D H) (U : unitary D) (x : H) :
    representedUnitaryIsometry π U x = π (U : D) x := rfl

private theorem traceSandwich_unitary_rankOneDensity (W : unitary (BoundedOperator H))
    {x : H} (hx : ‖x‖ = 1) :
    traceSandwich (W : BoundedOperator H) (star (W : BoundedOperator H))
        (collapseRankOneDensity x) =
      collapseRankOneDensity ((W : BoundedOperator H) x) := by
  have hWx : ‖(W : BoundedOperator H) x‖ = 1 := (Unitary.norm_map W x).trans hx
  rw [traceSandwich_rankOneDensity _ hx]
  apply (traceData H).injective
  rw [traceRankOne_operator hx, collapseRankOneDensity_operator hWx]

/-- A stage unitary does not change the average of a unit-vector density. -/
theorem representedMatrixAverage_stage_rankOne_eq {d : ℕ}
    (ι : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] D)
    (π : RepOn D H) {U : unitary D} (hU : U ∈ matrixStageUnitaries ι)
    {x : H} (hx : ‖x‖ = 1) :
    representedMatrixAverage (π.comp ι) (collapseRankOneDensity (π (U : D) x)) =
      representedMatrixAverage (π.comp ι) (collapseRankOneDensity x) := by
  obtain ⟨V, hV⟩ := hU
  let W : unitary (BoundedOperator H) :=
    ⟨π (U : D), Unitary.map_mem π U.property⟩
  have hW : (W : BoundedOperator H) = (π.comp ι) (V : Matrix (Fin d) (Fin d) ℂ) := by
    change π (U : D) = π (ι (V : Matrix (Fin d) (Fin d) ℂ))
    rw [hV]
  change representedMatrixAverage (π.comp ι) (collapseRankOneDensity ((W : BoundedOperator H) x)) =
    representedMatrixAverage (π.comp ι) (collapseRankOneDensity x)
  rw [← traceSandwich_unitary_rankOneDensity W hx, hW]
  exact representedMatrixAverage_conjugate_eq (π.comp ι) V (collapseRankOneDensity x)

/-- A nested family of nonzero full matrix stages with dense stage
unitaries satisfies the trace-norm coalescence estimate. -/
theorem tendsto_matrixStage_average_rankOne_diff
    (d : ℕ → ℕ) (hd : ∀ n, d n ≠ 0)
    (ι : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℂ →⋆ₐ[ℂ] D)
    (hMono : Monotone (fun n => matrixStageUnitaries (ι n)))
    (hDense : Dense (⋃ n, matrixStageUnitaries (ι n)))
    (π : RepOn D H) (hπ : IsIrreducibleRep π)
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Tendsto
      (fun n => ‖representedMatrixAverage (π.comp (ι n))
        (collapseRankOneDensity x - collapseRankOneDensity y)‖) atTop (𝓝 0) := by
  refine tendsto_average_rankOne_diff_of_stage_approximation
    (fun n => representedMatrixAverage (π.comp (ι n)))
    (fun n T => norm_representedMatrixAverage_le (hd n) (π.comp (ι n)) T) hx hy ?_
  intro ε hε
  obtain ⟨m, U, hU, hClose⟩ :=
    exists_stage_unitary_approximation π hπ
      (fun n => matrixStageUnitaries (ι n)) hDense hx hy hε
  refine ⟨m, representedUnitaryIsometry π U, ?_, ?_⟩
  · simpa only [representedUnitaryIsometry_apply] using hClose
  · intro n hn
    simpa only [representedUnitaryIsometry_apply] using
      representedMatrixAverage_stage_rankOne_eq (ι n) π (hMono hn hU) hx

end Papers.DixmierSpectra260926319v2.Certificate
