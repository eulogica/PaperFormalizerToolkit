module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrreducibleRepresentationGDelta
public import Toolkit.Foundations.Operator.KadisonTransitivity

/-!
# Unitary approximation in finite stages

The transitivity theorem of Glimm and Kadison, proved in the toolkit,
supplies the source-algebra unitary carrying one vector to the other. The remaining norm approximation concerns membership in
the unitary groups of the actual finite stages.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2IrreducibleRepresentationGDelta
open scoped CStarAlgebra

universe u v

variable {D : Type u} [CStarAlgebra D]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- The one-representation, one-vector specialization of Corollary 7 of
J. G. Glimm and R. V. Kadison, *Unitary operators in C*-algebras*,
Pacific J. Math. 10 (1960), 547–556, printed p. 550. The unitary is in
the source algebra even for a representation with a nontrivial kernel.
The proof is in `Toolkit.Foundations.Operator.KadisonTransitivity`. -/
theorem glimmKadison_corollary_7_unitary_transitivity
    (π : RepOn D H) (hπ : IsIrreducibleRep π)
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ U : unitary D, π (U : D) x = y := by
  refine Toolkit.Foundations.Operator.exists_unitary_apply_eq π ⟨⟨1, ?_⟩, hπ⟩ hx hy
  change π 1 ≠ 0
  rw [map_one]
  exact one_ne_zero

/-- Norm density of the stage unitaries turns source unitary transitivity
into the vector approximation used in the coalescence argument. -/
theorem exists_stage_unitary_approximation
    (π : RepOn D H) (hπ : IsIrreducibleRep π)
    (stage : ℕ → Set (unitary D)) (hDense : Dense (⋃ n, stage n))
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (U : unitary D), U ∈ stage m ∧ ‖π (U : D) x - y‖ < ε := by
  obtain ⟨U, hU⟩ := glimmKadison_corollary_7_unitary_transitivity π hπ hx hy
  obtain ⟨V, hV⟩ := Metric.dense_iff.mp hDense U ε hε
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hV.2
  have hClose : ‖(V : D) - (U : D)‖ < ε := by
    simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hV.1
  refine ⟨m, V, hm, ?_⟩
  rw [← hU]
  have hDifference :
      π (V : D) x - π (U : D) x = π ((V : D) - (U : D)) x := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
  rw [hDifference]
  calc
    ‖π ((V : D) - (U : D)) x‖ ≤ ‖π ((V : D) - (U : D))‖ * ‖x‖ :=
      (π ((V : D) - (U : D))).le_opNorm x
    _ = ‖π ((V : D) - (U : D))‖ := by rw [hx, mul_one]
    _ ≤ ‖(V : D) - (U : D)‖ :=
      NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _
    _ < ε := hClose

end Papers.DixmierSpectra260926319v2.Certificate
