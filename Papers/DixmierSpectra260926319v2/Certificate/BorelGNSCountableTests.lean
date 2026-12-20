module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCoefficientMeasurability
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredRepresentationIsGdelta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Countable tests for the fixed-space irreducible representation carriers

The operator unit ball is tested on a countable dense sequence of vectors.
Contractivity extends continuity of those evaluations to every vector.
Second countability then provides a strongly dense sequence of contractions.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace
open CollapseS2IrreducibleRepresentationGDelta

universe u v

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem dist_operatorBall_apply_le (T : OperatorUnitBall H) (x y : H) :
    dist (T.val x) (T.val y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  calc
    ‖T.val (x - y)‖ ≤ ‖T.val‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right T.property (norm_nonneg _)
    _ = ‖x - y‖ := one_mul _

/-- On a separable Hilbert space the operator unit ball has a countable
strongly dense family, tested on arbitrary finite sets of vectors. -/
theorem exists_operatorUnitBall_strongDense_seq [SeparableSpace H] :
    ∃ o : ℕ → OperatorUnitBall H, ∀ T : OperatorUnitBall H, ∀ F : Finset H,
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ x ∈ F, dist ((o n).val x) (T.val x) < ε := by
  obtain ⟨v, hDense⟩ := exists_dense_seq H
  let eval (S : OperatorUnitBall H) (n : ℕ) : H := S.val (v n)
  letI : TopologicalSpace (OperatorUnitBall H) := TopologicalSpace.induced eval inferInstance
  letI : SecondCountableTopology (OperatorUnitBall H) :=
    TopologicalSpace.secondCountableTopology_induced _ _ eval
  letI : Nonempty (OperatorUnitBall H) := ⟨⟨0, by simp⟩⟩
  have hEval (x : H) : Continuous (fun S : OperatorUnitBall H => S.val x) := by
    apply continuous_iff_continuousAt.2
    intro T
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hThird : 0 < ε / 3 := by positivity
    obtain ⟨n, hNear⟩ := hDense.exists_dist_lt x hThird
    have hAt : Continuous (fun S : OperatorUnitBall H => S.val (v n)) :=
      (continuous_apply n).comp (continuous_induced_dom (f := eval))
    have hSmall : ∀ᶠ S in 𝓝 T, dist (S.val (v n)) (T.val (v n)) < ε / 3 :=
      Metric.tendsto_nhds.1 (hAt.tendsto T) (ε / 3) hThird
    filter_upwards [hSmall] with S hS
    have hfirst := dist_operatorBall_apply_le S x (v n)
    have hlast := dist_operatorBall_apply_le T (v n) x
    have hReverse : dist (v n) x < ε / 3 := by simpa only [dist_comm] using hNear
    have htriangle := dist_triangle4 (S.val x) (S.val (v n)) (T.val (v n)) (T.val x)
    linarith
  obtain ⟨o, ho⟩ := exists_dense_seq (OperatorUnitBall H)
  refine ⟨o, ?_⟩
  intro T F ε hε
  let U : Set (OperatorUnitBall H) :=
    ⋂ x : {x : H // x ∈ F}, {S | dist (S.val x.val) (T.val x.val) < ε}
  have hOpen : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro x
    exact isOpen_lt ((hEval x.val).dist continuous_const) continuous_const
  have hT : T ∈ U := by simp [U, hε]
  have hoDense : Dense (Set.range o) := ho
  obtain ⟨_, ⟨n, rfl⟩, hIn⟩ := hoDense.exists_mem_open hOpen ⟨T, hT⟩
  exact ⟨n, fun x hx => mem_iInter.mp hIn ⟨x, hx⟩⟩

/-- The irreducibility criterion has concrete countable tests for separable
algebras and Hilbert spaces. -/
theorem nonempty_countableIrredTests (A : Type u) [CStarAlgebra A] [SeparableSpace A]
    [CompleteSpace H] [SeparableSpace H] : Nonempty (CountableIrredTestFamilies A H ℕ ℕ ℕ) := by
  letI : Nonempty (AlgebraUnitBall A) := ⟨⟨0, by simp⟩⟩
  obtain ⟨a, ha⟩ := exists_dense_seq (AlgebraUnitBall A)
  obtain ⟨v, hv⟩ := exists_dense_seq H
  obtain ⟨o, ho⟩ := exists_operatorUnitBall_strongDense_seq (H := H)
  refine ⟨⟨a, o, v, ?_, ho, hv⟩⟩
  intro b ε hε
  obtain ⟨n, hn⟩ := ha.exists_dist_lt b hε
  refine ⟨n, ?_⟩
  have hdist : dist (a n) b < ε := by simpa only [dist_comm] using hn
  change dist (a n).val b.val < ε at hdist
  simpa only [dist_eq_norm] using hdist

end Papers.DixmierSpectra260926319v2.Certificate
