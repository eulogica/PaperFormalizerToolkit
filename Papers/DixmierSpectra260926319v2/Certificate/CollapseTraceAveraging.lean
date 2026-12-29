module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseMatrixAverageContraction
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrreducibleRepresentationGDelta
public import Toolkit.Foundations.Operator.SchurLemma
public import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Averages of density operators over an irreducible representation

An averaging of a unital C*-algebra D is a sequence of finite families bₙⱼ of elements of D with
Σⱼ bₙⱼ* bₙⱼ = 1 such that in every irreducible representation π of D the averages
Σⱼ π(bₙⱼ) T π(bₙⱼ)* of a trace-class operator T of trace zero tend to zero in trace norm. This is
the hypothesis on the target algebra in the collapse theorem.

The averages of trace-zero operators tend to zero as soon as the averages of the commutators
π(a)T - Tπ(a) do for all a in a generating set. By trace duality, a bounded functional on the trace
class that vanishes on these commutators is given by an operator in the commutant of π(D), so it is
a multiple of the trace.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter
open scoped Topology
open Toolkit.Foundations.Operator.Schatten
open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2IrreducibleRepresentationGDelta

universe u v w

section Commutators

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

/-- The commutator of [a bounded operator](hyp:a) with [a trace-class operator](hyp:T). -/
noncomputable def traceCommutator (a : BoundedOperator H) (T : Schatten1 H) : Schatten1 H :=
  (traceData H).leftMultiply a T - (traceData H).rightMultiply T a

/-- [An operator whose trace pairing vanishes on all commutators with a](hyp:h) [commutes with
a](goal). -/
theorem commute_of_pairing_traceCommutator {X a : BoundedOperator H}
    (h : ∀ T, (palmer_theorem_9_1_39 H).pairing X (traceCommutator a T) = 0) : X * a = a * X := by
  let P := (palmer_theorem_9_1_39 H).pairing
  have hP (B : BoundedOperator H) (T : Schatten1 H) :
      P B T = (traceData H).trace ((traceData H).rightMultiply T B) :=
    (palmer_theorem_9_1_39 H).pairing_eq B T
  apply P.injective
  apply ContinuousLinearMap.ext
  intro T
  have h1 := h T
  rw [traceCommutator, map_sub, sub_eq_zero] at h1
  change P X _ = P X _ at h1
  rw [hP, hP] at h1
  have h2 : (traceData H).rightMultiply ((traceData H).leftMultiply a T) X =
      (traceData H).leftMultiply a ((traceData H).rightMultiply T X) := by
    apply (traceData H).injective
    simp only [(traceData H).rightMultiply_operator, (traceData H).leftMultiply_operator]
    rfl
  have h3 (B C : BoundedOperator H) : (traceData H).rightMultiply ((traceData H).rightMultiply T B)
      C = (traceData H).rightMultiply T (B * C) := by
    apply (traceData H).injective
    simp only [(traceData H).rightMultiply_operator]
    rfl
  rw [h2, (traceData H).trace_bounded_cyclic, h3, h3] at h1
  rw [hP, hP]
  exact h1

/-- **Averages of trace-zero operators.** Let [S be a set of bounded operators whose commutant
consists of scalars](hyp:hS), and let [contractions of the trace class](hyp:hContract) [tend to
zero on all commutators with members of S](hyp:hComm). Then [they tend to zero](goal) on [every
trace-class operator of trace zero](hyp:hT). -/
theorem tendsto_average_of_trace_eq_zero {S : Set (BoundedOperator H)}
    (hS : ∀ X : BoundedOperator H, (∀ a ∈ S, X * a = a * X) → ∃ c : ℂ, X = c • 1)
    (avg : ℕ → Schatten1 H →L[ℂ] Schatten1 H) (hContract : ∀ n T, ‖avg n T‖ ≤ ‖T‖)
    (hComm : ∀ a ∈ S, ∀ T, Tendsto (fun n ↦ ‖avg n (traceCommutator a T)‖) atTop (𝓝 0))
    {T : Schatten1 H} (hT : (traceData H).trace T = 0) :
    Tendsto (fun n ↦ ‖avg n T‖) atTop (𝓝 0) := by
  let V : Submodule ℂ (Schatten1 H) :=
    { carrier := {T | Tendsto (fun n ↦ ‖avg n T‖) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := fun {A B} hA hB ↦ by
        have h : Tendsto (fun n ↦ ‖avg n A‖ + ‖avg n B‖) atTop (𝓝 0) := by
          simpa using Tendsto.add hA hB
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h
        rw [map_add]
        exact norm_add_le _ _
      smul_mem' := fun c A hA ↦ by
        have h : Tendsto (fun n ↦ ‖c‖ * ‖avg n A‖) atTop (𝓝 0) := by
          simpa using Tendsto.const_mul ‖c‖ hA
        refine h.congr fun n ↦ ?_
        rw [map_smul, norm_smul] }
  have hV : IsClosed (V : Set (Schatten1 H)) := by
    refine isClosed_of_closure_subset fun A hA ↦ ?_
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨B, hB, hAB⟩ := Metric.mem_closure_iff.mp hA (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (show Tendsto _ _ _ from hB) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_0_eq_abs, abs_norm] at h1 ⊢
    calc ‖avg n A‖ = ‖avg n (A - B) + avg n B‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖avg n (A - B)‖ + ‖avg n B‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add ((hContract n _).trans_lt (by rwa [← dist_eq_norm])) h1
      _ = ε := add_halves ε
  by_contra hTV
  let _ : IsClosed (V : Set (Schatten1 H)) := hV
  have h0 : ‖V.mkQL T‖ ≠ 0 := fun h ↦
    hTV ((Submodule.Quotient.mk_eq_zero V).mp (norm_eq_zero.mp h))
  obtain ⟨g, _, hg⟩ := exists_dual_vector ℂ (V.mkQL T) h0
  obtain ⟨X, hX⟩ := (palmer_theorem_9_1_39 H).pairing_surjective (g.comp V.mkQL)
  obtain ⟨c, rfl⟩ := hS X fun a ha ↦ commute_of_pairing_traceCommutator fun A ↦ by
    rw [hX]
    have h1 : V.mkQL (traceCommutator a A) = 0 :=
      (Submodule.Quotient.mk_eq_zero V).mpr (hComm a ha A)
    rw [ContinuousLinearMap.comp_apply, h1, map_zero]
  have h2 : g (V.mkQL T) = 0 := by
    have h3 := congrArg (fun f ↦ f T) hX
    have h4 : (traceData H).rightMultiply T 1 = T := by
      apply (traceData H).injective
      rw [(traceData H).rightMultiply_operator]
      rfl
    rw [map_smul, smul_apply, (palmer_theorem_9_1_39 H).pairing_eq, h4, hT,
      smul_zero] at h3
    exact h3.symm
  rw [h2] at hg
  exact h0 (Complex.ofReal_eq_zero.mp hg.symm)

end Commutators

/-- **An averaging of a unital C*-algebra**: [there are finite families of elements](goal) of
[D](hyp:D) whose averages in each irreducible representation preserve the trace and tend to zero in
trace norm on every trace-class operator of trace zero. -/
def HasTraceAveraging (D : Type u) [CStarAlgebra D] : Prop :=
  ∃ (N : ℕ → ℕ) (b : ∀ n, Fin (N n) → D), (∀ n, ∑ j, star (b n j) * b n j = 1) ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [SecondCountableTopology H] [Nontrivial H] (π : RepOn D H), IsIrreducibleRep π →
      ∀ T : Schatten1 H, (traceData H).trace T = 0 →
        Tendsto (fun n ↦ ‖traceFiniteMatrixAverage 1 (fun j ↦ π (b n j)) T‖) atTop (𝓝 0)

theorem sum_star_mul_self_map {D : Type u} [CStarAlgebra D] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {κ : Type w} [Fintype κ] {b : κ → D}
    (hb : ∑ j, star (b j) * b j = 1) (π : RepOn D H) :
    ∑ j, star (π (b j)) * π (b j) = ((1 : ℕ) : ℂ) • (1 : BoundedOperator H) := by
  rw [Nat.cast_one, one_smul, ← map_one π, ← hb, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_star]

/-- **Criterion for an averaging.** Let [finite families of elements of D be normalised](hyp:hb),
and let [S be a self-adjoint set](hyp:hStar) [that generates D](hyp:hGen). If [the averages of the
commutators with the members of S tend to zero in every irreducible
representation](hyp:hComm), then [D has an averaging](goal). -/
theorem hasTraceAveraging_of_commutators {D : Type u} [CStarAlgebra D] {κ : ℕ → Type w}
    [∀ n, Fintype (κ n)] (b : ∀ n, κ n → D) (hb : ∀ n, ∑ j, star (b n j) * b n j = 1)
    {S : Set D} (hStar : ∀ a ∈ S, star a ∈ S)
    (hGen : (StarAlgebra.adjoin ℂ S).topologicalClosure = ⊤)
    (hComm : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [SecondCountableTopology H] [Nontrivial H] (π : RepOn D H), ∀ a ∈ S, ∀ T : Schatten1 H,
      Tendsto (fun n ↦ ‖traceFiniteMatrixAverage 1 (fun j ↦ π (b n j)) (traceCommutator (π a) T)‖)
        atTop (𝓝 0)) :
    HasTraceAveraging D := by
  let e (n : ℕ) : Fin (Fintype.card (κ n)) ≃ κ n := (Fintype.equivFin (κ n)).symm
  refine ⟨fun n ↦ Fintype.card (κ n), fun n j ↦ b n (e n j), fun n ↦ ?_, ?_⟩
  · rw [← hb n]
    exact (e n).sum_comp fun j ↦ star (b n j) * b n j
  · intro H _ _ _ _ _ π hπ T hT
    have hAvg (n : ℕ) : traceFiniteMatrixAverage 1 (fun j ↦ π (b n (e n j))) =
        traceFiniteMatrixAverage 1 (fun j ↦ π (b n j)) := by
      unfold traceFiniteMatrixAverage
      rw [(e n).sum_comp fun j ↦ traceSandwichCLM (π (b n j)) (star (π (b n j)))]
    simp only [hAvg]
    refine tendsto_average_of_trace_eq_zero (S := π '' S) (fun X hX ↦ ?_)
      (fun n ↦ traceFiniteMatrixAverage 1 fun j ↦ π (b n j))
      (fun n T ↦ norm_traceFiniteMatrixAverage_le one_ne_zero _ (sum_star_mul_self_map (hb n) π) T)
      ?_ hT
    · refine Toolkit.Foundations.Operator.exists_eq_smul_one_of_commute (fun a : D ↦ π a) hπ
        (fun a ↦ ⟨star a, (map_star π a).symm⟩) X fun a ↦ ?_
      -- The elements whose images commute with X and X* form a closed star subalgebra.
      let Z : StarSubalgebra ℂ (BoundedOperator H) := StarSubalgebra.centralizer ℂ {X}
      have h1 : StarAlgebra.adjoin ℂ S ≤ Z.comap π := by
        refine StarAlgebra.adjoin_le fun s hs ↦ ?_
        change π s ∈ Z
        rw [StarSubalgebra.mem_centralizer_iff]
        rintro _ rfl
        refine ⟨hX _ ⟨s, hs, rfl⟩, ?_⟩
        have h2 := congrArg star (hX _ ⟨star s, hStar s hs, rfl⟩)
        rw [star_mul, star_mul, map_star, star_star] at h2
        exact h2.symm
      have h3 : IsClosed (Z.comap π : Set D) := by
        have h4 : IsClosed (Z : Set (BoundedOperator H)) := by
          have h5 : (Z : Set (BoundedOperator H)) =
              {Y | X * Y = Y * X} ∩ {Y | star X * Y = Y * star X} := by
            ext Y
            change Y ∈ StarSubalgebra.centralizer ℂ {X} ↔ _
            rw [StarSubalgebra.mem_centralizer_iff]
            simp
          rw [h5]
          exact (isClosed_eq (continuous_const.mul continuous_id)
            (continuous_id.mul continuous_const)).inter
            (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
        have h6 : Continuous π := by
          let _ := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
            (F := D →⋆ₙₐ[ℂ] BoundedOperator H)
          exact map_continuous π.toNonUnitalStarAlgHom
        exact h4.preimage h6
      have h7 : a ∈ (StarAlgebra.adjoin ℂ S).topologicalClosure := by
        rw [hGen]
        exact StarSubalgebra.mem_top
      have h8 : π a ∈ Z := StarSubalgebra.topologicalClosure_minimal h1 h3 h7
      exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp h8 X rfl).1
    · rintro _ ⟨a, ha, rfl⟩ A
      exact hComm H π a ha A

end Papers.DixmierSpectra260926319v2.Certificate
