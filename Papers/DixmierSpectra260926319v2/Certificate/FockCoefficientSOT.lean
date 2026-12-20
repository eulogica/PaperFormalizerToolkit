module

public import Toolkit.Foundations.Operator.HilbertWordCoefficientRepresentation
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2DenseCoordinateTopology

/-!
# Strong-operator continuity of the Fock coefficient evaluations

At a fixed input Hilbert space the coefficient representation varies only
on the vacuum. The leading-letter block is constant. Uniform contractivity
of representations also extends evaluation continuity from a dense set
of algebra elements to every element.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.FockCoefficientSOT

open CollapseS2FixedDimensionRepresentationSpace
open Toolkit.Foundations.Operator
open Filter
open scoped Pointwise Topology

variable {I J H A : Type*} [DecidableEq I] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuous_wordCoefficientRepresentation_eval
    (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ)
    (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ))
    (a : A) (v : WordHilbertSum I H) :
    @Continuous (RepOn A H) (WordHilbertSum I H) (pointwiseSOTTopology A H)
      inferInstance (fun π => wordCoefficientRepresentation e π ρ a v) := by
  letI : TopologicalSpace (RepOn A H) := pointwiseSOTTopology A H
  let E₀ : H →L[ℂ] WordHilbertSum I H := wordEmptyEmbedding
  let E₁ : HilbertSumL2 (I × List I) H →L[ℂ] WordHilbertSum I H :=
    wordNonemptyEmbedding
  have h : Continuous (fun π : RepOn A H => π a (E₀.adjoint v)) :=
    continuous_pointwiseSOTEval A H a (E₀.adjoint v)
  change Continuous (fun π : RepOn A H =>
    E₀ (π a (E₀.adjoint v)) + E₁ (wordLeadingRepresentation e ρ a (E₁.adjoint v)))
  exact (E₀.continuous.comp h).add continuous_const

theorem continuous_representation_eval_of_dense
    {X D L : Type*} [TopologicalSpace X] [CStarAlgebra D]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (P : X → RepOn D L) {S : Set D} (hS : Dense S)
    (h : ∀ a ∈ S, ∀ v : L, Continuous (fun x => P x a v)) (a : D) (v : L) :
    Continuous (fun x => P x a v) := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε, hε, hball⟩ := Metric.uniformity_basis_dist.mem_uniformity_iff.mp hu
  let C : ℝ := ‖v‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨b, hb, hab⟩ := hS.exists_dist_lt a (div_pos hε hC)
  refine ⟨fun x => P x b v, h b hb v, fun x => hball (P x a v) (P x b v) ?_⟩
  have hd : dist (P x a v) (P x b v) ≤ dist a b * ‖v‖ := by
    rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_apply, ← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        (NonUnitalStarAlgHom.norm_apply_le (P x).toNonUnitalStarAlgHom _)
        (norm_nonneg _))
  calc
    dist (P x a v) (P x b v) ≤ dist a b * ‖v‖ := hd
    _ ≤ dist a b * C :=
      mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) dist_nonneg
    _ < ε / C * C := mul_lt_mul_of_pos_right hab hC
    _ = ε := div_mul_cancel₀ _ hC.ne'

theorem continuous_representation_eval_mul
    {X D L : Type*} [TopologicalSpace X] [CStarAlgebra D]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (P : X → RepOn D L) (a b : D)
    (ha : ∀ v : L, Continuous (fun x => P x a v))
    (hb : ∀ v : L, Continuous (fun x => P x b v)) (v : L) :
    Continuous (fun x => P x (a * b) v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun y => P y (a * b) v) (𝓝 x) (𝓝 (P x (a * b) v))
  simp only [map_mul, mul_apply_eq_comp]
  apply Metric.tendsto_nhds.2
  intro ε hε
  let C : ℝ := ‖a‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hε₂ : 0 < ε / 2 := by positivity
  have hB : ∀ᶠ y in 𝓝 x, dist (P y b v) (P x b v) < ε / 2 / C :=
    Metric.tendsto_nhds.1 (hb v).continuousAt _ (div_pos hε₂ hC)
  have hA : ∀ᶠ y in 𝓝 x, dist (P y a (P x b v)) (P x a (P x b v)) < ε / 2 :=
    Metric.tendsto_nhds.1 (ha (P x b v)).continuousAt _ hε₂
  filter_upwards [hA, hB] with y hAy hBy
  have hfirst : dist (P y a (P y b v)) (P y a (P x b v)) ≤ ε / 2 := by
    calc
      dist (P y a (P y b v)) (P y a (P x b v)) ≤ ‖a‖ * dist (P y b v) (P x b v) := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right
            (NonUnitalStarAlgHom.norm_apply_le (P y).toNonUnitalStarAlgHom a)
            (norm_nonneg _))
      _ ≤ C * dist (P y b v) (P x b v) :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) dist_nonneg
      _ ≤ C * (ε / 2 / C) := mul_le_mul_of_nonneg_left hBy.le hC.le
      _ = ε / 2 := by rw [mul_comm, div_mul_cancel₀ _ hC.ne']
  calc
    dist (P y a (P y b v)) (P x a (P x b v)) ≤
        dist (P y a (P y b v)) (P y a (P x b v)) +
          dist (P y a (P x b v)) (P x a (P x b v)) := dist_triangle _ _ _
    _ < ε := by linarith

theorem continuous_representation_eval_of_starGenerators
    {X D L : Type*} [TopologicalSpace X] [CStarAlgebra D]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (P : X → RepOn D L) {S : Set D} (hS : Dense (StarAlgebra.adjoin ℂ S : Set D))
    (h : ∀ a ∈ S, ∀ v : L, Continuous (fun x => P x a v))
    (hstar : ∀ a ∈ S, ∀ v : L, Continuous (fun x => P x (star a) v))
    (a : D) (v : L) : Continuous (fun x => P x a v) := by
  apply continuous_representation_eval_of_dense P hS _ a v
  intro b hb
  change b ∈ Algebra.adjoin ℂ (S ∪ star S) at hb
  induction hb using Algebra.adjoin_induction with
  | mem c hc =>
    rcases hc with hc | hc
    · exact h c hc
    · intro w
      have hc' : star c ∈ S := by simpa using hc
      simpa only [star_star] using hstar (star c) hc' w
  | algebraMap c =>
    intro w
    simpa only [AlgHomClass.commutes, ContinuousLinearMap.algebraMap_apply] using
      (continuous_const : Continuous (fun _ : X => c • w))
  | add c d hc hd hc' hd' =>
    intro w
    simp only [map_add, add_apply]
    exact continuous_add.comp ((hc' w).prodMk (hd' w))
  | mul c d hc hd hc' hd' =>
    exact continuous_representation_eval_mul P c d hc' hd'

#print axioms continuous_wordCoefficientRepresentation_eval
#print axioms continuous_representation_eval_of_starGenerators

end Papers.DixmierSpectra260926319v2.Certificate.FockCoefficientSOT
