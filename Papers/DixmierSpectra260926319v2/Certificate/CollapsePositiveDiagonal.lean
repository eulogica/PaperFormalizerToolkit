module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseAFTraceAveraging
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# Averaging from a positive approximate diagonal

A positive approximate diagonal of a unital C*-algebra D consists of tensors r = Σ xⱼ* ⊗ xⱼ in
D ⊗ D with Σ ‖xⱼ‖² ≤ 1 for which Σ xⱼ* xⱼ is close to 1 and a·r - r·a is small in the projective
norm, for a in a given finite set. By a theorem of Haagerup, which is not proved here, every unital
nuclear C*-algebra has one.

If D is separable and has a positive approximate diagonal, then D has an averaging in the sense of
the collapse theorem. The elements xⱼ are normalised with the inverse square root of Σ xⱼ* xⱼ.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter TopologicalSpace
open scoped TensorProduct Topology
open Toolkit.Foundations.Operator.Schatten
open CollapseS2FixedDimensionRepresentationSpace

universe u

/-- [A tensor](hyp:t) has [projective norm below ε](goal): it is a finite sum of elementary tensors
yᵢ ⊗ zᵢ with Σ ‖yᵢ‖‖zᵢ‖ < ε. -/
def ProjectiveNormLT {D : Type u} [CStarAlgebra D] (t : D ⊗[ℂ] D) (ε : ℝ) : Prop :=
  ∃ (m : ℕ) (y z : Fin m → D), t = ∑ i, y i ⊗ₜ[ℂ] z i ∧ ∑ i, ‖y i‖ * ‖z i‖ < ε

/-- **A positive approximate diagonal** of [a unital C*-algebra](hyp:D): [for a finite set F and
ε > 0 there are finitely many elements xⱼ with Σ ‖xⱼ‖² ≤ 1 such that Σ xⱼ* xⱼ has distance less than
ε from 1 and the tensor Σ axⱼ* ⊗ xⱼ - Σ xⱼ* ⊗ xⱼa has projective norm below ε for every a in
F](goal). -/
def HasPositiveApproximateDiagonal (D : Type u) [CStarAlgebra D] : Prop :=
  ∀ (F : Finset D) (ε : ℝ), 0 < ε → ∃ (k : ℕ) (x : Fin k → D), ∑ j, ‖x j‖ ^ 2 ≤ 1 ∧
    ‖∑ j, star (x j) * x j - 1‖ < ε ∧ ∀ a ∈ F, ProjectiveNormLT
      (∑ j, (a * star (x j)) ⊗ₜ[ℂ] x j - ∑ j, star (x j) ⊗ₜ[ℂ] (x j * a)) ε

/-- **The normalising factor.** For [a selfadjoint element s](hyp:hs) at [distance less than 1/2
from 1](hyp:h) [there is a selfadjoint q with qsq = 1 and ‖q - 1‖ ≤ 2‖s - 1‖](goal). -/
theorem exists_normalising_factor {D : Type u} [CStarAlgebra D] {s : D} (hs : IsSelfAdjoint s)
    (h : ‖s - 1‖ < 1 / 2) : ∃ q : D, IsSelfAdjoint q ∧ q * s * q = 1 ∧ ‖q - 1‖ ≤ 2 * ‖s - 1‖ := by
  have hspec (t : ℝ) (ht : t ∈ spectrum ℝ s) : |t - 1| ≤ ‖s - 1‖ := by
    have h1 := norm_apply_le_norm_cfc (fun t : ℝ ↦ t - 1) s ht
    rwa [cfc_sub (fun t : ℝ ↦ t) (fun _ ↦ 1) s, cfc_id' ℝ s, cfc_const_one ℝ s,
      Real.norm_eq_abs] at h1
  have hpos (t : ℝ) (ht : t ∈ spectrum ℝ s) : 1 / 2 < t := by
    have h1 := (abs_lt.mp ((hspec t ht).trans_lt h)).1
    linarith
  let f (t : ℝ) : ℝ := (√t)⁻¹
  have hf : ContinuousOn f (spectrum ℝ s) := Real.continuous_sqrt.continuousOn.inv₀ fun t ht ↦
    (Real.sqrt_pos.mpr (by linarith [hpos t ht])).ne'
  refine ⟨cfc f s, cfc_predicate f s, ?_, ?_⟩
  · have h1 : cfc (fun t ↦ f t * t) s = cfc f s * s := by
      rw [cfc_mul f (fun t ↦ t) s hf continuousOn_id, cfc_id' ℝ s]
    rw [← h1, ← cfc_mul (fun t ↦ f t * t) f s (hf.mul continuousOn_id) hf, ← cfc_const_one ℝ s]
    refine cfc_congr fun t ht ↦ ?_
    have h2 : 0 < t := by linarith [hpos t ht]
    have h3 : √t ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
    change (√t)⁻¹ * t * (√t)⁻¹ = 1
    calc (√t)⁻¹ * t * (√t)⁻¹ = (√t)⁻¹ * (√t * √t) * (√t)⁻¹ := by rw [Real.mul_self_sqrt h2.le]
      _ = 1 := by field_simp
  · have h1 : cfc f s - 1 = cfc (fun t ↦ f t - 1) s := by
      rw [cfc_sub f (fun _ ↦ 1) s hf continuousOn_const, cfc_const_one ℝ s]
    rw [h1]
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    have h2 := hpos t ht
    have h3 : 0 < √t := Real.sqrt_pos.mpr (by linarith)
    have h4 : √t * √t = t := Real.mul_self_sqrt (by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hspec t ht) zero_le_two)
    have h5 : f t - 1 = (1 - √t) * (√t)⁻¹ := by
      change (√t)⁻¹ - 1 = _
      field_simp
    have h6 : t - 1 = (√t - 1) * (√t + 1) := by linear_combination -h4
    rw [Real.norm_eq_abs, h5, h6, abs_mul, abs_mul, abs_sub_comm 1, abs_of_pos (inv_pos.mpr h3),
      abs_of_pos (show 0 < √t + 1 by linarith), ← mul_assoc, mul_comm (2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [inv_le_iff_one_le_mul₀ h3]
    nlinarith

section Sandwich

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H]

/-- [The norm of ATB is at most ‖A‖‖B‖‖T‖](goal) in trace norm. -/
theorem norm_traceSandwich_le (A B : BoundedOperator H) (T : Schatten1 H) :
    ‖traceSandwich A B T‖ ≤ ‖A‖ * ‖B‖ * ‖T‖ := by
  refine ((traceData H).leftMultiply_bound A _).trans ?_
  calc ‖A‖ * ‖(traceData H).rightMultiply T B‖ ≤ ‖A‖ * (‖T‖ * ‖B‖) :=
        mul_le_mul_of_nonneg_left ((traceData H).rightMultiply_bound T B) (norm_nonneg _)
    _ = ‖A‖ * ‖B‖ * ‖T‖ := by ring

end Sandwich

/-- **Averaging from a positive approximate diagonal.** [A separable unital C*-algebra with a
positive approximate diagonal](hyp:hD) [has an averaging](goal). -/
theorem HasPositiveApproximateDiagonal.hasTraceAveraging {D : Type u} [CStarAlgebra D]
    [SeparableSpace D] (hD : HasPositiveApproximateDiagonal D) : HasTraceAveraging D := by
  classical
  obtain ⟨d, hd⟩ := exists_dense_seq D
  let F (n : ℕ) : Finset D := (Finset.range (n + 1)).image d ∪
    (Finset.range (n + 1)).image fun i ↦ star (d i)
  let ε (n : ℕ) : ℝ := min (1 / 2) (1 / ((n : ℝ) + 1))
  have hε (n : ℕ) : 0 < ε n := lt_min one_half_pos Nat.one_div_pos_of_nat
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hε n).le) (fun n ↦ min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose k x hx1 hx2 hx3 using fun n ↦ hD (F n) (ε n) (hε n)
  let s (n : ℕ) : D := ∑ j, star (x n j) * x n j
  have hs (n : ℕ) : IsSelfAdjoint (s n) :=
    isSelfAdjoint_sum _ fun j _ ↦ IsSelfAdjoint.star_mul_self (x n j)
  choose q hq hqs hq1 using fun n ↦ exists_normalising_factor (hs n)
    ((hx2 n).trans_le (min_le_left _ _))
  refine hasTraceAveraging_of_commutators (fun n j ↦ x n j * q n) (fun n ↦ ?_)
    (S := Set.range d ∪ Set.range fun i ↦ star (d i)) ?_ ?_ ?_
  · rw [← hqs n, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [star_mul, (hq n).star_eq, mul_assoc, mul_assoc, mul_assoc]
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl ⟨i, (star_star _).symm⟩
  · refine eq_top_iff.mpr fun y _ ↦ ?_
    refine closure_mono (fun z hz ↦ ?_) (hd y)
    exact StarAlgebra.subset_adjoin ℂ _ (Or.inl hz)
  · intro H _ _ _ _ _ π a ha T
    have hπ (y : D) : ‖π y‖ ≤ ‖y‖ := NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom y
    have haF : ∀ᶠ n in atTop, a ∈ F n := by
      rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (eventually_ge_atTop i).mono fun n hn ↦ Finset.mem_union_left _
          (Finset.mem_image_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
      · exact (eventually_ge_atTop i).mono fun n hn ↦ Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun i ↦ star (d i))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
    let R : Schatten1 H := traceCommutator (π a) T
    let L (n : ℕ) (V : Schatten1 H) : Schatten1 H :=
      ∑ j, traceSandwich (π (x n j)) (star (π (x n j))) V
    have hLsub (n : ℕ) (V W : Schatten1 H) : L n V = L n (V - W) + L n W := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← traceSandwichCLM_apply, ← traceSandwichCLM_apply, ← traceSandwichCLM_apply, ← map_add,
        sub_add_cancel]
    have hL (n : ℕ) (V : Schatten1 H) : ‖L n V‖ ≤ ‖V‖ := by
      calc ‖L n V‖ ≤ ∑ j, ‖traceSandwich (π (x n j)) (star (π (x n j))) V‖ := norm_sum_le _ _
        _ ≤ ∑ j, ‖x n j‖ ^ 2 * ‖V‖ := Finset.sum_le_sum fun j _ ↦ by
            refine (norm_traceSandwich_le _ _ _).trans ?_
            rw [norm_star, ← sq]
            have := hπ (x n j)
            gcongr
        _ = (∑ j, ‖x n j‖ ^ 2) * ‖V‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ‖V‖ := mul_le_mul_of_nonneg_right (hx1 n) (norm_nonneg _)
        _ = ‖V‖ := one_mul _
    -- The average of the commutator without the normalising factor.
    have hR (n : ℕ) (hn : a ∈ F n) : ‖L n R‖ ≤ ε n * ‖T‖ := by
      obtain ⟨m, y, z, ht, hyz⟩ := hx3 n a hn
      let A : BoundedOperator H := (traceData H).toOperator T
      let γ : D ⊗[ℂ] D →ₗ[ℂ] BoundedOperator H := TensorProduct.lift
        (LinearMap.mk₂ ℂ (fun y z : D ↦ π z * A * π y)
          (fun y y' z ↦ by rw [map_add, mul_add])
          (fun r y z ↦ by rw [map_smul, mul_smul_comm])
          (fun y z z' ↦ by rw [map_add, add_mul, add_mul])
          (fun r y z ↦ by rw [map_smul, smul_mul_assoc, smul_mul_assoc]))
      have hγ (y z : D) : γ (y ⊗ₜ z) = π z * A * π y := rfl
      have h1 := congrArg γ ht
      simp only [map_sub, map_sum, hγ, map_mul, map_star] at h1
      have h2 : L n R = -∑ i, traceSandwich (π (z i)) (π (y i)) T := by
        apply (traceData H).injective
        rw [map_neg, map_sum, map_sum]
        have h3 (j : Fin (k n)) : (traceData H).toOperator
            (traceSandwich (π (x n j)) (star (π (x n j))) R) =
            π (x n j) * π a * A * star (π (x n j)) - π (x n j) * A * (π a * star (π (x n j))) := by
          rw [traceSandwich_operator, traceCommutator_operator]
          change π (x n j) * ((π a * A - A * π a) * star (π (x n j))) = _
          simp only [mul_sub, sub_mul, mul_assoc]
        have h4 (i : Fin m) : (traceData H).toOperator (traceSandwich (π (z i)) (π (y i)) T) =
            π (z i) * A * π (y i) := by
          rw [traceSandwich_operator]
          rfl
        simp only [h3, h4]
        rw [← h1, Finset.sum_sub_distrib, neg_sub]
      rw [h2, norm_neg]
      calc _ ≤ ∑ i, ‖traceSandwich (π (z i)) (π (y i)) T‖ := norm_sum_le _ _
        _ ≤ ∑ i, ‖y i‖ * ‖z i‖ * ‖T‖ := Finset.sum_le_sum fun i _ ↦ by
            refine (norm_traceSandwich_le _ _ _).trans ?_
            rw [mul_comm ‖y i‖]
            have h5 := hπ (z i)
            have h6 := hπ (y i)
            gcongr
        _ = (∑ i, ‖y i‖ * ‖z i‖) * ‖T‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ ε n * ‖T‖ := mul_le_mul_of_nonneg_right hyz.le (norm_nonneg _)
    -- The normalising factors tend to 1.
    have hAvg (n : ℕ) : traceFiniteMatrixAverage 1 (fun j ↦ π (x n j * q n)) R =
        L n (traceSandwich (π (q n)) (π (q n)) R) := by
      rw [traceFiniteMatrixAverage, Nat.cast_one, inv_one, one_smul, sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [traceSandwichCLM_apply]
      apply (traceData H).injective
      rw [traceSandwich_operator, traceSandwich_operator, traceSandwich_operator, map_mul, star_mul,
        ← map_star π (q n), (hq n).star_eq]
      rfl
    have hqn (n : ℕ) : ‖traceSandwich (π (q n)) (π (q n)) R - R‖ ≤ 6 * ε n * ‖R‖ := by
      have h1 : ‖q n - 1‖ ≤ 2 * ε n :=
        (hq1 n).trans (mul_le_mul_of_nonneg_left (hx2 n).le zero_le_two)
      have h2 : ‖π (q n)‖ ≤ 2 := by
        have h3 : ε n ≤ 1 / 2 := min_le_left _ _
        calc ‖π (q n)‖ = ‖π (q n - 1) + 1‖ := by rw [map_sub, map_one, sub_add_cancel]
          _ ≤ ‖π (q n - 1)‖ + ‖(1 : BoundedOperator H)‖ := norm_add_le _ _
          _ ≤ 2 * ε n + 1 := add_le_add ((hπ _).trans h1) ContinuousLinearMap.norm_id_le
          _ ≤ 2 := by linarith
      have h4 : traceSandwich (π (q n)) (π (q n)) R - R =
          traceSandwich (π (q n - 1)) (π (q n)) R +
            (traceData H).rightMultiply R (π (q n - 1)) := by
        apply (traceData H).injective
        rw [map_sub, map_add, traceSandwich_operator, traceSandwich_operator,
          (traceData H).rightMultiply_operator, map_sub, map_one]
        change π (q n) * ((traceData H).toOperator R * π (q n)) - (traceData H).toOperator R =
          (π (q n) - 1) * ((traceData H).toOperator R * π (q n)) +
            (traceData H).toOperator R * (π (q n) - 1)
        rw [sub_mul, one_mul, mul_sub, mul_one]
        abel
      rw [h4]
      refine (norm_add_le _ _).trans ?_
      calc _ ≤ ‖π (q n - 1)‖ * ‖π (q n)‖ * ‖R‖ + ‖R‖ * ‖π (q n - 1)‖ :=
            add_le_add (norm_traceSandwich_le _ _ _) ((traceData H).rightMultiply_bound _ _)
        _ ≤ (2 * ε n) * 2 * ‖R‖ + ‖R‖ * (2 * ε n) := by
            have h5 := (hπ (q n - 1)).trans h1
            have h6 := (hε n).le
            gcongr
        _ = 6 * ε n * ‖R‖ := by ring
    have hLim : Tendsto (fun n ↦ 6 * ε n * ‖R‖ + ε n * ‖T‖) atTop (𝓝 0) := by
      have h1 := ((hε0.const_mul 6).mul_const ‖R‖).add (hε0.mul_const ‖T‖)
      rwa [mul_zero, zero_mul, zero_mul, add_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) (haF.mono fun n hn ↦ ?_) hLim
    rw [hAvg, hLsub n _ R]
    exact (norm_add_le _ _).trans (add_le_add ((hL n _).trans (hqn n)) (hR n hn))

end Papers.DixmierSpectra260926319v2.Certificate
