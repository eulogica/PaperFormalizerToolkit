module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseAmenableGroupAveraging
public import Toolkit.Foundations.Operator.FiniteDimensionalAverage

/-!
# The averaging of an AF algebra

Let D be a separable unital C*-algebra in which every finite set can be approximated by a unital
finite-dimensional star subalgebra. The closure of an increasing union of such subalgebras is an
example. Then D has an averaging in the sense of the collapse theorem.

For a finite-dimensional subalgebra E the average over its unitary group is given by finitely many
unitaries uᵢ of E and weights cᵢ, as T ↦ Σ cᵢ π(uᵢ)* T π(uᵢ). It kills the commutators of T with the
elements of π(E). An increasingly good sequence of subalgebras gives the averaging.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter TopologicalSpace
open scoped TensorProduct Topology
open Toolkit.Foundations.Operator.Schatten
open CollapseS2FixedDimensionRepresentationSpace

universe u

section Commutators

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H]

/-- The commutator of a with T is [bounded by 2‖a‖‖T‖](goal) in trace norm. -/
theorem norm_traceCommutator_le (a : BoundedOperator H) (T : Schatten1 H) :
    ‖traceCommutator a T‖ ≤ 2 * ‖a‖ * ‖T‖ := by
  refine (norm_sub_le _ _).trans ?_
  calc _ ≤ ‖a‖ * ‖T‖ + ‖T‖ * ‖a‖ := add_le_add ((traceData H).leftMultiply_bound a T)
        ((traceData H).rightMultiply_bound T a)
    _ = 2 * ‖a‖ * ‖T‖ := by ring

theorem traceCommutator_operator (a : BoundedOperator H) (T : Schatten1 H) :
    (traceData H).toOperator (traceCommutator a T) =
      a * (traceData H).toOperator T - (traceData H).toOperator T * a := by
  rw [traceCommutator, map_sub, (traceData H).leftMultiply_operator,
    (traceData H).rightMultiply_operator]
  rfl

end Commutators

/-- **Averaging over a finite-dimensional subalgebra.** For [a unital finite-dimensional star
subalgebra E of D](hyp:E) [there is a normalised finite family in D whose averages in every
representation kill the commutators with the elements of E](goal). -/
theorem exists_finiteDimensional_average {D : Type u} [CStarAlgebra D] (E : StarSubalgebra ℂ D)
    [FiniteDimensional ℂ E] :
    ∃ (κ : Type) (_ : Fintype κ) (b : κ → D), ∑ j, star (b j) * b j = 1 ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [SecondCountableTopology H] (π : RepOn D H), ∀ a ∈ E, ∀ T : Schatten1 H,
        traceFiniteMatrixAverage 1 (fun j ↦ π (b j)) (traceCommutator (π a) T) = 0 := by
  have hE : IsClosed (E : Set D) := by
    have : FiniteDimensional ℂ E.toSubalgebra.toSubmodule := ‹FiniteDimensional ℂ E›
    exact Submodule.closed_of_finiteDimensional E.toSubalgebra.toSubmodule
  let _ : CStarAlgebra E := StarSubalgebra.cstarAlgebra E (h_closed := hE)
  obtain ⟨κ, _, c, u, hc, hc1, hu⟩ := Toolkit.Foundations.Operator.exists_unitary_average E
  have hsq (i : κ) : ((√(c i) : ℝ) : ℂ) * ((√(c i) : ℝ) : ℂ) = (c i : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hc i)]
  have hr (i : κ) : star ((√(c i) : ℝ) : ℂ) = ((√(c i) : ℝ) : ℂ) := Complex.conj_ofReal _
  let v (i : κ) : D := ((u i : E) : D)
  have hv (i : κ) : v i * star (v i) = 1 := congrArg (Subtype.val : E → D) (u i).property.2
  refine ⟨κ, inferInstance, fun i ↦ ((√(c i) : ℝ) : ℂ) • star (v i), ?_, ?_⟩
  · have h1 (i : κ) : star (((√(c i) : ℝ) : ℂ) • star (v i)) * (((√(c i) : ℝ) : ℂ) • star (v i)) =
        (c i : ℂ) • (1 : D) := by
      rw [star_smul, star_star, smul_mul_smul_comm, hv, hr, hsq]
    simp only [h1]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hc1, Complex.ofReal_one, one_smul]
  · intro H _ _ _ _ π a ha T
    let S : BoundedOperator H := (traceData H).toOperator T
    -- The bilinear map x ⊗ y ↦ π(x) T π(y) turns the identity in the tensor product into operators.
    let β : E ⊗[ℂ] E →ₗ[ℂ] BoundedOperator H := TensorProduct.lift
      (LinearMap.mk₂ ℂ (fun x y : E ↦ π (x : D) * S * π (y : D))
        (fun x y z ↦ by
          change π ((x : D) + y) * S * π z = _
          rw [map_add, add_mul, add_mul])
        (fun r x y ↦ by
          change π (r • (x : D)) * S * π y = _
          rw [map_smul, smul_mul_assoc, smul_mul_assoc])
        (fun x y z ↦ by
          change π x * S * π ((y : D) + z) = _
          rw [map_add, mul_add])
        (fun r x y ↦ by
          change π x * S * π (r • (y : D)) = _
          rw [map_smul, mul_smul_comm]))
    have h1 := congrArg β (hu ⟨a, ha⟩)
    simp only [map_sum, map_smul] at h1
    have h2 (i : κ) : β ((star (u i : E) * (⟨a, ha⟩ : E)) ⊗ₜ (u i : E)) =
        star (π (v i)) * π a * S * π (v i) := by
      change π (star (v i) * a) * S * π (v i) = _
      rw [map_mul, map_star]
    have h3 (i : κ) : β (star (u i : E) ⊗ₜ ((⟨a, ha⟩ : E) * (u i : E))) =
        star (π (v i)) * S * (π a * π (v i)) := by
      change π (star (v i)) * S * π (a * v i) = _
      rw [map_mul, map_star]
    simp only [h2, h3] at h1
    apply (traceData H).injective
    rw [traceFiniteMatrixAverage, Nat.cast_one, inv_one, one_smul, sum_apply, map_sum, map_zero]
    have h4 (i : κ) : (traceData H).toOperator (traceSandwichCLM
        (π (((√(c i) : ℝ) : ℂ) • star (v i))) (star (π (((√(c i) : ℝ) : ℂ) • star (v i))))
        (traceCommutator (π a) T)) =
        (c i : ℂ) • (star (π (v i)) * π a * S * π (v i)) -
          (c i : ℂ) • (star (π (v i)) * S * (π a * π (v i))) := by
      rw [traceSandwichCLM_apply, traceSandwich_operator, traceCommutator_operator, map_smul,
        map_star, star_smul, star_star, hr, ← smul_sub, ← hsq]
      change (((√(c i) : ℝ) : ℂ) • star (π (v i))) *
        ((π a * S - S * π a) * (((√(c i) : ℝ) : ℂ) • π (v i))) = _
      rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul]
      simp only [mul_sub, sub_mul, mul_assoc]
    simp only [h4]
    rw [Finset.sum_sub_distrib, h1, sub_self]

/-- **The averaging of an AF algebra.** [A separable unital C*-algebra in which every finite set is
approximated by a unital finite-dimensional star subalgebra](hyp:hD) [has an averaging](goal). -/
theorem hasTraceAveraging_of_finiteDimensional_approximation {D : Type u} [CStarAlgebra D]
    [SeparableSpace D] (hD : ∀ (F : Finset D) (ε : ℝ), 0 < ε →
      ∃ E : StarSubalgebra ℂ D, FiniteDimensional ℂ E ∧ ∀ a ∈ F, ∃ x ∈ E, ‖a - x‖ < ε) :
    HasTraceAveraging D := by
  classical
  obtain ⟨d, hd⟩ := exists_dense_seq D
  choose E hE hE' using fun n : ℕ ↦ hD ((Finset.range (n + 1)).image d) (1 / ((n : ℝ) + 1))
    Nat.one_div_pos_of_nat
  choose κ hκ b hb hb' using fun n ↦ exists_finiteDimensional_average (E n)
  refine hasTraceAveraging_of_commutators b hb (S := Set.univ) (fun _ _ ↦ trivial) ?_ ?_
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    exact StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (Set.mem_univ x))
  · intro H _ _ _ _ _ π a _ T
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    let δ : ℝ := ε / (4 * (‖T‖ + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨k, hk⟩ := hd.exists_dist_lt a hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨max k m, fun n hn ↦ ?_⟩
    obtain ⟨x, hx, hdx⟩ := hE' n (d k) (Finset.mem_image_of_mem d
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left k m).trans hn))))
    have h1 : ‖a - x‖ < 2 * δ := by
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (add_le_add_left (Nat.cast_le.mpr ((le_max_right k m).trans hn)) 1)
      calc ‖a - x‖ = ‖(a - d k) + (d k - x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖a - d k‖ + ‖d k - x‖ := norm_add_le _ _
        _ < δ + δ := add_lt_add (by rwa [← dist_eq_norm]) (hdx.trans (h2.trans_lt hm))
        _ = 2 * δ := (two_mul δ).symm
    -- Only the commutator with the small difference a - x contributes.
    have h3 : traceFiniteMatrixAverage 1 (fun j ↦ π (b n j)) (traceCommutator (π a) T) =
        traceFiniteMatrixAverage 1 (fun j ↦ π (b n j)) (traceCommutator (π (a - x)) T) := by
      have h4 : traceCommutator (π a) T =
          traceCommutator (π (a - x)) T + traceCommutator (π x) T := by
        apply (traceData H).injective
        rw [map_add, traceCommutator_operator, traceCommutator_operator, traceCommutator_operator,
          map_sub, sub_mul, mul_sub]
        abel
      rw [h4, map_add, hb' n H π x hx T, add_zero]
    have hπ : ‖π (a - x)‖ ≤ ‖a - x‖ := NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _
    rw [Real.dist_0_eq_abs, abs_norm, h3]
    calc _ ≤ ‖traceCommutator (π (a - x)) T‖ :=
          norm_traceFiniteMatrixAverage_le one_ne_zero _ (sum_star_mul_self_map (hb n) π) _
      _ ≤ 2 * ‖π (a - x)‖ * ‖T‖ := norm_traceCommutator_le _ _
      _ ≤ 2 * (2 * δ) * ‖T‖ := by gcongr; exact hπ.trans h1.le
      _ = ε * (‖T‖ / (‖T‖ + 1)) := by
          have h5 : ‖T‖ + 1 ≠ 0 := by positivity
          simp only [δ]
          field_simp
          ring
      _ < ε := by
          refine mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).mpr (lt_add_one _))

/-- [The closure of an increasing union](hyp:hE,hClosure) of unital finite-dimensional star
subalgebras [has an averaging](goal). -/
theorem hasTraceAveraging_of_iUnion_finiteDimensional {D : Type u} [CStarAlgebra D]
    (E : ℕ → StarSubalgebra ℂ D) [∀ n, FiniteDimensional ℂ (E n)] (hE : Monotone E)
    (hClosure : Dense (⋃ n, (E n : Set D))) : HasTraceAveraging D := by
  classical
  have : SeparableSpace D := by
    have h1 (n : ℕ) : IsSeparable (E n : Set D) := by
      have : ProperSpace (E n) := FiniteDimensional.proper ℂ (E n)
      have h2 : IsSeparable (Set.range (Subtype.val : E n → D)) :=
        isSeparable_range continuous_subtype_val
      rwa [Subtype.range_coe] at h2
    have h3 := (IsSeparable.iUnion h1).closure
    rw [hClosure.closure_eq] at h3
    exact isSeparable_univ_iff.mp h3
  refine hasTraceAveraging_of_finiteDimensional_approximation fun F ε hε ↦ ?_
  have h1 (a : D) : ∃ n, ∃ x ∈ E n, ‖a - x‖ < ε := by
    obtain ⟨x, hx, hax⟩ := hClosure.exists_dist_lt a hε
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact ⟨n, x, hn, by rwa [← dist_eq_norm]⟩
  choose n x hx hax using h1
  exact ⟨E (F.sup n), inferInstance, fun a ha ↦ ⟨x a, hE (Finset.le_sup ha) (hx a), hax a⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate
