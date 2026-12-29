module

public import Toolkit.Foundations.Operator.CompactOperators
public import Toolkit.Foundations.Operator.KadisonTransitivity
public import Toolkit.Foundations.Operator.StarHomLift

/-!
# Compact operators in the range of an irreducible representation

If the range of an irreducible representation of a C\*-algebra contains a nonzero compact operator,
it contains every compact operator (G. J. Murphy, *C\*-Algebras and Operator Theory* (1990),
Theorem 2.4.9).

The functional calculus turns the given operator into a nonzero self-adjoint operator F of finite
rank in the range. For a vector w with Fw ≠ 0 the density theorem approximates the operator
F(w ⊗ w\*)F, the rank-one operator of the vector Fw, by operators Fρ(b)F, so it lies in the range.
Kadison's transitivity theorem then gives all operators of rank one.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Toolkit.Foundations.Operator

universe u v

variable {A : Type u} [NonUnitalCStarAlgebra A]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The function max(t - c, 0). -/
noncomputable def cutBelow (c t : ℝ) : ℝ := max (t - c) 0

@[fun_prop]
lemma continuous_cutBelow (c : ℝ) : Continuous (cutBelow c) := by unfold cutBelow; fun_prop

/-- The function 1/max(t, c). -/
noncomputable def invAbove (c t : ℝ) : ℝ := (max t c)⁻¹

lemma continuous_invAbove {c : ℝ} (hc : 0 < c) : Continuous (invAbove c) :=
  (by fun_prop : Continuous fun t : ℝ ↦ max t c).inv₀
    fun t ↦ (lt_of_lt_of_le hc (le_max_right t c)).ne'

/-- If [an element of the algebra](hyp:a) is represented by [a nonzero compact
operator](hyp:hc,h0), then [some self-adjoint element is represented by a nonzero operator with a
range of finite dimension](goal). -/
lemma exists_isSelfAdjoint_finite_range (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {a : A}
    (hc : IsCompactOperator (ρ a)) (h0 : ρ a ≠ 0) :
    ∃ b : A, IsSelfAdjoint b ∧ ρ b ≠ 0 ∧
      FiniteDimensional ℂ (LinearMap.range (ρ b).toLinearMap).topologicalClosure := by
  let k : A := star a * a
  have hk : IsSelfAdjoint k := .star_mul_self a
  let K : H →L[ℂ] H := ρ k
  have hK : IsSelfAdjoint K := hk.map ρ
  have hKeq : K = star (ρ a) * ρ a := by simp [K, k, map_star]
  have hKc : IsCompactOperator K := by
    rw [hKeq]
    exact hc.clm_comp (star (ρ a))
  have hKn : ‖K‖ = ‖ρ a‖ * ‖ρ a‖ := by rw [hKeq, CStarRing.norm_star_mul_self]
  let c : ℝ := ‖K‖ / 2
  have hc0 : 0 < c := by
    have := norm_pos_iff.mpr h0
    simp only [c, hKn]; positivity
  have hcut0 : cutBelow c 0 = 0 := by simp [cutBelow, hc0.le]
  let b : A := cfcₙ (cutBelow c) k
  have hb : ρ b = cfc (cutBelow c) K := by
    let _ := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex (F := A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    rw [← cfcₙ_eq_cfc (continuous_cutBelow c).continuousOn hcut0]
    exact (ρ.restrictScalars ℝ).map_cfcₙ (cutBelow c) k (continuous_cutBelow c).continuousOn hcut0
      (map_continuous ρ) hk hK
  refine ⟨b, cfcₙ_predicate _ _, ?_, ?_⟩
  · intro h
    rw [hb] at h
    -- The norm of K is a point of the spectrum of K.
    have h1 : ‖K‖ ≤ c := by
      have h2 : cfc (fun t : ℝ ↦ min t c) K = K := by
        have h3 : cfc (fun t : ℝ ↦ t - cutBelow c t) K = K := by
          rw [cfc_sub (fun t : ℝ ↦ t) (cutBelow c) K, h, sub_zero, cfc_id' ℝ K]
        conv_rhs => rw [← h3]
        refine cfc_congr fun t _ ↦ ?_
        simp only [cutBelow]
        rcases le_total t c with h4 | h4
        · rw [min_eq_left h4, max_eq_right (by linarith), sub_zero]
        · rw [min_eq_right h4, max_eq_left (by linarith), sub_sub_cancel]
      rw [← h2]
      refine norm_cfc_le hc0.le fun t ht ↦ ?_
      have h3 : 0 ≤ t := by
        have h4 : 0 ≤ K := by rw [hKeq]; exact star_mul_self_nonneg _
        exact spectrum_nonneg_of_nonneg h4 ht
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min h3 hc0.le)]
      exact min_le_right _ _
    simp only [c] at h1 hc0
    linarith
  · have hinv := continuous_invAbove hc0
    refine finiteDimensional_closure_range_of_isCompactOperator_mul_eq (K * cfc (invAbove c) K)
      (ρ b) (hKc.comp_clm _) ?_
    rw [hb]
    have h1 : K * cfc (invAbove c) K = cfc (fun t ↦ t * invAbove c t) K := by
      rw [cfc_mul (fun t : ℝ ↦ t) (invAbove c) K, cfc_id' ℝ K]
    rw [h1, ← cfc_mul (fun t ↦ t * invAbove c t) (cutBelow c) K]
    refine cfc_congr fun t _ ↦ ?_
    simp only [cutBelow, invAbove]
    rcases le_total t c with h4 | h4
    · rw [max_eq_right (by linarith : t - c ≤ 0), mul_zero]
    · rw [max_eq_left h4, mul_inv_cancel₀ (by linarith), one_mul]

/-- If [some element is represented by a nonzero compact operator](hyp:hc,h0) in [an irreducible
representation](hyp:hρ), then [the range contains the projection-like operator of rank one of some
nonzero vector](goal). -/
lemma IsIrreducibleAction.exists_rankOne_self_mem_range {ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hρ : IsIrreducibleAction ρ) {a : A} (hc : IsCompactOperator (ρ a)) (h0 : ρ a ≠ 0) :
    ∃ v : H, v ≠ 0 ∧ InnerProductSpace.rankOne ℂ v v ∈ Set.range ρ := by
  obtain ⟨b, hb, hb0, hfin⟩ := exists_isSelfAdjoint_finite_range ρ hc h0
  let V := (LinearMap.range (ρ b).toLinearMap).topologicalClosure
  have hbs : star (ρ b) = ρ b := (hb.map ρ).star_eq
  obtain ⟨w, hw⟩ : ∃ w, ρ b w ≠ 0 := by
    by_contra h
    push Not at h
    exact hb0 (ContinuousLinearMap.ext h)
  refine ⟨ρ b w, hw, (isClosed_range_starHom ρ).closure_subset (Metric.mem_closure_iff.mpr ?_)⟩
  intro ε hε
  let e := stdOrthonormalBasis ℂ V
  let n := Module.finrank ℂ V
  let T : H →L[ℂ] H := InnerProductSpace.rankOne ℂ w w
  let δ : ℝ := ε / (2 * (‖ρ b‖ + 1) * (‖ρ b‖ + 1) * (n + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨d, hd⟩ := hρ.exists_norm_sub_lt T (fun i ↦ (e i : H)) hδ
  refine ⟨ρ (b * d * b), ⟨_, rfl⟩, ?_⟩
  have h1 : InnerProductSpace.rankOne ℂ (ρ b w) (ρ b w) = ρ b * T * ρ b := by
    ext x
    simp only [T, InnerProductSpace.rankOne_apply, mul_apply_eq_comp, map_smul]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hbs]
  have h2 (x : V) : ‖(T - ρ d) x‖ ≤ n * δ * ‖x‖ := by
    have h3 : (x : H) = ∑ i, ⟪e i, x⟫_ℂ • (e i : H) := by
      conv_lhs => rw [← e.sum_repr x]
      simp [OrthonormalBasis.repr_apply_apply]
    rw [h3, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have h4 (i : Fin n) : ‖(T - ρ d) (⟪e i, x⟫_ℂ • (e i : H))‖ ≤ δ * ‖x‖ := by
      rw [map_smul, norm_smul, mul_comm]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) hδ.le
      · rw [sub_apply, norm_sub_rev]
        exact (hd i).le
      · simpa using norm_inner_le_norm (𝕜 := ℂ) (e i) x
    refine (Finset.sum_le_sum fun i _ ↦ h4 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [dist_eq_norm, h1, map_mul, map_mul]
  have h5 : ρ b * T * ρ b - ρ b * ρ d * ρ b = ρ b * ((T - ρ d) * ρ b) := by noncomm_ring
  have h6 : ‖(T - ρ d) * ρ b‖ ≤ n * δ * ‖ρ b‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have h7 : ρ b x ∈ V := Submodule.le_topologicalClosure _ ⟨x, rfl⟩
    refine (h2 ⟨ρ b x, h7⟩).trans ?_
    rw [mul_assoc (n * δ)]
    exact mul_le_mul_of_nonneg_left ((ρ b).le_opNorm x) (by positivity)
  rw [h5]
  refine (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left h6 (norm_nonneg _)).trans_lt ?_)
  have h8 : ‖ρ b‖ * (n * δ * ‖ρ b‖) ≤ (‖ρ b‖ + 1) * ((n + 1) * δ * (‖ρ b‖ + 1)) := by
    gcongr <;> linarith
  refine h8.trans_lt ?_
  have h9 : (‖ρ b‖ + 1) * ((n + 1) * δ * (‖ρ b‖ + 1)) = ε / 2 := by
    simp only [δ]
    field_simp
  linarith

/-- **Compact operators in the range**: if the range of [an irreducible representation](hyp:hρ)
contains [a nonzero compact operator](hyp:hc,h0), then [it contains every compact
operator](goal). -/
theorem IsIrreducibleAction.mem_range_of_isCompactOperator {ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hρ : IsIrreducibleAction ρ) {a : A} (hc : IsCompactOperator (ρ a)) (h0 : ρ a ≠ 0)
    {T : H →L[ℂ] H} (hT : IsCompactOperator T) : T ∈ Set.range ρ := by
  obtain ⟨v, hv, b, hb⟩ := hρ.exists_rankOne_self_mem_range hc h0
  let R : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) := NonUnitalStarAlgHom.range ρ
  refine isCompactOperator_mem_of_rankOne_mem R (isClosed_range_starHom ρ) (fun p q ↦ ?_) T hT
  obtain ⟨a₁, ha₁⟩ := hρ.exists_apply_eq hv p
  obtain ⟨a₂, ha₂⟩ := hρ.exists_apply_eq hv q
  refine ⟨a₁ * b * star a₂, ContinuousLinearMap.ext fun x ↦ ?_⟩
  change ρ (a₁ * b * star a₂) x = _
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hb, InnerProductSpace.rankOne_apply,
    map_smul, ha₁, map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ha₂, InnerProductSpace.rankOne_apply]

end Toolkit.Foundations.Operator
