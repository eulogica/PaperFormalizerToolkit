module

public import Papers.LiminaryCharacterization20261113.Helpers.RankOneCornerRestrictionScratch

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open scoped CStarAlgebra ComplexStarModule ZeroAtInfty

variable {X : Type} [TopologicalSpace X]

/-- On [a locally compact Hausdorff space X](hyp:X), given [a Hilbert-space
representation of the compact-operator fields on X](hyp:π), [the scalar-corner
action](goal) sends a scalar continuous function vanishing at infinity to the represented
operator obtained by embedding that function in the scalar corner. -/
noncomputable def scalarCornerHilbertAction [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    ScalarFunctions X →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) :=
  π.ρ.comp (scalarCornerEmbedding (X := X))

/-- If [the operator representation does not increase the norm of any algebra
element](hyp:hcontract), then for any algebra elements a and b and vector ξ,
[the distance between a acting on b acting on ξ and b acting on ξ is at most the norm
of a times b minus b, multiplied by the norm of ξ](goal). -/
lemma nonUnitalStarAlgHom_action_error_norm_le
    {B H : Type*} [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (hcontract : ∀ b, ‖φ b‖ ≤ ‖b‖) (a b : B) (ξ : H) :
    ‖φ a (φ b ξ) - φ b ξ‖ ≤ ‖a * b - b‖ * ‖ξ‖ := by
  have hmul : φ a * φ b = φ (a * b) := (map_mul φ a b).symm
  have hsub : φ (a * b - b) = φ (a * b) - φ b := map_sub φ (a * b) b
  have haction : φ a (φ b ξ) - φ b ξ = φ (a * b - b) ξ := by
    calc
      _ = (φ a * φ b) ξ - φ b ξ := by rw [← mul_apply_eq_comp]
      _ = φ (a * b) ξ - φ b ξ := by rw [hmul]
      _ = _ := by
        simpa only [ContinuousLinearMap.sub_apply] using
          congrArg (fun T : H →L[ℂ] H => T ξ) hsub.symm
  rw [haction]
  calc
    ‖φ (a * b - b) ξ‖ ≤ ‖φ (a * b - b)‖ * ‖ξ‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖a * b - b‖ * ‖ξ‖ :=
      mul_le_mul_of_nonneg_right (hcontract _) (norm_nonneg _)

set_option maxHeartbeats 1000000 in
-- keep: This cutoff approximation supports the unfinished compact-field classification route.
/-- For any representation of compact-operator fields on a locally compact Hausdorff
space, scalar function g vanishing at infinity, and vector ξ, if [ε is positive](hyp:hε),
then [there is a compactly supported scalar function whose scalar-corner action has norm
at most one and moves the vector obtained by g acting on ξ by less than ε](goal). -/
lemma scalarCorner_generator_cutoff_approximation [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (g : ScalarFunctions X) (ξ : π.H) (ε : ℝ) (hε : 0 < ε) :
    ∃ χ : ScalarFunctions X, HasCompactSupport χ ∧
      ‖scalarCornerHilbertAction π χ‖ ≤ 1 ∧
      ‖scalarCornerHilbertAction π χ (scalarCornerHilbertAction π g ξ) -
        scalarCornerHilbertAction π g ξ‖ < ε := by
  let δ : ℝ := ε / (2 * (‖ξ‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨χ, hχcompact, hχpoint, hχclose⟩ :=
    scalarC0_compact_cutoff_approximation g δ hδ
  have hχnorm : ‖χ‖ ≤ 1 := by
    change ‖χ.toBCF‖ ≤ 1
    exact (BoundedContinuousFunction.norm_le zero_le_one).mpr hχpoint
  have hcontract : ∀ f : ScalarFunctions X,
      ‖scalarCornerHilbertAction π f‖ ≤ ‖f‖ := by
    intro f
    exact (NonUnitalStarAlgHom.norm_apply_le π.ρ _).trans
      (NonUnitalStarAlgHom.norm_apply_le (scalarCornerEmbedding (X := X)) f)
  have hπχ : ‖scalarCornerHilbertAction π χ‖ ≤ 1 :=
    (hcontract χ).trans hχnorm
  have hclose' : ‖χ * g - g‖ < δ := by
    simpa only [norm_sub_rev] using hχclose
  refine ⟨χ, hχcompact, hπχ, ?_⟩
  calc
    ‖scalarCornerHilbertAction π χ (scalarCornerHilbertAction π g ξ) -
        scalarCornerHilbertAction π g ξ‖ ≤ ‖χ * g - g‖ * ‖ξ‖ :=
      nonUnitalStarAlgHom_action_error_norm_le
        (scalarCornerHilbertAction π) hcontract χ g ξ
    _ ≤ δ * ‖ξ‖ := mul_le_mul_of_nonneg_right hclose'.le (norm_nonneg _)
    _ < ε := by
      dsimp [δ]
      rw [div_mul_eq_mul_div]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hε.le (norm_nonneg ξ)]

/-- If [K is compact](hyp:hK) in a locally compact Hausdorff space, then
[there is a compactly supported continuous scalar function vanishing at infinity,
with absolute value at most one everywhere and value one at every point of K](goal). -/
lemma scalarC0_compact_cutoff_one_on [T2Space X]
    [LocallyCompactSpace X] (K : Set X) (hK : IsCompact K) :
    ∃ χ : ScalarFunctions X, HasCompactSupport χ ∧
      (∀ x, ‖χ x‖ ≤ 1) ∧ (∀ x ∈ K, χ x = 1) := by
  classical
  obtain ⟨u, huone, hucompact, _, hurange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ
      (fun _ _ ↦ trivial)
  let q : X → ℂ := fun x ↦ (u x : ℂ)
  have hqsupport : tsupport q ⊆ tsupport u := by
    apply closure_mono
    intro x hx
    simpa only [Function.mem_support, q, ne_eq, Complex.ofReal_eq_zero] using hx
  have hqcompact : HasCompactSupport q :=
    hucompact.of_isClosed_subset (isClosed_tsupport q) hqsupport
  let χ : ScalarFunctions X := ⟨⟨q, by fun_prop⟩, hqcompact.is_zero_at_infty⟩
  refine ⟨χ, hqcompact, ?_, ?_⟩
  · intro x
    change ‖(u x : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hurange x).1]
    exact (hurange x).2
  · intro x hx
    change (u x : ℂ) = 1
    rw [huone hx]
    norm_num

-- keep: This estimate transfers cutoff approximation to represented vectors.
/-- If [S has operator norm at most one](hyp:hS) and [S fixes T applied to z](hyp:hST),
then [the distance from S applied to z to z is at most twice the distance from T applied
to z to z](goal). -/
lemma continuousLinearMap_fixedAction_error_bound {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S T : H →L[ℂ] H) (z : H) (hS : ‖S‖ ≤ 1)
    (hST : S (T z) = T z) :
    ‖S z - z‖ ≤ 2 * ‖T z - z‖ := by
  have hid : S z - z = S (z - T z) + (T z - z) := by
    rw [map_sub, hST]
    abel
  rw [hid]
  calc
    ‖S (z - T z) + (T z - z)‖ ≤
        ‖S (z - T z)‖ + ‖T z - z‖ := norm_add_le _ _
    _ ≤ ‖S‖ * ‖z - T z‖ + ‖T z - z‖ := by
      gcongr
      exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * ‖T z - z‖ := by
      have hmul := mul_le_mul_of_nonneg_right hS (norm_nonneg (z - T z))
      have hmul' : ‖S‖ * ‖T z - z‖ ≤ 1 * ‖T z - z‖ := by
        simpa only [norm_sub_rev] using hmul
      rw [norm_sub_rev (a := z) (b := T z)]
      calc
        _ ≤ 1 * ‖T z - z‖ + ‖T z - z‖ :=
          add_le_add_left hmul' (‖T z - z‖)
        _ = 2 * ‖T z - z‖ := by ring

end Papers.LiminaryCharacterization20261113
