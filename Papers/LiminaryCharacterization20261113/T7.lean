module

public import Papers.LiminaryCharacterization20261113.Helpers.SuccessorSpectrum
public import Papers.LiminaryCharacterization20261113.Helpers.SuccessorDerivative
public import Papers.LiminaryCharacterization20261113.Helpers.SuccessorSections
public import Papers.LiminaryCharacterization20261113.Helpers.SuccessorPreliminary
public import Papers.LiminaryCharacterization20261113.Helpers.MatrixCornerKernels
public import Papers.LiminaryCharacterization20261113.Helpers.MatrixDerivativeBounds
public import Papers.LiminaryCharacterization20261113.Helpers.MatrixCornerInclusion
public import Papers.LiminaryCharacterization20261113.Helpers.CompactSpectrum
public import Papers.LiminaryCharacterization20261113.Helpers.SpectralEigenvalues

/-! # The successor-height recursive realization family -/

public section

namespace Papers.LiminaryCharacterization20261113

-- @env: S3
variable (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)

-- @node: thm:successor-realization
/-- Given nondecreasing sequences of smaller ordinals whose successor heights are cofinal
at every positive countable stage, [the Archbold–Somerset trace estimate](hyp:h_trace_of_gate),
and [the Hida–Koszmider scatteredness criterion for this recursive family](hyp:h_scattered_of_gate),
[at every countable stage α the recursive algebra is nonzero, unital, separable, preliminary,
AF, and scattered, with countable compact Hausdorff spectrum, Pedersen length α + 1, and
Pedersen and Fell ranks ωα + 1; its α-th dimension derivative is the singleton distinguished
point, whose Pedersen order is α and whose pointwise Fell rank is ωα + 1](goal). -/
theorem successor_realization
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{0, 1})
    (h_scattered_of_gate : HidaKoszmiderScatteredCriterion β hβ) :
    ∀ α < omegaOne, ∃ hg : GoodUnitalRealization (realizationAlgebra β hβ α),
      pedersenLength (realizationAlgebra β hβ α).1 = α + 1 ∧
      pedersenRank (realizationAlgebra β hβ α).1 = omegaMul α + 1 ∧
      fellRank hg.1.2.2.1.1 = ((omegaMul α + 1 : Ordinal) : WithTop Ordinal) ∧
      weightDerivative (dimensionWeight (realizationAlgebra β hβ α).1) α =
        {distinguishedPoint hβ α} ∧
      pointPedersenOrder (distinguishedPoint hβ α) = α ∧
      pointFellRank hg.1.2.2.1.1 (distinguishedPoint hβ α) =
        ((omegaMul α + 1 : Ordinal) : WithTop Ordinal) ∧
      IsScattered (realizationAlgebra β hβ α).1 := by
  intro α
  induction α using Ordinal.induction with
  | h α ih =>
    intro hα
    by_cases hz : α = 0
    · subst α
      exact successor_realization_zero β hβ h_trace_of_gate
    · have hAF := realizationAlgebra_isAF β hβ α hα
      have hN := realizationAlgebra_nontrivial β hβ α
      have hSep := realizationAlgebra_separability β hβ α hα
      have hpos : 0 < α := lt_of_not_ge fun h ↦ hz (le_antisymm h zero_le)
      let Y : ℕ → Type 1 := fun n ↦
        Spectrum (matrixUnitalAlgebra (realizationAlgebra β hβ (β α n)) 2).1
      have hcomponents (n : ℕ) : Countable (Y n) ∧ T2Space (Y n) := by
        obtain ⟨hg, _⟩ := ih (β α n) ((hβ α hpos hα).2.1 n)
          (lt_trans ((hβ α hpos hα).2.1 n) hα)
        exact ⟨@matrixUnital_spectrum_countable (realizationAlgebra β hβ (β α n)).1
            (realizationAlgebra β hβ (β α n)).2 2 hg.1.2.2.1 ⟨0, by norm_num⟩
            hg.1.2.2.2.2.1,
          @matrixUnital_spectrum_t2Space (realizationAlgebra β hβ (β α n)).1
            (realizationAlgebra β hβ (β α n)).2 2 hg.1.2.2.1 ⟨0, by norm_num⟩
            hg.1.2.2.2.2.2⟩
      -- AF, nontriviality, and separability hold throughout the recursive family.
      -- The remaining package contains the spectral, ordinal, and scatteredness conclusions.
      suffices hsurvive :
          ∀ n, (weightDerivative
            (dimensionWeight (matrixUnitalAlgebra (realizationAlgebra β hβ (β α n)) 2).1)
              (β α n)).Nonempty by
        have hlastExists (n : ℕ) : ∃ p : Y n, weightDerivative
            (dimensionWeight (matrixUnitalAlgebra (realizationAlgebra β hβ (β α n)) 2).1)
              (β α n) = {p} := by
          obtain ⟨hg, _, _, _, hlast, _⟩ := ih (β α n) ((hβ α hpos hα).2.1 n)
            (lt_trans ((hβ α hpos hα).2.1 n) hα)
          obtain ⟨p, hp, _⟩ := matrixUnital_weightDerivative_singleton_of_nonempty
            hg.1.2.2.1 ⟨0, by norm_num⟩ (β α n) (distinguishedPoint hβ (β α n))
            hlast (hsurvive n)
          exact ⟨p, hp⟩
        choose p hlast using hlastExists
        have hc (n : ℕ) : Countable (Y n) ∧ T2Space (Y n) ∧ CompactSpace (Y n) := by
          refine ⟨(hcomponents n).1, (hcomponents n).2, ?_⟩
          exact compactSpectrum_of_compactPrimitiveSpectrum
            (compactPrimitiveSpectrum_of_hasUnit ⟨1, fun a ↦ ⟨one_mul a, mul_one a⟩⟩)
        have hdomain : UnitizationSpectrumDomain
            (fun n ↦ matrixUnitalAlgebra (realizationAlgebra β hβ (β α n)) 2) := by
          intro n
          have : Nontrivial (realizationAlgebra β hβ (β α n)).1 :=
            realizationAlgebra_nontrivial β hβ (β α n)
          have hpre := realizationAlgebra_isPreliminary β hβ (β α n)
            (lt_trans ((hβ α hpos hα).2.1 n) hα)
          refine ⟨?_, matrixUnital_isPreliminary hpre (by norm_num : 0 < 2),
            (hc n).2.2, (hc n).2.1⟩
          change Nontrivial (CStarMatrix (Fin 2) (Fin 2)
            (realizationAlgebra β hβ (β α n)).1)
          infer_instance
        obtain ⟨hp, hC, hT, hK, e, he, hw⟩ :=
          realization_positive_spectrum β hβ hpos hα hdomain (fun n ↦ (hc n).1)
        have : Countable (Spectrum (realizationAlgebra β hβ α).1) := hC
        have hScattered : IsScattered (realizationAlgebra β hβ α).1 :=
          (h_scattered_of_gate α hα).2 fun h hh ↦
            selfadjoint_spectrum_countable_of_countable_dual hp h hh
        have hinfty : dimensionWeight _ (e.symm OnePoint.infty) = 1 := by
          rw [← he, e.symm_apply_apply]
          exact distinguishedPoint_dimensionWeight β hβ α
        have hneq (n : ℕ) (y : Y n) :
            dimensionWeight _ (e.symm (↑(⟨n, y⟩ : Σ n, Y n))) ≠
              dimensionWeight _ (e.symm OnePoint.infty) := by
          rw [hw, hinfty]
          exact matrixUnital_dimensionWeight_ne_one
            (A := (realizationAlgebra β hβ (β α n)).1) (by norm_num : 2 ≤ 2) y
        have hlast' (n : ℕ) : weightDerivative
            (fun y : Y n ↦ dimensionWeight _ (e.symm (↑(⟨n, y⟩ : Σ n, Y n))))
              (β α n) = {p n} := by
          have heq : (fun y : Y n ↦ dimensionWeight _ (e.symm (↑(⟨n, y⟩ : Σ n, Y n)))) =
              dimensionWeight (matrixUnitalAlgebra (realizationAlgebra β hβ (β α n)) 2).1 :=
            funext (hw n)
          rw [heq]
          exact hlast n
        have hD := weightDerivative_singleton_of_cofinal_components
          (dimensionWeight (realizationAlgebra β hβ α).1) e (distinguishedPoint hβ α)
          he β hβ hpos hα p hneq hlast'
        have hdim := distinguishedPoint_dimensionWeight β hβ α
        have hlen : pedersenLength (realizationAlgebra β hβ α).1 = α + 1 :=
          spaceLength_eq_of_singleton_derivative _ dimensionWeight_pos α _ hD
        have hrank : pedersenRank (realizationAlgebra β hβ α).1 = omegaMul α + 1 := by
          simpa only [pedersenRank, hdim, ENat.toNat_one, Nat.cast_one] using
            spaceRank_eq_of_singleton_derivative _ dimensionWeight_pos α _ hD
        have horder : pointPedersenOrder (distinguishedPoint hβ α) = α :=
          pointOrder_eq_of_singleton_derivative _ α _ hD
        have hpointRank : pointPedersenRank (distinguishedPoint hβ α) =
            omegaMul α + 1 := by
          change omegaMul (pointPedersenOrder (distinguishedPoint hβ α)) +
            (dimensionWeight _ (distinguishedPoint hβ α)).toNat = _
          rw [horder, hdim, ENat.toNat_one, Nat.cast_one]
        have hFellLower : ((omegaMul α + 1 : Ordinal) : WithTop Ordinal) ≤
            pointFellRank hp.1 (distinguishedPoint hβ α) := by
          simpa only [hpointRank] using
            realization_pointPedersenRank_le_pointFellRank β hβ hpos hα hp.1
        have hbounds := preliminary_fell_rank_bounds hSep hp h_trace_of_gate
        have hpointFell : pointFellRank hp.1 (distinguishedPoint hβ α) =
            ((omegaMul α + 1 : Ordinal) : WithTop Ordinal) := by
          apply le_antisymm _ hFellLower
          simpa only [hpointRank] using hbounds.1 (distinguishedPoint hβ α)
        have hglobalFell : fellRank hp.1 =
            ((omegaMul α + 1 : Ordinal) : WithTop Ordinal) := by
          apply le_antisymm
          · simpa only [hrank] using hbounds.2
          · rw [← hpointFell]
            exact le_iSup (fun t ↦ pointFellRank hp.1 t) (distinguishedPoint hβ α)
        exact ⟨⟨⟨hN, hSep, hp, hAF, hC, hT⟩, hK⟩,
          hlen, hrank, hglobalFell, hD, horder, hpointFell, hScattered⟩
      intro n
      obtain ⟨hg, _, _, _, hlast, _⟩ := ih (β α n) ((hβ α hpos hα).2.1 n)
        (lt_trans ((hβ α hpos hα).2.1 n) hα)
      apply matrixUnital_weightDerivative_nonempty hg.1.2.2.1 ⟨0, by norm_num⟩
      rw [hlast]
      exact Set.singleton_nonempty _

end Papers.LiminaryCharacterization20261113



