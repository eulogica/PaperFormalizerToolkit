module

public import Papers.LiminaryCharacterization20261113.T7
public import Papers.LiminaryCharacterization20261113.Helpers.CompactSpectrum
public import Papers.LiminaryCharacterization20261113.Helpers.PedersenRealizationRanks
public import Papers.LiminaryCharacterization20261113.T6

/-! # The possible unital Pedersen lengths and ranks and unital Fell ranks -/

public section

namespace Papers.LiminaryCharacterization20261113

open Helpers

/-- If [a C*-algebra is of type I and all its irreducible representations have finite
dimension](hyp:hA), then [it is liminary: every element acts as a compact operator
in every irreducible representation](goal). -/
-- @node: preliminary_isLiminary
lemma preliminary_isLiminary {A : Type} [NonUnitalCStarAlgebra A]
    (hA : IsPreliminary A) : IsLiminary A := by
  intro π a
  apply isCompactOperator_of_finite_closedRangeDimension
  exact lt_of_le_of_lt (elementWeight_le_dimensionWeight a (Quotient.mk _ π))
    (lt_top_iff_ne_top.mpr (hA.2 (Quotient.mk _ π)))

-- @env: S3
variable (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)

-- @node: thm:unital-realizations
/-- Given ordinal sequences for the recursive construction with
nondecreasing terms below each positive countable stage and successor heights cofinal
in that stage, assume [the Archbold–Somerset trace estimate](hyp:h_trace_of_gate),
[local triviality of homogeneous Fell layers](hyp:h_homogeneous_of_gate), and
[the Hida–Koszmider scatteredness criterion for this construction](hyp:h_scattered_of_gate).
Then [among nonzero separable unital C*-algebras of type I with finite-dimensional
irreducible representations, the possible Pedersen lengths and Pedersen ranks are
exactly the nonzero countable successor ordinals; among nonzero separable unital
liminary C*-algebras, the possible Fell ranks are exactly ω times α plus one for
countable ordinals α; every value in these ranges has a realization that is approximately
finite-dimensional with countable Hausdorff compact spectrum](goal). -/
theorem unital_realizations
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{0, 1})
    (h_homogeneous_of_gate : FellHomogeneousLocalTriviality.{0})
    (h_scattered_of_gate : HidaKoszmiderScatteredCriterion β hβ) :
    {η : Ordinal.{1} | ∃ B : BundledUnitalCStar, Nontrivial B.1 ∧ Separability B.1 ∧
      IsPreliminary B.1 ∧ pedersenLength B.1 = η} = nonzeroCountableSuccessors ∧
    {η : Ordinal.{1} | ∃ B : BundledUnitalCStar, Nontrivial B.1 ∧ Separability B.1 ∧
      IsPreliminary B.1 ∧ pedersenRank B.1 = η} = nonzeroCountableSuccessors ∧
    {r : WithTop Ordinal.{1} | ∃ B : BundledUnitalCStar,
      Nontrivial B.1 ∧ Separability B.1 ∧ IsLiminary B.1 ∧
        ∃ hB : IsTypeI B.1, fellRank hB = r} =
      (fun η : Ordinal.{1} ↦ (η : WithTop Ordinal.{1})) '' successorFellValues ∧
    (∀ η ∈ nonzeroCountableSuccessors,
      (∃ B : BundledUnitalCStar, GoodUnitalRealization B ∧ pedersenLength B.1 = η) ∧
      (∃ B : BundledUnitalCStar, GoodUnitalRealization B ∧ pedersenRank B.1 = η)) ∧
    (∀ η ∈ successorFellValues, ∃ B : BundledUnitalCStar, ∃ hg : GoodUnitalRealization B,
      fellRank hg.1.2.2.1.1 = (η : WithTop Ordinal)) := by
  have hlength := successor_pedersen_length_realization β hβ
    h_trace_of_gate h_scattered_of_gate
  have hrank := successor_pedersen_rank_realization β hβ
    h_trace_of_gate h_scattered_of_gate
  have hfell (η : Ordinal.{1}) (hη : η ∈ successorFellValues) :
      ∃ B : BundledUnitalCStar, ∃ hg : GoodUnitalRealization B,
        fellRank hg.1.2.2.1.1 = (η : WithTop Ordinal) := by
    obtain ⟨α, hα, rfl⟩ := hη
    obtain ⟨hg, _, _, hF, _⟩ :=
      successor_realization β hβ h_trace_of_gate h_scattered_of_gate α hα
    exact ⟨realizationAlgebra β hβ α, hg, hF⟩
  refine ⟨?_, ?_, ?_, (fun η hη ↦ ⟨hlength η hη, hrank η hη⟩), hfell⟩
  · apply Set.ext
    intro η
    constructor
    · rintro ⟨B, hN, hSep, hpre, rfl⟩
      have hc : CompactSpectrumNonzero B.1 :=
        ⟨hN, compactPrimitiveSpectrum_of_hasUnit ⟨1, fun a ↦ ⟨one_mul a, mul_one a⟩⟩⟩
      obtain ⟨α, _, d, _, hL, _⟩ :=
        compact_spectrum_preliminary hSep hc hpre h_trace_of_gate
      refine ⟨?_, pedersenLength_lt_omegaOne hSep hpre h_trace_of_gate, α, hL⟩
      rw [hL]
      exact lt_of_le_of_lt zero_le (lt_add_one α)
    · intro hη
      obtain ⟨B, hg, hL⟩ := hlength η hη
      exact ⟨B, hg.1.1, hg.1.2.1, hg.1.2.2.1, hL⟩
  · apply Set.ext
    intro η
    constructor
    · rintro ⟨B, hN, hSep, hpre, rfl⟩
      have hc : CompactSpectrumNonzero B.1 :=
        ⟨hN, compactPrimitiveSpectrum_of_hasUnit ⟨1, fun a ↦ ⟨one_mul a, mul_one a⟩⟩⟩
      obtain ⟨α, _, d, hd, _, hR, _⟩ :=
        compact_spectrum_preliminary hSep hc hpre h_trace_of_gate
      have hdpos : 0 < d := hd
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdpos)
      refine ⟨?_, pedersenRank_lt_omegaOne hSep hpre h_trace_of_gate,
        omegaMul α + (n : Ordinal.{1}), ?_⟩
      · rw [hR]
        exact lt_of_lt_of_le (show (0 : Ordinal.{1}) < (d : Ordinal.{1}) from
          by exact_mod_cast hdpos) (le_add_left le_rfl)
      · simpa only [hn, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_assoc]
          using hR
    · intro hη
      obtain ⟨B, hg, hR⟩ := hrank η hη
      exact ⟨B, hg.1.1, hg.1.2.1, hg.1.2.2.1, hR⟩
  · apply Set.ext
    intro η
    constructor
    · rintro ⟨B, hN, hSep, hlim, htype, hF⟩
      have hc : CompactSpectrumNonzero B.1 :=
        ⟨hN, compactPrimitiveSpectrum_of_hasUnit ⟨1, fun a ↦ ⟨one_mul a, mul_one a⟩⟩⟩
      have hRep : RepresentationsNondegenerate B.1 :=
        fun π ↦ ⟨π.nontrivial, π.nondegenerate⟩
      obtain ⟨_, α, hα, _, hform⟩ := compact_spectrum_fell_of_typeI
        hSep hRep hc htype hlim h_trace_of_gate h_homogeneous_of_gate
      exact ⟨omegaMul α + 1, ⟨α, hα, rfl⟩, hform.symm.trans hF⟩
    · rintro ⟨η, hη, rfl⟩
      obtain ⟨B, hg, hF⟩ := hfell η hη
      exact ⟨B, hg.1.1, hg.1.2.1, preliminary_isLiminary hg.1.2.2.1,
        hg.1.2.2.1.1, hF⟩

end Papers.LiminaryCharacterization20261113
