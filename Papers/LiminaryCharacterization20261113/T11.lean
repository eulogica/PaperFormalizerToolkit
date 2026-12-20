module

public import Papers.LiminaryCharacterization20261113.Helpers.IndependentPedersen
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Data.Countable.Small

/-! # Independent Pedersen ranks with Fell rank one -/

public section

namespace Papers.LiminaryCharacterization20261113

open Set TopologicalSpace

-- @env: S3
variable (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)

set_option maxHeartbeats 1000000 in
-- @node: thm:independent-pedersen
/-- Given ordinal sequences for the recursive construction with
nondecreasing terms below each positive countable stage and successor heights cofinal
in that stage, assume [the Archbold–Somerset trace estimate](hyp:h_trace_of_gate)
and [the Hida–Koszmider scatteredness criterion for this construction](hyp:h_scattered_of_gate).
Then [every positive countable ordinal is the Pedersen rank of a nonzero separable,
approximately finite-dimensional C*-algebra of type I with finite-dimensional irreducible
representations and countable Hausdorff spectrum, whose Fell rank is one](goal). -/
theorem independent_pedersen
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{0, 1})
    (h_scattered_of_gate : HidaKoszmiderScatteredCriterion β hβ) :
    ∀ η : Ordinal.{1}, 0 < η → η < omegaOne →
      ∃ B : BundledCStar.{0}, ∃ hg : GoodRealization B.1,
        fellRank hg.2.2.1.1 = 1 ∧ pedersenRank B.1 = η := by
  intro η hpos hcount
  obtain ⟨A, hg, hη⟩ := (all_pedersen_ranks β hβ h_trace_of_gate
    h_scattered_of_gate).1 η hpos hcount
  have : Countable (Spectrum A.1) := hg.2.2.2.2.1
  have : T2Space (Spectrum A.1) := hg.2.2.2.2.2
  have : LocallyCompactSpace (Spectrum A.1) := spectrum_locallyCompact
  have : SecondCountableTopology (Spectrum A.1) :=
    spectrum_secondCountable_of_separable hg.2.1
  have : Nonempty (Spectrum A.1) := nonempty_spectrum_of_nontrivial hg.1
  let X : Type := Shrink.{0} (Spectrum A.1)
  let : TopologicalSpace X := TopologicalSpace.induced
    (equivShrink.{0} (Spectrum A.1)).symm inferInstance
  let es : X ≃ₜ Spectrum A.1 :=
    (equivShrink.{0} (Spectrum A.1)).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : Countable X := es.injective.countable
  have : T2Space X := es.isEmbedding.t2Space
  have : LocallyCompactSpace X := es.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology X := es.isInducing.secondCountableTopology
  have : Nonempty X := Nonempty.map es.symm inferInstance
  let w : X → ℕ := fun t ↦ (dimensionWeight A.1 (es t)).toNat
  have hwcast (t : X) : (w t : ℕ∞) = dimensionWeight A.1 (es t) :=
    ENat.natCast_toNat (hg.2.2.1.2 (es t))
  have hX : FellOneSpace X :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hw : FellOneFunction X w := by
    constructor
    · intro t
      exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt
        (ENat.toNat_pos (ne_of_gt (dimensionWeight_pos (es t))) (hg.2.2.1.2 (es t))))
    · apply lowerSemicontinuous_iff_isClosed_preimage.mpr
      intro n
      exact (derivative_weight_sublevel_isClosed (dimensionWeight A.1)
        (dimensionWeight_preliminarySpace hg.2.2.1
          (dimensionWeight_isWeight_of_separable hg.2.1 h_trace_of_gate)) n).preimage
            es.continuous
  obtain ⟨a, ha, hdiag, _, hAF⟩ :=
    fellOne_positive_diagonal_field_prescribed_rank_isAF w hX hw
  have hsurj := diagonalHereditary_fiberPoint_surjective w ha hdiag hw
  obtain ⟨hpre, e, he⟩ :=
    diagonalHereditary_spectrum_of_evaluation_surjective w ha hdiag hw hsurj
  have hB : GoodRealization (hereditaryAlgebra a) :=
    ⟨nontrivial_of_nonempty_spectrum (Nonempty.map e.symm inferInstance),
      diagonalHereditary_separability w hdiag ha, hpre,
      hAF countable_fellOneZeroDimensional,
      e.injective.countable, e.isEmbedding.t2Space⟩
  refine ⟨⟨hereditaryAlgebra a, inferInstance⟩, hB,
    diagonalHereditary_fellRank_of_evaluation_surjective w hX hw ha hdiag hpre.1 hsurj,
    ?_⟩
  let eA := e.trans es
  have hweight : dimensionWeight (hereditaryAlgebra a) = dimensionWeight A.1 ∘ eA := by
    funext t
    exact (he t).trans (hwcast (e t))
  rw [← hη, pedersenRank_eq_iSup_pointPedersenRank,
    pedersenRank_eq_iSup_pointPedersenRank]
  have hr (t : Spectrum (hereditaryAlgebra a)) : pointPedersenRank t =
      pointPedersenRank (eA t) := by
    change pointRank (dimensionWeight (hereditaryAlgebra a)) t =
      pointRank (dimensionWeight A.1) (eA t)
    rw [hweight, pointRank_homeomorph]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro t
    exact (hr t).le.trans (Ordinal.le_iSup.{1}
      (fun s : Spectrum A.1 ↦ pointPedersenRank s) (eA t))
  · apply Ordinal.iSup_le
    intro t
    have ht := hr (eA.symm t)
    rw [eA.apply_symm_apply] at ht
    exact ht.symm.le.trans (Ordinal.le_iSup.{1}
      (fun s : Spectrum (hereditaryAlgebra a) ↦ pointPedersenRank s) (eA.symm t))

end Papers.LiminaryCharacterization20261113
