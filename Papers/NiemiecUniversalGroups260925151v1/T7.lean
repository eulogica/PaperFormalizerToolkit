module

public import Papers.NiemiecUniversalGroups260925151v1.T5
public import Papers.NiemiecUniversalGroups260925151v1.T6
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.AlgebraFacts
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ValueTransport

/-! Extreme amenability of each universal group by intersecting the generic value sets. -/

public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

variable (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)]
  (v : ∀ r N, AddGroupNorm (U r N))

-- @node: thm:extreme-amenability-of-g-r-n
/-- For a family of abelian groups with group norms, assume
[Niemiec's characterization of the family](hyp:niemiecCharacterization_of_gate),
[Niemiec's characterization by approximate
extension](hyp:niemiecApproximateCharacterization_of_gate),
[the generic extreme-amenability criterion](hyp:genericExtremeAmenabilityCriterion_of_gate),
and [amalgamation of valued groups](hyp:valuedAmalgamation_of_gate). For
[a diameter parameter](hyp:r) [equal to one or infinity](hyp:hr) and
[an exponent parameter](hyp:N) [equal to zero or at least two](hyp:hN),
[the corresponding normed group is extremely amenable: every continuous action on a
nonempty compact Hausdorff space has a point fixed by the whole group](goal). -/
theorem niemiecExtremelyAmenable
    (niemiecCharacterization_of_gate : niemiecCharacterization U v)
    (niemiecApproximateCharacterization_of_gate :
      niemiecApproximateCharacterization U v niemiecCharacterization_of_gate)
    (genericExtremeAmenabilityCriterion_of_gate : genericExtremeAmenabilityCriterion.{u, v})
    (valuedAmalgamation_of_gate : valuedAmalgamation.{u})
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r) (N : ℕ) (hN : ValidExponentParameter N) :
    ExtremelyAmenable.{u, v} (WithValue (U r N) (v r N)) := by
  classical
  let G := ULift.{u} (gammaFraisse N)
  let e : gammaFraisse N ≃+ G := AddEquiv.ulift.symm
  have : Countable (gammaFraisse N) := gamma_countable N
  have : Countable G := e.surjective.countable
  have hcount : CriterionCountableAbelian G := ⟨inferInstance, add_comm⟩
  have hexp : CriterionExponentAlternative G := by
    rcases hN with hN | hN
    · left
      intro h
      apply gammaExponentHypotheses.1
      subst N
      obtain ⟨n, hn, hann⟩ := h
      exact ⟨n, hn, fun a ↦ e.injective (by simpa only [map_nsmul, map_zero] using hann (e a))⟩
    · right
      obtain ⟨⟨n, hn, hann⟩⟩ := (gammaExponentHypotheses.2 N hN).1
      refine ⟨⟨n, hn, fun a ↦ ?_⟩, ?_⟩
      · obtain ⟨b, rfl⟩ := e.surjective a
        simpa only [map_nsmul, map_zero] using congrArg e (hann b)
      · let d : G ≃+ (G × G) :=
          (e.symm.trans (gammaProdEquiv N)).trans (AddEquiv.prodCongr e e)
        intro p hp n hn hpos
        refine ⟨n, le_rfl, ?_⟩
        rcases pruferMultiplicity_zero_or_top_of_prodEquiv d p n with hz | ht
        · exact False.elim ((ne_of_gt hpos) hz)
        · exact ht
  have hgeneric : Dense (ExtremelyAmenableCompletionValues.{u, v} G r) ∧
      IsGδ (ExtremelyAmenableCompletionValues.{u, v} G r) := by
    rcases hr with rfl | rfl
    · have hb : BoundedCompletionExponentAlternative G := by
        rcases hexp with hu | ⟨he, hc⟩
        · left
          intro n hn
          by_contra h
          exact hu ⟨n, hn, by simpa using h⟩
        · exact Or.inr ⟨by simpa only [AddMonoid.ExponentExists, Nat.one_le_iff_ne_zero,
            Nat.pos_iff_ne_zero] using he, hc⟩
      exact genericBoundedCompletionExtremelyAmenable genericExtremeAmenabilityCriterion_of_gate
        G hcount hb
    · exact genericExtremeAmenabilityCriterion_of_gate G hcount hexp
  let h := invariantValueHomeomorph e r
  let S := h.symm ⁻¹' ExtremelyAmenableCompletionValues.{u, v} G r
  have hS : S = h '' ExtremelyAmenableCompletionValues.{u, v} G r := by
    ext lam
    constructor
    · intro hlam
      exact ⟨h.symm lam, hlam, h.apply_symm_apply lam⟩
    · rintro ⟨mu, hmu, rfl⟩
      change h.symm (h mu) ∈ ExtremelyAmenableCompletionValues.{u, v} G r
      simpa only [h.symm_apply_apply] using hmu
  have hd : Dense S := by
    rw [hS]
    exact h.surjective.denseRange.dense_image h.continuous hgeneric.1
  have hres : S ∈ residual (invariantValues (gammaFraisse N) r) :=
    residual_of_dense_Gδ (hgeneric.2.preimage h.symm.continuous) hd
  have : PolishSpace (invariantValues (gammaFraisse N) r) := invariantValues_polish _ _
  have : Nonempty (invariantValues (gammaFraisse N) r) := invariantValues_nonempty _ _
  obtain ⟨_, hniemiec⟩ := genericCompletionIsNiemiec U v
    niemiecCharacterization_of_gate niemiecApproximateCharacterization_of_gate
    valuedAmalgamation_of_gate r hr N hN
  obtain ⟨lam, hlam, hlamS⟩ := (dense_of_mem_residual (Filter.inter_mem hniemiec hres)).nonempty
  obtain ⟨j, hj⟩ := hlam
  have hEA := extremelyAmenableCompletion_pullInvariantValue e (h.symm lam) hlamS
  have heq : pullInvariantValue e (h.symm lam) = lam := h.apply_symm_apply lam
  rw [heq] at hEA
  exact extremelyAmenable_surjective_transport j.toAddMonoidHom hj.continuous j.surjective hEA

end Papers.NiemiecUniversalGroups260925151v1
