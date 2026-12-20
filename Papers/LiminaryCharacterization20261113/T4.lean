module

public import Papers.LiminaryCharacterization20261113.Helpers.Realization

/-! # Ordinal forms of pointwise and global Fell ranks -/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type} [NonUnitalCStarAlgebra A]

-- @node: pointFellRank_ordinal_form
/-- If [the algebra is separable](hyp:hSep), [its representations are nondegenerate](hyp:hRep),
[it is type I](hyp:hA), [the Archbold–Somerset trace estimate holds](hyp:htrace),
[Fell homogeneous local triviality holds](hyp:hhom), and [the pointwise Fell rank at t
equals the ordinal η](hyp:ht), then [η equals ωα + 1 for some countable ordinal α](goal). -/
lemma pointFellRank_ordinal_form (hSep : Separability A)
    (hRep : RepresentationsNondegenerate A) (hA : IsTypeI A)
    (htrace : ArchboldSomersetTraceEstimate.{0, 1})
    (hhom : FellHomogeneousLocalTriviality.{0})
    (t : Spectrum A) (η : Ordinal.{1})
    (ht : pointFellRank hA t = (η : WithTop Ordinal)) :
    ∃ α < omegaOne, η = omegaMul α + 1 := by
  obtain ⟨U, a, hs, hr⟩ := (pointFellRank_le_iff_section hA t η).mp ht.le
  let w : U → ℕ∞ := fun s ↦ elementWeight a s.1
  let x : U := ⟨t, hs.neighborhood.2⟩
  let α : Ordinal.{1} := pointOrder w x
  have hpos (s : U) : 0 < w s := (hs.finiteSupport s.1 s.2).1
  have hn : 1 ≤ (w x).toNat := Nat.one_le_iff_ne_zero.mpr
    (ne_of_gt (ENat.toNat_pos (ne_of_gt (hpos x))
      (ne_of_lt (hs.finiteSupport t hs.neighborhood.2).2)))
  have hpoint : omegaMul α + 1 ≤ sectionRank U a := by
    have hn' : (1 : Ordinal.{1}) ≤ ((w x).toNat : Ordinal.{1}) := by exact_mod_cast hn
    calc
      omegaMul α + 1 ≤ pointRank w x := add_le_add_right hn' _
      _ ≤ (spaceRank w : Ordinal.{1}) := by
        rw [spaceRank_eq_iSup_of_positive w hpos]
        exact Ordinal.le_iSup (fun z : U ↦ (pointRank w z : Ordinal.{1})) x
  have hreduce := rank_one_reduction hSep hRep hA hs α rfl htrace hhom
  rw [ht] at hreduce
  have heq : η = omegaMul α + 1 :=
    le_antisymm (WithTop.coe_le_coe.mp hreduce) (hpoint.trans hr)
  refine ⟨α, ?_, heq⟩
  exact ((Ordinal.le_mul_right α Ordinal.omega0_pos).trans
    ((show omegaMul α ≤ omegaMul α + 1 from le_self_add).trans hpoint)).trans_lt
      (sectionRank_lt_omegaOne hSep hRep hA hs htrace)

-- @node: fellRank_ordinal_form_of_point_forms
/-- For [a type I algebra](hyp:hA), suppose [every pointwise Fell rank is ωα + 1 for
some countable α](hyp:hpoint), [η is positive](hyp:hηpos), [η is countable](hyp:hη), and
[the global Fell rank equals η](hyp:hrank). Then [η is either ωα + 1 for a countable α
or ωλ for a positive countable limit ordinal λ](goal). -/
lemma fellRank_ordinal_form_of_point_forms (hA : IsTypeI A)
    (hpoint : ∀ t : Spectrum A, ∃ α < omegaOne,
      pointFellRank hA t = ((omegaMul α + 1 : Ordinal.{1}) : WithTop Ordinal))
    (η : Ordinal.{1}) (hηpos : 0 < η) (hη : η < omegaOne)
    (hrank : fellRank hA = (η : WithTop Ordinal)) : η ∈ fellOrdinalForms := by
  classical
  have hne : Nonempty (Spectrum A) := by
    by_contra h
    have : IsEmpty (Spectrum A) := not_nonempty_iff.mp h
    have hz : fellRank hA = 0 := by simp [fellRank]
    rw [hz] at hrank
    have : η = 0 := WithTop.coe_injective hrank.symm
    exact (ne_of_gt hηpos) this
  choose f hf hform using hpoint
  let μ : Ordinal.{1} := ⨆ t, f t
  have hbound (t : Spectrum A) : omegaMul (f t) + 1 ≤ η := by
    apply WithTop.coe_le_coe.mp
    rw [← hform t, ← hrank]
    exact le_iSup (fun s ↦ pointFellRank hA s) t
  have hμ : μ < omegaOne := by
    apply lt_of_le_of_lt _ hη
    exact Ordinal.iSup_le fun t ↦ (Ordinal.le_mul_right (f t) Ordinal.omega0_pos).trans
      ((show omegaMul (f t) ≤ omegaMul (f t) + 1 from le_self_add).trans (hbound t))
  by_cases hmax : ∃ t, f t = μ
  · obtain ⟨t, ht⟩ := hmax
    left
    refine ⟨μ, hμ, le_antisymm ?_ ?_⟩
    · apply WithTop.coe_le_coe.mp
      rw [← hrank]
      apply iSup_le
      intro s
      rw [hform s]
      apply WithTop.coe_le_coe.mpr
      exact add_le_add_left (mul_le_mul_right (Ordinal.le_iSup f s) _) _
    · simpa only [ht] using hbound t
  · have hnot (t : Spectrum A) : f t ≠ μ := fun h ↦ hmax ⟨t, h⟩
    have hlim : Order.IsSuccLimit μ :=
      (isLUB_ciSup (Ordinal.bddAbove_of_small (s := Set.range f))).isSuccLimit_of_notMem
        (Set.range_nonempty f) (by simpa only [Set.mem_range, not_exists] using hnot)
    right
    refine ⟨μ, bot_lt_iff_ne_bot.mpr hlim.ne_bot, hμ, hlim, le_antisymm ?_ ?_⟩
    · apply WithTop.coe_le_coe.mp
      rw [← hrank]
      apply iSup_le
      intro t
      rw [hform t]
      apply WithTop.coe_le_coe.mpr
      have ht : f t < μ := (Ordinal.le_iSup f t).lt_of_ne (hnot t)
      have hstep : omegaMul (f t) + 1 < omegaMul (f t + 1) := by
        unfold omegaMul
        rw [mul_add, mul_one]
        exact add_lt_add_right Ordinal.one_lt_omega0 _
      exact hstep.le.trans (mul_le_mul_right (Order.add_one_le_of_lt ht) _)
    · change Ordinal.omega0 * (⨆ t, f t) ≤ η
      rw [Ordinal.mul_iSup]
      exact Ordinal.iSup_le fun t ↦
        (show omegaMul (f t) ≤ omegaMul (f t) + 1 from le_self_add).trans (hbound t)

-- @node: thm:fell-point-form
/-- If [the algebra is separable](hyp:hSep), [its representations are nondegenerate](hyp:hRep),
[it is type I](hyp:hA), [the Archbold–Somerset trace estimate holds](hyp:h_trace_of_gate),
and [Fell homogeneous local triviality holds](hyp:h_homogeneous_of_gate), then [every
ordinal-valued pointwise Fell rank is ωα + 1 for a countable α, and every positive countable
global Fell rank is either of that form or ωλ for a positive countable limit λ](goal). -/
theorem fell_point_form (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (hA : IsTypeI A) (h_trace_of_gate : ArchboldSomersetTraceEstimate.{0, 1})
    (h_homogeneous_of_gate : FellHomogeneousLocalTriviality.{0}) :
    (∀ (t : Spectrum A) (η : Ordinal.{1}), pointFellRank hA t = (η : WithTop Ordinal) →
      ∃ α < omegaOne, η = omegaMul α + 1) ∧
    (∀ η : Ordinal.{1}, 0 < η → η < omegaOne →
      fellRank hA = (η : WithTop Ordinal) → η ∈ fellOrdinalForms) := by
  have hp := pointFellRank_ordinal_form hSep hRep hA h_trace_of_gate h_homogeneous_of_gate
  refine ⟨hp, ?_⟩
  intro η hpos hη hrank
  apply fellRank_ordinal_form_of_point_forms hA ?_ η hpos hη hrank
  intro t
  have ht : pointFellRank hA t ≤ (η : WithTop Ordinal) := by
    rw [← hrank]
    exact le_iSup (fun s ↦ pointFellRank hA s) t
  have hne : pointFellRank hA t ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top ht
  obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp hne
  obtain ⟨α, hα, heq⟩ := hp t δ hδ.symm
  exact ⟨α, hα, hδ.symm.trans (congrArg (fun β : Ordinal.{1} ↦
    (β : WithTop Ordinal)) heq)⟩

end Papers.LiminaryCharacterization20261113

