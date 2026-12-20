module

public import Papers.LiminaryCharacterization20261113.T4
public import Papers.LiminaryCharacterization20261113.T7
public import Papers.LiminaryCharacterization20261113.Helpers.PedersenRealizationLengths

/-! # Classification and realization of the nonzero countable Fell ranks -/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

-- @node: cofinalChoice_fell_iSup
/-- If [the chosen sequences are nondecreasing, lie strictly below their positive countable
stages, and have cofinal successor heights](hyp:hβ), [λ is positive](hyp:hpos),
[λ is countable](hyp:hcount), and [λ is a limit ordinal](hyp:hlimit), then [the supremum
of ω times each chosen predecessor at λ plus one equals ωλ](goal). -/
lemma cofinalChoice_fell_iSup
    (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)
    {lam : Ordinal.{1}} (hpos : 0 < lam) (hcount : lam < omegaOne)
    (hlimit : Order.IsSuccLimit lam) :
    (⨆ n, omegaMul (β lam n) + 1) = omegaMul lam := by
  have hcof := hβ lam hpos hcount
  have hsup : (⨆ n, β lam n) = lam := by
    apply le_antisymm (Ordinal.iSup_le fun n ↦ (hcof.2.1 n).le)
    apply le_of_forall_lt
    intro γ hγ
    have hγ' : γ + 1 < lam := hlimit.succ_lt hγ
    have hbelow : γ + 1 < ⨆ n, β lam n + 1 := by rw [hcof.2.2]; exact hγ'
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hbelow
    exact (lt_add_one γ).trans_le
      ((Order.lt_succ_iff.mp hn).trans (Ordinal.le_iSup (β lam) n))
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    have hstep : omegaMul (β lam n) + 1 < omegaMul (β lam n + 1) := by
      unfold omegaMul
      rw [mul_add, mul_one]
      exact add_lt_add_right Ordinal.one_lt_omega0 _
    exact hstep.le.trans (mul_le_mul_right (Order.add_one_le_of_lt (hcof.2.1 n)) _)
  · change Ordinal.omega0 * lam ≤ _
    conv_lhs => rw [← hsup, Ordinal.mul_iSup]
    exact Ordinal.iSup_le fun n ↦
      (show omegaMul (β lam n) ≤ omegaMul (β lam n) + 1 from le_self_add).trans
        (Ordinal.le_iSup (fun n ↦ omegaMul (β lam n) + 1) n)

-- @node: fellOrdinalForms_positive_countable
/-- If [η is either ωα + 1 for a countable α or ωλ for a positive countable limit
λ](hyp:hη), then [η is positive and countable](goal). -/
lemma fellOrdinalForms_positive_countable {η : Ordinal.{1}} (hη : η ∈ fellOrdinalForms) :
    0 < η ∧ η < omegaOne := by
  have hω : Ordinal.omega0 < omegaOne := by
    change Ordinal.omega0 < (Cardinal.aleph 1).ord
    rw [Cardinal.lt_ord, Ordinal.card_omega0]
    exact Cardinal.aleph0_lt_aleph_one
  have hmul {α : Ordinal.{1}} (hα : α < omegaOne) : omegaMul α < omegaOne :=
    Ordinal.isPrincipal_mul_ord (Cardinal.aleph0_le_aleph 1) hω hα
  rcases hη with ⟨α, hα, rfl⟩ | ⟨lam, hpos, hcount, _, rfl⟩
  · exact ⟨(lt_add_one _).trans_le' zero_le,
      Ordinal.isPrincipal_add_ord (Cardinal.aleph0_le_aleph 1) (hmul hα)
        (Ordinal.one_lt_omega0.trans hω)⟩
  · exact ⟨mul_pos Ordinal.omega0_pos hpos, hmul hcount⟩

-- @node: fellOrdinalForms_goodRealization
/-- Assuming [nondecreasing sequences of smaller ordinals with cofinal successor heights
at every positive countable stage](hyp:hβ), [the Archbold–Somerset trace estimate](hyp:htrace),
and [the Hida–Koszmider scatteredness criterion for the recursive family](hyp:hscattered),
if [η is either ωα + 1 for countable α or ωλ for positive countable limit λ](hyp:hη),
then [there is a nonzero separable preliminary AF algebra with countable Hausdorff spectrum
and Fell rank η](goal). -/
lemma fellOrdinalForms_goodRealization
    (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)
    (htrace : ArchboldSomersetTraceEstimate.{0, 1})
    (hscattered : HidaKoszmiderScatteredCriterion β hβ)
    (η : Ordinal.{1}) (hη : η ∈ fellOrdinalForms) :
    ∃ B : BundledCStar.{0}, ∃ hg : GoodRealization B.1,
      fellRank hg.2.2.1.1 = (η : WithTop Ordinal) := by
  rcases hη with ⟨α, hα, rfl⟩ | ⟨lam, hpos, hcount, hlimit, rfl⟩
  · obtain ⟨hg, _, _, hfell, _⟩ := successor_realization β hβ htrace hscattered α hα
    exact ⟨⟨(realizationAlgebra β hβ α).1, inferInstance⟩, hg.1, hfell⟩
  · have hcof := hβ lam hpos hcount
    have hstage (n : ℕ) := successor_realization β hβ htrace hscattered (β lam n)
      (lt_trans (hcof.2.1 n) hcount)
    let D : ℕ → BundledUnitalCStar := fun n ↦ realizationAlgebra β hβ (β lam n)
    have hg : GoodRealization (c0Sum (fun n ↦ (D n).1)) :=
      c0Sum_goodRealization D (fun n ↦ (hstage n).choose.1)
    refine ⟨⟨c0Sum (fun n ↦ (D n).1), inferInstance⟩, hg, ?_⟩
    rw [c0Nonunital_fellRank _ hg.2.2.1.1 (fun n ↦ (hstage n).choose.1.2.2.1.1)]
    have hrank (n : ℕ) : fellRank (hstage n).choose.1.2.2.1.1 =
        ((omegaMul (β lam n) + 1 : Ordinal.{1}) : WithTop Ordinal) :=
      (hstage n).choose_spec.2.2.1
    simp_rw [hrank]
    rw [← WithTop.coe_iSup _ (Ordinal.bddAbove_of_small),
      cofinalChoice_fell_iSup β hβ hpos hcount hlimit]

-- @env: S3
variable (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)

-- @node: thm:all-fell
/-- Assuming nondecreasing sequences of smaller ordinals with cofinal successor heights
at every positive countable stage, [the Archbold–Somerset trace estimate](hyp:h_trace_of_gate),
[Fell homogeneous local triviality](hyp:h_homogeneous_of_gate), and [the Hida–Koszmider
scatteredness criterion for the recursive family](hyp:h_scattered_of_gate), [the positive
countable Fell ranks of separable type I algebras are exactly ωα + 1 for countable α and
ωλ for positive countable limit λ, and each is realized by a nonzero separable preliminary
AF algebra with countable Hausdorff spectrum](goal). -/
theorem all_fell_ranks
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{0, 1})
    (h_homogeneous_of_gate : FellHomogeneousLocalTriviality.{0})
    (h_scattered_of_gate : HidaKoszmiderScatteredCriterion β hβ) :
    {η : Ordinal.{1} | ∃ B : BundledCStar.{0}, Separability B.1 ∧
      ∃ hB : IsTypeI B.1, 0 < η ∧ η < omegaOne ∧
        fellRank hB = (η : WithTop Ordinal)} = fellOrdinalForms ∧
    (∀ η ∈ fellOrdinalForms, ∃ B : BundledCStar.{0}, ∃ hg : GoodRealization B.1,
      fellRank hg.2.2.1.1 = (η : WithTop Ordinal)) := by
  have hreal := fellOrdinalForms_goodRealization β hβ h_trace_of_gate h_scattered_of_gate
  refine ⟨?_, hreal⟩
  ext η
  constructor
  · rintro ⟨B, hSep, hB, hpos, hcount, hrank⟩
    have hRep : RepresentationsNondegenerate B.1 := fun π ↦ ⟨π.nontrivial, π.nondegenerate⟩
    exact (fell_point_form hSep hRep hB h_trace_of_gate h_homogeneous_of_gate).2
      η hpos hcount hrank
  · intro hη
    obtain ⟨B, hg, hrank⟩ := hreal η hη
    obtain ⟨hpos, hcount⟩ := fellOrdinalForms_positive_countable hη
    exact ⟨B, hg.2.1, hg.2.2.1.1, hpos, hcount, hrank⟩

end Papers.LiminaryCharacterization20261113
