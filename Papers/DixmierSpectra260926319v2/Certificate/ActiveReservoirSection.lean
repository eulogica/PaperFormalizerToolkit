module

public import Papers.DixmierSpectra260926319v2.Certificate.CantorFiberProbability
public import Papers.DixmierSpectra260926319v2.Certificate.ReservoirComparison
public import Papers.DixmierSpectra260926319v2.Certificate.ZeroOneKernelSection
public import Papers.DixmierSpectra260926319v2.Certificate.ZeroOneQuotientRetraction

/-!
# The active bonding section from the old outside reservoir

The old reservoir supplies the zero-one laws used before the new core is
removed. They are concentrated on their old labels and vanish on the
smooth locus, so their closure pushforwards give a section of the
bonding map.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set

local notation "P₀" => parametrizedEventualEqualityPresentation

/-- The outside reservoir supplies all the laws in the bonding-section
argument. The smooth event is specified by its measurable classifier. -/
theorem exists_borel_bonding_section_of_outside_reservoir
    {Q T S Z : Type*} [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
    (oldLabel : Q → T) (hOldLabel : Measurable oldLabel)
    (V : Quotient (P₀ T).relation → Q) (hV : MeasurableEmbedding V)
    (hVLabel : ∀ q, oldLabel (V q) = parametrizedE0Label T q)
    {L : Set Q} (hL : MeasurableSet L)
    (classifier : L → Z) (hClassifier : Measurable classifier)
    (hClassifierInj : Function.Injective classifier)
    (newLabel : (Lᶜ : Set Q) → S) (hNewLabel : Measurable newLabel)
    (r : S → T) (hr : Measurable r)
    (hFactor : ∀ x : (Lᶜ : Set Q), r (newLabel x) = oldLabel x.val) :
    ∃ s : T → S, Measurable s ∧ Function.RightInverse s r := by
  let f : T × (ℕ → Bool) → Q := V ∘ (P₀ T).quotientMap
  have hf : Measurable f := hV.measurable.comp (P₀ T).measurable_quotientMap
  have hFiber (t : T) (a b : ℕ → Bool) : f (t, a) = f (t, b) ↔ beckerKechrisE0 a b := by
    change V ((P₀ T).quotientMap (t, a)) = V ((P₀ T).quotientMap (t, b)) ↔ _
    rw [hV.injective.eq_iff, (P₀ T).quotientMap_eq_iff]
    exact ⟨And.right, fun h => ⟨rfl, h⟩⟩
  let ν := cantorFiberLaw f
  have hProb (t : T) : IsProbabilityMeasure (ν t) := cantorFiberLaw_isProbability hf t
  have hZero (t : T) : IsZeroOneMeasure (ν t) :=
    cantorFiberLaw_isZeroOne hf (fun u a b => (hFiber u a b).mpr) t
  have hConull (t : T) : ν t Lᶜ = 1 := by
    letI := hProb t
    letI := hZero t
    have hNull : ν t L = 0 := by
      exact QuotientRetraction.measure_eq_zero_of_measurable_injection_ambient (μ := ν t)
        (cantorFiberLaw_singleton hf (fun u a b => (hFiber u a b).mp) t)
        hL classifier hClassifier hClassifierInj
    exact (prob_compl_eq_zero_iff hL.compl).mp (by simpa only [compl_compl] using hNull)
  have hLabelMass (t : T) : ν t (oldLabel ⁻¹' {t}) = 1 := by
    apply (cantorFiberLaw_eq_one_iff hf (hOldLabel (measurableSet_singleton t)) t (p := True) ?_).mpr trivial
    intro a
    change oldLabel (V ((P₀ T).quotientMap (t, a))) = t ↔ True
    exact iff_true_intro ((hVLabel _).trans (parametrizedE0Label_quotientMap T (t, a)))
  exact exists_measurable_rightInverse_of_conull_zeroOne_pushforward
    hL.compl hOldLabel hNewLabel hr hFactor ν hZero
    (fun _ hB => measurable_cantorFiberLaw_apply hf hB) hConull hLabelMass

end Papers.DixmierSpectra260926319v2.Certificate
