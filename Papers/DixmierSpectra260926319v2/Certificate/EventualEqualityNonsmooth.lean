module

public import Papers.DixmierSpectra260926319v2.Certificate.CantorFiberProbability
public import Papers.DixmierSpectra260926319v2.Certificate.OrbitRetractionCore
public import Papers.DixmierSpectra260926319v2.Certificate.ZeroOneQuotientRetraction

/-!
# Nonsmoothness of eventual equality

A hypothetical classifier pushes fair Cantor measure to a zero-one
probability with null singletons. The coordinate tests on the target
Cantor space separate its points, contradicting total mass one.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set

local notation "Cantor" => (ℕ → Bool)

/-- Eventual equality has no Borel classifier in the paper's quotient presentation. -/
theorem not_quotientHasBorelClassifier_eventualEquality :
    ¬ QuotientHasBorelClassifier eventualEqualityPresentation := by
  rintro ⟨c, hc, hClass⟩
  let f : PUnit.{1} × Cantor → Cantor := c ∘ Prod.snd
  have hf : Measurable f := hc.comp measurable_snd
  have hReduction (d : PUnit.{1}) (a b : Cantor) :
      beckerKechrisE0 a b ↔ f (d, a) = f (d, b) :=
    hClass a b
  let μ := cantorFiberLaw f PUnit.unit
  letI : IsProbabilityMeasure μ := cantorFiberLaw_isProbability hf PUnit.unit
  letI : IsZeroOneMeasure μ :=
    cantorFiberLaw_isZeroOne hf (fun d a b => (hReduction d a b).1) PUnit.unit
  have hSingleton (x : Cantor) : μ {x} = 0 :=
    cantorFiberLaw_singleton hf (fun d a b => (hReduction d a b).2) PUnit.unit x
  let tests (n : ℕ) : Set Cantor := {x | x n = true}
  have hTests (n : ℕ) : MeasurableSet (tests n) := by
    change MeasurableSet ((fun x : Cantor => x n) ⁻¹' ({true} : Set Bool))
    exact (measurable_pi_apply n : Measurable (fun x : Cantor => x n))
      (measurableSet_singleton true)
  have hNull : μ univ = 0 := by
    apply QuotientRetraction.measure_eq_zero_of_separating_tests_ambient (μ := μ)
      hSingleton MeasurableSet.univ tests hTests
    intro x _ y _ hSep
    funext n
    exact Bool.eq_iff_iff.2 (hSep n)
  exact one_ne_zero ((measure_univ (μ := μ)).symm.trans hNull)

end Papers.DixmierSpectra260926319v2.Certificate
