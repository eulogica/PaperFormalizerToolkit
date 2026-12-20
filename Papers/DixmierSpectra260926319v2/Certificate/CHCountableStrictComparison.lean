module

public import Papers.DixmierSpectra260926319v2.Certificate.CHCountableOrdinaryQuotientEquivalence
public import Papers.DixmierSpectra260926319v2.Certificate.StrictBorelComparison

/-!
# The eventual-equality and full binary shift quotients under CH
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

/-- A Borel classifier for the full binary shift would classify eventual
equality via the original reduction. -/
theorem not_quotientHasBorelClassifier_paperEInfinity :
    ¬ QuotientHasBorelClassifier paperEInfinityPresentation := by
  rintro ⟨c, hc, hClassifier⟩
  obtain ⟨f, hf, hReduction⟩ := e0_strictBorelReduces_paperEInfinity.1
  exact not_quotientHasBorelClassifier_eventualEquality
    ⟨c ∘ f, hc.comp hf, fun x y => (hReduction x y).trans
      ((paperEInfinityPresentation_rel_iff (f x) (f y)).symm.trans (hClassifier (f x) (f y)))⟩

/-- The two specific quotients in TeX 4332–4335 are measurably isomorphic
under CH, with the strict Borel comparison of their presenting relations. -/
theorem paper_eventualEquality_paperEInfinity_of_CH
    (hCH : (Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1) :
    Nonempty (Quotient eventualEqualityPresentation.relation ≃ᵐ
      Quotient paperEInfinityPresentation.relation) ∧
      StrictBorelReduces beckerKechrisE0 paperEInfinity :=
  ⟨nonempty_measurableQuotientEquiv_of_CH_countable
      eventualEqualityPresentation paperEInfinityPresentation
      not_quotientHasBorelClassifier_eventualEquality
      not_quotientHasBorelClassifier_paperEInfinity
      countable_beckerKechrisE0_class countable_paperEInfinity_class hCH,
    e0_strictBorelReduces_paperEInfinity⟩

end Papers.DixmierSpectra260926319v2.Certificate
