module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelQuotientComparisonSyntax

/-!
# Uniqueness of the represented Borel quotient

The four internal sets are determined by the representative carrier,
relation, generators, and omega. The comparison formula can therefore
be applied using any supplied presentations of the two quotients.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

private theorem internalQuotientProjection_subset (Z : ZFCModel)
    {a relation graph graph' : Z.1.Carrier}
    (hGraph : IsInternalQuotientProjection Z.1 a relation graph)
    (hGraph' : IsInternalQuotientProjection Z.1 a relation graph') :
    InternalSubset Z.1 graph graph' := by
  intro entry hEntry
  obtain ⟨x, c, _, hPair⟩ := hGraph.1.1 entry hEntry
  have hValue : InternalFunctionValue Z.1 graph x c := ⟨entry, hEntry, hPair⟩
  obtain ⟨entry', hEntry', hPair'⟩ := (hGraph'.2 x c).mpr ((hGraph.2 x c).mp hValue)
  have hEq := ForcingSemantics.NameRankFormula.zfcModel_kuratowskiPair_unique Z hPair hPair'
  exact hEq.symm ▸ hEntry'

/-- Extensionality identifies the witnesses of any two presentations. -/
theorem internalBorelQuotientPresentation_unique (Z : ZFCModel)
    {omega a relation topology family q graph quotientFamily
      family' q' graph' quotientFamily' : Z.1.Carrier}
    (h : IsInternalBorelQuotientPresentation Z.1 omega a relation topology
      family q graph quotientFamily)
    (h' : IsInternalBorelQuotientPresentation Z.1 omega a relation topology
      family' q' graph' quotientFamily') :
    family = family' ∧ q = q' ∧ graph = graph' ∧ quotientFamily = quotientFamily' := by
  rcases h with ⟨hFamily, hCarrier, hGraph, hQuotientFamily⟩
  rcases h' with ⟨hFamily', hCarrier', hGraph', hQuotientFamily'⟩
  have hFamilyEq : family = family' :=
    Z.2.extensionality family family' fun u =>
      ⟨hFamily.2.2 family' hFamily'.1 hFamily'.2.1 u,
        hFamily'.2.2 family hFamily.1 hFamily.2.1 u⟩
  have hCarrierEq : q = q' :=
    Z.2.extensionality q q' fun c => (hCarrier c).trans (hCarrier' c).symm
  have hGraphEq : graph = graph' :=
    Z.2.extensionality graph graph' fun p =>
      ⟨internalQuotientProjection_subset Z hGraph hGraph' p,
        internalQuotientProjection_subset Z hGraph' hGraph p⟩
  subst family'
  subst q'
  subst graph'
  exact ⟨rfl, rfl, rfl, Z.2.extensionality quotientFamily quotientFamily' fun v =>
    (hQuotientFamily v).trans (hQuotientFamily' v).symm⟩

/-- Once the presentations have been constructed, the internal formula
asserts precisely a Borel isomorphism between their quotient sets. -/
theorem internalBorelQuotientComparisonFormula_realizes_iff_of_presentations
    {α : Type*} (Z : ZFCModel) (v : α → Z.1.Carrier)
    (omega a₀ relation₀ topology₀ a₁ relation₁ topology₁ : α)
    {family₀ q₀ graph₀ quotientFamily₀ family₁ q₁ graph₁ quotientFamily₁ : Z.1.Carrier}
    (h₀ : IsInternalBorelQuotientPresentation Z.1 (v omega) (v a₀) (v relation₀) (v topology₀)
      family₀ q₀ graph₀ quotientFamily₀)
    (h₁ : IsInternalBorelQuotientPresentation Z.1 (v omega) (v a₁) (v relation₁) (v topology₁)
      family₁ q₁ graph₁ quotientFamily₁) :
    (internalBorelQuotientComparisonFormula omega a₀ relation₀ topology₀
      a₁ relation₁ topology₁).Realize v ↔
    HasInternalQuotientBorelIso Z.1 q₀ quotientFamily₀ q₁ quotientFamily₁ := by
  rw [internalBorelQuotientComparisonFormula_realizes]
  constructor
  · rintro ⟨family₀', q₀', graph₀', quotientFamily₀', family₁', q₁', graph₁', quotientFamily₁',
      h₀', h₁', hIso⟩
    obtain ⟨_, hQ₀, _, hF₀⟩ := internalBorelQuotientPresentation_unique Z h₀' h₀
    obtain ⟨_, hQ₁, _, hF₁⟩ := internalBorelQuotientPresentation_unique Z h₁' h₁
    simpa only [hQ₀, hQ₁, hF₀, hF₁] using hIso
  · intro hIso
    exact ⟨family₀, q₀, graph₀, quotientFamily₀, family₁, q₁, graph₁, quotientFamily₁,
      h₀, h₁, hIso⟩

end Papers.DixmierSpectra260926319v2.Certificate
