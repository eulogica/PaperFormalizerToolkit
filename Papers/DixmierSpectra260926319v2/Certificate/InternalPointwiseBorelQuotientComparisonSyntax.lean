module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalPointwiseTopologyPresentation
public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelQuotientOmega

/-!
# Comparing internal quotients with constructed pointwise topologies

The formula binds omega, both pointwise topologies, and both Borel
quotient presentations. Its inputs are the two represented state
carriers, evaluation coordinate families, scalar open families,
and relation graphs.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

/-- The comparison formula with the pointwise topology witnesses bound. -/
@[no_expose] noncomputable def internalPointwiseBorelQuotientComparisonFormula {α : Type*}
    (a₀ coordinates₀ scalarOpens₀ relation₀ a₁ coordinates₁ scalarOpens₁ relation₁ : α) :
    MembershipLanguage.Formula α :=
  exOne fun i omega => internalOmegaFormula omega ⊓
    exOne fun j t₀ => exOne fun k t₁ =>
      internalPointwiseTopologyPresentationFormula (k (j omega)) (k (j (i a₀)))
        (k (j (i coordinates₀))) (k (j (i scalarOpens₀))) (k t₀) ⊓
      (internalPointwiseTopologyPresentationFormula (k (j omega)) (k (j (i a₁)))
          (k (j (i coordinates₁))) (k (j (i scalarOpens₁))) t₁ ⊓
        internalBorelQuotientComparisonFormula (k (j omega))
          (k (j (i a₀))) (k (j (i relation₀))) (k t₀)
          (k (j (i a₁))) (k (j (i relation₁))) t₁)

theorem internalPointwiseBorelQuotientComparisonFormula_realizes {α : Type*}
    (M : MembershipModel) (v : α → M.Carrier)
    (a₀ coordinates₀ scalarOpens₀ relation₀ a₁ coordinates₁ scalarOpens₁ relation₁ : α) :
    (internalPointwiseBorelQuotientComparisonFormula a₀ coordinates₀ scalarOpens₀ relation₀
      a₁ coordinates₁ scalarOpens₁ relation₁).Realize v ↔
    ∃ omega : M.Carrier, IsInternalOmega M omega ∧
      ∃ t₀ t₁ : M.Carrier,
        IsInternalPointwiseTopologyPresentation M omega (v a₀) (v coordinates₀) (v scalarOpens₀) t₀ ∧
        IsInternalPointwiseTopologyPresentation M omega (v a₁) (v coordinates₁) (v scalarOpens₁) t₁ ∧
        ∃ family₀ q₀ graph₀ quotientFamily₀ family₁ q₁ graph₁ quotientFamily₁ : M.Carrier,
          IsInternalBorelQuotientPresentation M omega (v a₀) (v relation₀) t₀
            family₀ q₀ graph₀ quotientFamily₀ ∧
          IsInternalBorelQuotientPresentation M omega (v a₁) (v relation₁) t₁
            family₁ q₁ graph₁ quotientFamily₁ ∧
          HasInternalQuotientBorelIso M q₀ quotientFamily₀ q₁ quotientFamily₁ := by
  simp only [internalPointwiseBorelQuotientComparisonFormula, realize_exOne M,
    Formula.realize_inf, internalOmegaFormula_realizes M,
    internalPointwiseTopologyPresentationFormula_realizes M,
    internalBorelQuotientComparisonFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

/-- Comparison of the constructed presentations is exact even when the formula chooses
different witnesses for their pointwise topologies and quotient structures. -/
theorem internalPointwiseBorelQuotientComparisonFormula_realizes_iff_of_presentations
    {α : Type*} (Z : ZFCModel) (v : α → Z.1.Carrier)
    (a₀ coordinates₀ scalarOpens₀ relation₀ a₁ coordinates₁ scalarOpens₁ relation₁ : α)
    {omega t₀ t₁ family₀ q₀ graph₀ quotientFamily₀ family₁ q₁ graph₁ quotientFamily₁ : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega)
    (hTop₀ : IsInternalPointwiseTopologyPresentation Z.1 omega (v a₀) (v coordinates₀)
      (v scalarOpens₀) t₀)
    (hTop₁ : IsInternalPointwiseTopologyPresentation Z.1 omega (v a₁) (v coordinates₁)
      (v scalarOpens₁) t₁)
    (hQuot₀ : IsInternalBorelQuotientPresentation Z.1 omega (v a₀) (v relation₀) t₀
      family₀ q₀ graph₀ quotientFamily₀)
    (hQuot₁ : IsInternalBorelQuotientPresentation Z.1 omega (v a₁) (v relation₁) t₁
      family₁ q₁ graph₁ quotientFamily₁) :
    (internalPointwiseBorelQuotientComparisonFormula a₀ coordinates₀ scalarOpens₀ relation₀
      a₁ coordinates₁ scalarOpens₁ relation₁).Realize v ↔
    HasInternalQuotientBorelIso Z.1 q₀ quotientFamily₀ q₁ quotientFamily₁ := by
  rw [internalPointwiseBorelQuotientComparisonFormula_realizes]
  constructor
  · rintro ⟨omega', hOmega', t₀', t₁', hTop₀', hTop₁',
      family₀', q₀', graph₀', quotientFamily₀', family₁', q₁', graph₁', quotientFamily₁',
      hQuot₀', hQuot₁', hIso⟩
    have hOmegaEq := zfcModel_internalOmega_unique Z hOmega' hOmega
    subst omega'
    have hTopEq₀ := zfcModel_internalPointwiseTopologyPresentation_unique Z hTop₀' hTop₀
    have hTopEq₁ := zfcModel_internalPointwiseTopologyPresentation_unique Z hTop₁' hTop₁
    subst t₀'
    subst t₁'
    obtain ⟨_, hQ₀, _, hF₀⟩ := internalBorelQuotientPresentation_unique Z hQuot₀' hQuot₀
    obtain ⟨_, hQ₁, _, hF₁⟩ := internalBorelQuotientPresentation_unique Z hQuot₁' hQuot₁
    simpa only [hQ₀, hF₀, hQ₁, hF₁] using hIso
  · intro hIso
    exact ⟨omega, hOmega, t₀, t₁, hTop₀, hTop₁,
      family₀, q₀, graph₀, quotientFamily₀, family₁, q₁, graph₁, quotientFamily₁,
      hQuot₀, hQuot₁, hIso⟩

end Papers.DixmierSpectra260926319v2.Certificate
