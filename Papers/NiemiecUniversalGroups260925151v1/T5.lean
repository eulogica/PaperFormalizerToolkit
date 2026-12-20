module

public import Papers.NiemiecUniversalGroups260925151v1.T3
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Amalgamation
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CodeValues
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CodeExtension
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CodeAmalgamation
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CodeBaire
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.UniverseTransport

/-! Generic metric completions on the explicit countable groups. -/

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

-- @node: thm:generic-metric-completion-is-isomorphic-to-niemiecs-universal-group
/-- For a family of abelian groups with group norms, assume
[Niemiec's characterization of the family](hyp:niemiecCharacterization_of_gate),
[Niemiec's characterization by approximate
extension](hyp:niemiecApproximateCharacterization_of_gate)
and [amalgamation of valued groups](hyp:valuedAmalgamation_of_gate). For
[a diameter parameter](hyp:r) [equal to one or infinity](hyp:hr) and
[an exponent parameter](hyp:N) [equal to zero or at least two](hyp:hN),
[the invariant values on the designated countable group whose completions are isometrically
isomorphic as groups to the corresponding Niemiec group form a dense set and contain a
countable intersection of dense open sets](goal). -/
theorem genericCompletionIsNiemiec
    (niemiecCharacterization_of_gate : niemiecCharacterization U v)
    (niemiecApproximateCharacterization_of_gate :
      niemiecApproximateCharacterization U v niemiecCharacterization_of_gate)
    (valuedAmalgamation_of_gate : valuedAmalgamation.{u})
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r) (N : ℕ) (hN : ValidExponentParameter N) :
    Dense (NiemiecCompletionValues U v r N) ∧
      NiemiecCompletionValues U v r N ∈ residual (invariantValues (gammaFraisse N) r) :=
  by
    have ha := valuedAmalgamation_universe_down valuedAmalgamation_of_gate
    obtain ⟨hd, hres⟩ := dense_residual_satisfiesCodedExtensionTests ha r hr N hN
    have hsub : {lam : invariantValues (gammaFraisse N) r |
        SatisfiesCodedExtensionTests r N lam} ⊆ NiemiecCompletionValues U v r N := by
      intro lam ht
      have : Countable (gammaFraisse N) := gamma_countable N
      let G := ULift.{u} (gammaFraisse N)
      let e : G ≃+ gammaFraisse N := AddEquiv.ulift
      let p := transportedGroupValue e lam.val
      have htor : IsAddTorsion G := by
        intro x
        obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
          (gamma_isAddTorsion N hN (e x))
        apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        refine ⟨n, hn, e.injective ?_⟩
        simpa only [map_nsmul, map_zero] using hx
      have hc : InValuedClass G p r N := inValuedClass_transport e lam.val
        (countableTorsion_inValuedClass lam (gamma_isAddTorsion N hN) (gamma_annihilates N))
      have hq : QValued G p (codeValues lam.val) :=
        ⟨fun x ↦ (qValued_codeValues lam.val).range_mem (e x)⟩
      have hext : ApproximateExtensionProperty p r N (codeValues lam.val) :=
        approximateExtensionProperty_transport e lam.val
          (approximateExtensionProperty_of_codedTests lam ht)
      have hden : DenseFiniteOrderElements G p := by
        have heq : {x : WithValue G p | IsOfFinAddOrder x} = Set.univ := by
          ext x
          exact iff_true_intro (htor x)
        change Dense {x : WithValue G p | IsOfFinAddOrder x}
        rw [heq]
        exact dense_univ
      obtain ⟨F⟩ := niemiecApproximateCharacterization_of_gate r hr N hN
        (codeValues lam.val) (admissibleValues_codeValues lam.val) G p inferInstance
        hc hq hext hden
      let E := transportedCompletionEquiv e lam.val
      let EI : valuedCompletion G p ≃ᵢ valuedCompletion (gammaFraisse N) lam.val :=
        ⟨E.val.toEquiv, E.property⟩
      exact ⟨⟨E.val.symm.trans F.val, F.property.comp EI.symm.isometry⟩⟩
    exact ⟨hd.mono hsub, Filter.mem_of_superset hres hsub⟩

end Papers.NiemiecUniversalGroups260925151v1
