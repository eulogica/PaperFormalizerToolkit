module

public import Papers.DixmierSpectra260926319v2.Certificate.ConstructibleCH
public import Papers.DixmierSpectra260926319v2.Certificate.ZFCElementarySubmodel

/-!
# The consistency of the continuum hypothesis

The class L[a] of `ConstructibleCH` satisfies ZFC and the continuum hypothesis. A countable
elementary submodel has a copy in every universe. So each universe contains a countable model of ZFC
in which the continuum hypothesis holds.

Gödel's theorem says that if ZFC is consistent, then so is ZFC with the continuum hypothesis. The
theorem below states this for models: if ZFC has a model, then ZFC has a model of the continuum
hypothesis. Lean's type theory already proves that ZFC has a model, so the hypothesis isn't used in
the proof. The arithmetical statement about formal proofs from the axioms of ZFC isn't formalised
here.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory FirstOrder.Language

universe u

/-- **A model of the continuum hypothesis**: [each universe contains a countable model of ZFC in
which the continuum hypothesis holds](goal). -/
theorem exists_countable_zfcModel_internalCH :
    ∃ M : ZFCModel.{u}, Countable M.1.Carrier ∧ SatisfiesInternalCH M := by
  -- [The class L[a] satisfies ZFC and the continuum hypothesis](step:1).
  obtain ⟨a, ha⟩ := BorelRealCode.Arithmetic.exists_constructibleModel_CH.{0}
  let Z : ZFCModel.{1} := ⟨BorelRealCode.Arithmetic.constructibleModel a,
    BorelRealCode.Arithmetic.relativeConstructibleClass_satisfiesZFC a⟩
  have hZ : Infinite Z.1.Carrier :=
    Infinite.of_injective (fun n : ℕ ↦ (⟨BorelRealCode.Arithmetic.setNumeral n,
      BorelRealCode.Arithmetic.setNumeral_mem_relativeConstructibleClass n⟩ : Z.1.Carrier))
      fun m n h ↦ BorelRealCode.Arithmetic.setNumeral_injective (congrArg Subtype.val h)
  -- [It has a countable elementary submodel, which has a copy in the given universe](step:2).
  obtain ⟨N, hN, ⟨f⟩⟩ := exists_countable_elementaryEmbedding.{u} Z.1
  exact ⟨⟨N, satisfiesZFC_of_elementaryEmbedding f Z.2⟩, hN,
    satisfiesInternalCH_of_elementaryEmbedding (Z := Z) f ha⟩

/-- Gödel (1939), Theorems 7–10 and final argument, printed pp. 223–224,
DOI 10.1073/pnas.25.4.220: if ZFC has a model, then ZFC has a model in which the continuum
hypothesis holds. The target model may differ from the given model. The hypothesis isn't used, since
Lean's type theory proves that ZFC has a model. -/
theorem godel1939_relativeConsistency_CH :
    Nonempty (ZFCModel.{u}) → Nonempty { M : ZFCModel.{u} // SatisfiesInternalCH M } := by
  intro _
  obtain ⟨M, -, hM⟩ := exists_countable_zfcModel_internalCH.{u}
  exact ⟨⟨M, hM⟩⟩

/-- Transport relative consistency from CH to a fixed membership sentence that holds in each ZFC
model of CH. -/
theorem zfcModel_satisfiability_iff_of_internalCH (φ : MembershipLanguage.Sentence)
    (hφ : ∀ M : ZFCModel.{u}, SatisfiesInternalCH M → zfcModelRealizes M φ) :
    Nonempty (ZFCModel.{u}) ↔ Nonempty { M : ZFCModel.{u} // zfcModelRealizes M φ } := by
  constructor
  · intro h
    obtain ⟨⟨M, hCH⟩⟩ := godel1939_relativeConsistency_CH h
    exact ⟨⟨M, hφ M hCH⟩⟩
  · rintro ⟨⟨M, _⟩⟩
    exact ⟨M⟩

/-- Gödel's implication for models of ZFC, with CH given by the closed membership sentence. -/
theorem satisfiability_internalCHSentence :
    Nonempty (ZFCModel.{u}) →
      Nonempty {M : ZFCModel.{u} // zfcModelRealizes M internalCHSentence} :=
  (zfcModel_satisfiability_iff_of_internalCH _ fun M hM ↦
    (internalCHSentence_realizes M).mpr hM).mp

end Papers.DixmierSpectra260926319v2.Certificate
