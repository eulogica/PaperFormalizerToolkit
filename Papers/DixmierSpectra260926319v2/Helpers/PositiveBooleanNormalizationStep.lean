module

public import Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanQuotient
import Mathlib.Tactic.FinCases

/-!
# Normalization with positive coefficients

Filter zero coefficients from the normalized graph. The operation remains total and functional,
and every output entry has a positive Boolean coefficient.
-/

public section

namespace Papers.DixmierSpectra260926319v2.Helpers.PositiveBooleanNormalizationStep

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationFibers
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)

/-- The normalized graph contains exactly the entries whose joined coefficient is nonzero. -/
@[expose] def IsPositiveNormalizationStep (previous node output : M.1.Carrier) : Prop :=
  ∀ entry, M.1.mem entry output ↔ ∃ child,
    (∃ b : B, IsNormalizationCoefficient M previous node child (A.encode b)) ∧
      normalizedCoefficient M A previous node child ≠ ⊥ ∧
      IsKuratowskiPair M.1 child (A.encode (normalizedCoefficient M A previous node child)) entry

private theorem comp_cons (f : α → β) (a : α) (as : Fin n → α) :
    f ∘ Matrix.vecCons a as = Matrix.vecCons (f a) (f ∘ as) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem comp_nil (f : α → β) : f ∘ (![] : Fin 0 → α) = ![] :=
  funext (fun i ↦ Fin.elim0 i)

private noncomputable def positiveEntryFormula : MembershipLanguage.Formula (Fin 2) :=
  Formula.iExs (Fin 2)
    (NameFormula.kuratowskiPair.relabel ![Sum.inr 0, Sum.inr 1, Sum.inl 1] ⊓
      ((Term.var (Sum.inr 1)).equal (Term.var (Sum.inl 0))).not)

private theorem positiveEntryFormula_realizes (zero entry : M.1.Carrier) :
    positiveEntryFormula.Realize ![zero, entry] ↔
      ∃ child coefficient, IsKuratowskiPair M.1 child coefficient entry ∧ coefficient ≠ zero := by
  simp only [positiveEntryFormula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_not,
    Formula.realize_equal, Formula.realize_relabel, Term.realize_var, comp_cons, comp_nil,
    Sum.elim_inl, Sum.elim_inr, NameFormula.kuratowskiPair_realizes]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w 0, w 1, hw⟩, fun ⟨child, c, h⟩ ↦ ⟨![child, c], h⟩⟩

private def IsNonzeroFilter (full output : M.1.Carrier) : Prop :=
  ∀ entry, M.1.mem entry output ↔ M.1.mem entry full ∧ ∃ child coefficient,
    IsKuratowskiPair M.1 child coefficient entry ∧ coefficient ≠ A.encode ⊥

private theorem nonzeroFilter_iff_positiveStep (previous node full output : M.1.Carrier)
    (hFull : IsNormalizationStep M A previous node full) :
    IsNonzeroFilter M A full output ↔ IsPositiveNormalizationStep M A previous node output := by
  have hEntry (entry : M.1.Carrier) :
      (M.1.mem entry full ∧ ∃ child coefficient,
        IsKuratowskiPair M.1 child coefficient entry ∧ coefficient ≠ A.encode ⊥) ↔
      ∃ child, (∃ b : B, IsNormalizationCoefficient M previous node child (A.encode b)) ∧
        normalizedCoefficient M A previous node child ≠ ⊥ ∧
        IsKuratowskiPair M.1 child (A.encode (normalizedCoefficient M A previous node child))
          entry := by
    constructor
    · rintro ⟨he, child, coefficient, hPair, hNonzero⟩
      obtain ⟨child', hSupport, hFullPair⟩ := (hFull entry).mp he
      obtain ⟨_, hCoefficient⟩ :=
        NameRankFormula.zfcModel_kuratowskiPair_injective M hFullPair hPair
      refine ⟨child', hSupport, ?_, hFullPair⟩
      intro hz
      exact hNonzero (hCoefficient.symm.trans (congrArg A.encode hz))
    · rintro ⟨child, hSupport, hNonzero, hPair⟩
      exact ⟨(hFull entry).mpr ⟨child, hSupport, hPair⟩, child,
        A.encode (normalizedCoefficient M A previous node child), hPair,
        fun h ↦ hNonzero (A.encode_injective h)⟩
  exact ⟨fun h entry ↦ (h entry).trans (hEntry entry),
    fun h entry ↦ (h entry).trans (hEntry entry).symm⟩

private theorem zfcModel_nonzeroFilter (full : M.1.Carrier) :
    ∃ output, IsNonzeroFilter M A full output := by
  obtain ⟨output, hOutput⟩ := M.2.separation
    (φ := NameRankFormula.asBounded positiveEntryFormula) (params := ![A.encode ⊥]) full
  refine ⟨output, fun entry ↦ (hOutput entry).trans (and_congr Iff.rfl ?_)⟩
  have hIndex : Fin.snoc ![A.encode ⊥] entry = ![A.encode ⊥, entry] := by
    funext i
    fin_cases i <;> rfl
  change (NameRankFormula.asBounded positiveEntryFormula).Realize (fun e ↦ nomatch e)
    (Fin.snoc ![A.encode ⊥] entry) ↔ _
  exact (NameRankFormula.realize_asBounded positiveEntryFormula M.1 _).trans
    (by rw [hIndex]; exact positiveEntryFormula_realizes M (A.encode ⊥) entry)

theorem zfcModel_positiveNormalizationStep (previous node : M.1.Carrier) :
    ∃! output, IsPositiveNormalizationStep M A previous node output := by
  obtain ⟨full, hFull, _⟩ := zfcModel_normalizationStep M A previous node
  obtain ⟨output, hOutput⟩ := zfcModel_nonzeroFilter M A full
  have hStep := (nonzeroFilter_iff_positiveStep M A previous node full output hFull).mp hOutput
  exact ⟨output, hStep, fun other hOther ↦ M.2.extensionality other output
    (fun entry ↦ (hOther entry).trans (hStep entry).symm)⟩

theorem positiveNormalizationStep_isFunction {previous node output : M.1.Carrier}
    (hStep : IsPositiveNormalizationStep M A previous node output) :
    MCompleteBooleanAlgebra.IsBooleanNameFunctionCode A output := by
  intro p q child b c hp hq hPairP hPairQ
  obtain ⟨childP, _, _, hP⟩ := (hStep p).mp hp
  obtain ⟨childQ, _, _, hQ⟩ := (hStep q).mp hq
  obtain ⟨rfl, hb⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hP hPairP
  obtain ⟨rfl, hc⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hQ hPairQ
  exact hb.symm.trans hc

/-- Free variables are the Boolean carrier, zero code, node, predecessor graph and output. -/
noncomputable def positiveNormalizationStepFormula
    (order : MembershipLanguage.BoundedFormula Empty 2) : MembershipLanguage.Formula (Fin 5) :=
  Formula.iExs (Fin 1)
    ((normalizationStepFormula order).relabel ![Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inr 0] ⊓
      Formula.iAlls (Fin 1)
        ((membershipSymbol.formula₂ (Term.var (Sum.inr 0))
          (Term.var (Sum.inl (Sum.inl 4)))).iff
          (membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inr 0))) ⊓
            positiveEntryFormula.relabel ![Sum.inl (Sum.inl 1), Sum.inr 0])))

theorem positiveNormalizationStepFormula_realizes (previous node output : M.1.Carrier) :
    (positiveNormalizationStepFormula A.orderFormula).Realize
        ![A.carrierCode, A.encode ⊥, node, previous, output] ↔
      IsPositiveNormalizationStep M A previous node output := by
  simp only [positiveNormalizationStepFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_iff, Formula.realize_rel₂, Formula.realize_relabel,
    Term.realize_var, MembershipModel.relMap_membership, comp_cons, comp_nil,
    Sum.elim_inl, Sum.elim_inr, positiveEntryFormula_realizes M]
  constructor
  · rintro ⟨w, hFull, hFilter⟩
    have hFull' := (normalizationStepFormula_realizes M A previous node (w 0)).mp hFull
    exact (nonzeroFilter_iff_positiveStep M A previous node (w 0) output hFull').mp
      (fun entry ↦ hFilter ![entry])
  · intro hStep
    obtain ⟨full, hFull, _⟩ := zfcModel_normalizationStep M A previous node
    have hFilter := (nonzeroFilter_iff_positiveStep M A previous node full output hFull).mpr hStep
    exact ⟨![full], (normalizationStepFormula_realizes M A previous node full).mpr hFull,
      fun w ↦ hFilter (w 0)⟩

noncomputable def positiveNormalizationStepOperation
    (order : MembershipLanguage.BoundedFormula Empty 2) :
    MembershipLanguage.BoundedFormula Empty 5 :=
  asOperationFormula (positiveNormalizationStepFormula order)

theorem positiveNormalizationStepOperation_realizes (previous node output : M.1.Carrier) :
    OperationFormulaRealizes M.1 ![A.carrierCode, A.encode ⊥]
      (positiveNormalizationStepOperation A.orderFormula) node previous output ↔
        IsPositiveNormalizationStep M A previous node output := by
  rw [positiveNormalizationStepOperation, OperationFormulaRealizes_asOperationFormula]
  have hIndex : Fin.snoc (Fin.snoc (Fin.snoc ![A.carrierCode, A.encode ⊥] node) previous) output =
      ![A.carrierCode, A.encode ⊥, node, previous, output] := by
    funext i
    fin_cases i <;> rfl
  rw [hIndex]
  exact positiveNormalizationStepFormula_realizes M A previous node output

theorem positiveNormalizationStepOperation_totalFunctional :
    IsTotalFunctionalOperationFormula M.1 ![A.carrierCode, A.encode ⊥]
      (positiveNormalizationStepOperation A.orderFormula) := by
  constructor
  · intro node previous
    obtain ⟨output, hStep, _⟩ := zfcModel_positiveNormalizationStep M A previous node
    exact ⟨output, (positiveNormalizationStepOperation_realizes M A previous node output).mpr hStep⟩
  · intro node previous x y hx hy
    have hX := (positiveNormalizationStepOperation_realizes M A previous node x).mp hx
    have hY := (positiveNormalizationStepOperation_realizes M A previous node y).mp hy
    exact M.2.extensionality x y (fun entry ↦ (hX entry).trans (hY entry).symm)

end Papers.DixmierSpectra260926319v2.Helpers.PositiveBooleanNormalizationStep

end
