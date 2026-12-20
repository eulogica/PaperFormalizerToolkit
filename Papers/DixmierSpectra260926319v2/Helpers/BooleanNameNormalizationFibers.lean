module

public import Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyCoverage
public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula
import Mathlib.Tactic.FinCases

/-!
# Coefficient fibers for Boolean-name normalization

When several children normalize to the same function name, their coefficients must be joined.
The fibers and their joins are defined in the membership language and collected inside the model.
-/

public section

namespace Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationFibers

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.ModelInternalRecursion

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)

/-- An original entry with this coefficient has a child mapped to `child` by `previous`. -/
@[expose] def IsNormalizationCoefficient (previous node child coefficient : M.1.Carrier) : Prop :=
  ∃ old entry lookup, M.1.mem entry node ∧ IsKuratowskiPair M.1 old coefficient entry ∧
    M.1.mem lookup previous ∧ IsKuratowskiPair M.1 old child lookup

private theorem comp_cons (f : α → β) (a : α) (as : Fin n → α) :
    f ∘ Matrix.vecCons a as = Matrix.vecCons (f a) (f ∘ as) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem comp_nil (f : α → β) : f ∘ (![] : Fin 0 → α) = ![] :=
  funext (fun i ↦ Fin.elim0 i)

/-- Free variables are the previous graph, original name, normalized child and coefficient. -/
noncomputable def normalizationCoefficientFiberFormula : MembershipLanguage.Formula (Fin 4) :=
  Formula.iExs (Fin 3)
    (membershipSymbol.formula₂ (Term.var (Sum.inr 1)) (Term.var (Sum.inl 1)) ⊓
      NameFormula.kuratowskiPair.relabel ![Sum.inr 0, Sum.inl 3, Sum.inr 1] ⊓
      membershipSymbol.formula₂ (Term.var (Sum.inr 2)) (Term.var (Sum.inl 0)) ⊓
      NameFormula.kuratowskiPair.relabel ![Sum.inr 0, Sum.inl 2, Sum.inr 2])

theorem normalizationCoefficientFiberFormula_realizes
    (previous node child coefficient : M.1.Carrier) :
    normalizationCoefficientFiberFormula.Realize ![previous, node, child, coefficient] ↔
      IsNormalizationCoefficient M previous node child coefficient := by
  simp only [normalizationCoefficientFiberFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_rel₂, Formula.realize_relabel, Term.realize_var,
    MembershipModel.relMap_membership, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
    NameFormula.kuratowskiPair_realizes, IsNormalizationCoefficient, and_assoc]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w 0, w 1, w 2, hw⟩,
    fun ⟨old, entry, lookup, h⟩ ↦ ⟨![old, entry, lookup], h⟩⟩

/-- The Boolean coefficients of original children sharing the same normalized child. -/
@[expose] def normalizationFiber (previous node child : M.1.Carrier) : Set B :=
  {b | IsNormalizationCoefficient M previous node child (A.encode b)}

theorem zfcModel_normalizationFiberSupremum (previous node child : M.1.Carrier) :
    ∃ X b, A.IsSubsetCode X ∧ A.IsSupremumCode X b ∧
      ∀ c, M.1.mem (A.encode c) X ↔ c ∈ normalizationFiber M A previous node child := by
  obtain ⟨X, b, hX, hb, hValues⟩ := A.zfcModel_booleanSupremumOfFormula M
    normalizationCoefficientFiberFormula ![previous, node, child]
  refine ⟨X, b, hX, hb, fun c ↦ ?_⟩
  have hIndex : Fin.snoc ![previous, node, child] (A.encode c) =
      ![previous, node, child, A.encode c] := by
    funext i
    fin_cases i <;> rfl
  refine (hValues c).trans ?_
  rw [hIndex]
  exact normalizationCoefficientFiberFormula_realizes M previous node child (A.encode c)

/-- Choose the join of exactly the represented coefficient fiber. -/
noncomputable def normalizedCoefficient (previous node child : M.1.Carrier) : B :=
  Classical.choose
    (Classical.choose_spec (zfcModel_normalizationFiberSupremum M A previous node child))

theorem normalizedCoefficient_isLUB (previous node child : M.1.Carrier) :
    IsLUB (normalizationFiber M A previous node child)
      (normalizedCoefficient M A previous node child) := by
  let X := Classical.choose (zfcModel_normalizationFiberSupremum M A previous node child)
  have hSpec := Classical.choose_spec
    (Classical.choose_spec (zfcModel_normalizationFiberSupremum M A previous node child))
  have hSup : A.IsSupremumCode X (normalizedCoefficient M A previous node child) := hSpec.2.1
  have hValues : ∀ c, M.1.mem (A.encode c) X ↔ c ∈ normalizationFiber M A previous node child :=
    hSpec.2.2
  exact ⟨fun c hc ↦ hSup.1 c ((hValues c).mpr hc),
    fun d hd ↦ hSup.2 d (fun c hc ↦ hd ((hValues c).mp hc))⟩

theorem normalizationCoefficient_le_join (previous node child : M.1.Carrier) (b : B)
    (hb : IsNormalizationCoefficient M previous node child (A.encode b)) :
    b ≤ normalizedCoefficient M A previous node child :=
  (normalizedCoefficient_isLUB M A previous node child).1 hb

theorem normalizedCoefficient_le_iff (previous node child : M.1.Carrier) (b : B) :
    normalizedCoefficient M A previous node child ≤ b ↔
      ∀ c, IsNormalizationCoefficient M previous node child (A.encode c) → c ≤ b :=
  ⟨fun h c hc ↦ (normalizationCoefficient_le_join M A previous node child c hc).trans h,
    fun h ↦ (normalizedCoefficient_isLUB M A previous node child).2 h⟩

/-- Free variables are the Boolean carrier, previous graph, original name and normalized child. -/
noncomputable def normalizationInputFormula : MembershipLanguage.Formula (Fin 4) :=
  Formula.iExs (Fin 1)
    (membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
      normalizationCoefficientFiberFormula.relabel ![Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 0])

theorem normalizationInputFormula_realizes (previous node child : M.1.Carrier) :
    normalizationInputFormula.Realize ![A.carrierCode, previous, node, child] ↔
      ∃ b : B, IsNormalizationCoefficient M previous node child (A.encode b) := by
  simp only [normalizationInputFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_rel₂, Formula.realize_relabel, Term.realize_var,
    MembershipModel.relMap_membership, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨w, hw, hFiber⟩
    obtain ⟨b, hb⟩ := (A.encode_mem_iff (w 0)).mp hw
    refine ⟨b, ?_⟩
    rw [hb]
    exact (normalizationCoefficientFiberFormula_realizes M previous node child (w 0)).mp hFiber
  · rintro ⟨b, hb⟩
    exact ⟨![A.encode b], (A.encode_mem_iff _).mpr ⟨b, rfl⟩,
      (normalizationCoefficientFiberFormula_realizes M previous node child (A.encode b)).mpr hb⟩

/-- Separation forms exactly the normalized children with a nonempty coefficient fiber. -/
theorem zfcModel_normalizationInputDomain (previous node : M.1.Carrier) :
    ∃ domain, ∀ child, M.1.mem child domain ↔
      ∃ b : B, IsNormalizationCoefficient M previous node child (A.encode b) := by
  obtain ⟨u, hu⟩ := M.2.union previous
  obtain ⟨uu, huu⟩ := M.2.union u
  obtain ⟨domain, hDomain⟩ := M.2.separation
    (φ := NameRankFormula.asBounded normalizationInputFormula)
      (params := ![A.carrierCode, previous, node]) uu
  refine ⟨domain, fun child ↦ ?_⟩
  have hIndex : Fin.snoc ![A.carrierCode, previous, node] child =
      ![A.carrierCode, previous, node, child] := by
    funext i
    fin_cases i <;> rfl
  have hReal : M.1.realizesBounded (NameRankFormula.asBounded normalizationInputFormula)
      (Fin.snoc ![A.carrierCode, previous, node] child) ↔
        ∃ b : B, IsNormalizationCoefficient M previous node child (A.encode b) := by
    change (NameRankFormula.asBounded normalizationInputFormula).Realize (fun e ↦ nomatch e) _ ↔ _
    exact (NameRankFormula.realize_asBounded normalizationInputFormula M.1 _).trans
      (by rw [hIndex]; exact normalizationInputFormula_realizes M A previous node child)
  refine (hDomain child).trans ((and_congr Iff.rfl hReal).trans ?_)
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨b, old, entry, lookup, _, _, hLookup, hPair⟩ := h
  obtain ⟨single, unordered, _, hUnordered, hMembers⟩ := hPair
  exact (huu child).mpr ⟨unordered,
    (hu unordered).mpr ⟨lookup, hLookup, (hMembers unordered).mpr (Or.inr rfl)⟩,
    (hUnordered child).mpr (Or.inr rfl)⟩

private noncomputable def fiberSetFormula : MembershipLanguage.Formula (Fin 5) :=
  Formula.iAlls (Fin 1)
    ((membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 4))).iff
      (membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
        normalizationCoefficientFiberFormula.relabel
          ![Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 0]))

private theorem fiberSetFormula_realizes (C previous node child X : M.1.Carrier) :
    fiberSetFormula.Realize ![C, previous, node, child, X] ↔ ∀ c, M.1.mem c X ↔
      M.1.mem c C ∧ IsNormalizationCoefficient M previous node child c := by
  simp only [fiberSetFormula, Formula.realize_iAlls, Formula.realize_iff, Formula.realize_inf,
    Formula.realize_rel₂, Formula.realize_relabel, Term.realize_var,
    MembershipModel.relMap_membership, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
    normalizationCoefficientFiberFormula_realizes M]
  exact ⟨fun h c ↦ h ![c], fun h w ↦ h (w 0)⟩

/-- Free variables are the Boolean carrier, previous graph, original name, normalized child
and proposed coefficient. -/
noncomputable def normalizationCoefficientFormula
    (order : MembershipLanguage.BoundedFormula Empty 2) : MembershipLanguage.Formula (Fin 5) :=
  Formula.iExs (Fin 1)
    (fiberSetFormula.relabel ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 0] ⊓
      (supremumFormula order).relabel ![Sum.inl 0, Sum.inr 0, Sum.inl 4])

private theorem normalizationCoefficientFormula_realizes_data
    (previous node child output : M.1.Carrier) :
    (normalizationCoefficientFormula A.orderFormula).Realize
        ![A.carrierCode, previous, node, child, output] ↔
      ∃ X, (∀ c, M.1.mem c X ↔ M.1.mem c A.carrierCode ∧
        IsNormalizationCoefficient M previous node child c) ∧ A.IsSubsetCode X ∧
        ∃ b, A.encode b = output ∧ A.IsSupremumCode X b := by
  simp only [normalizationCoefficientFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_relabel, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
    fiberSetFormula_realizes M]
  constructor
  · rintro ⟨w, hCode, hSup⟩
    exact ⟨w 0, hCode, (supremumFormula_realizes M A (w 0) output).mp hSup⟩
  · rintro ⟨X, hCode, hSup⟩
    exact ⟨![X], hCode, (supremumFormula_realizes M A X output).mpr hSup⟩

private theorem normalizationFiber_isLUB_of_code
    (previous node child X : M.1.Carrier) (b : B)
    (hValues : ∀ c, M.1.mem (A.encode c) X ↔ c ∈ normalizationFiber M A previous node child)
    (hSup : A.IsSupremumCode X b) : IsLUB (normalizationFiber M A previous node child) b :=
  ⟨fun c hc ↦ hSup.1 c ((hValues c).mpr hc),
    fun d hd ↦ hSup.2 d (fun c hc ↦ hd ((hValues c).mp hc))⟩

/-- The first-order coefficient formula recognizes exactly the encoded join of the fiber. -/
theorem normalizationCoefficientFormula_realizes (previous node child output : M.1.Carrier) :
    (normalizationCoefficientFormula A.orderFormula).Realize
        ![A.carrierCode, previous, node, child, output] ↔
      output = A.encode (normalizedCoefficient M A previous node child) := by
  rw [normalizationCoefficientFormula_realizes_data]
  have hUnique (b : B) (hb : IsLUB (normalizationFiber M A previous node child) b) :
      b = normalizedCoefficient M A previous node child := by
    have hn := normalizedCoefficient_isLUB M A previous node child
    exact le_antisymm (hb.2 hn.1) (hn.2 hb.1)
  constructor
  · rintro ⟨X, hCode, _, b, hEncoded, hSup⟩
    have hValues (c : B) : M.1.mem (A.encode c) X ↔
        c ∈ normalizationFiber M A previous node child := by
      exact (hCode (A.encode c)).trans
        (and_iff_right ((A.encode_mem_iff _).mpr ⟨c, rfl⟩))
    have hLUB := normalizationFiber_isLUB_of_code M A previous node child X b hValues hSup
    exact hEncoded.symm.trans (congrArg A.encode (hUnique b hLUB))
  · rintro rfl
    obtain ⟨X, b, hX, hSup, hValues⟩ := zfcModel_normalizationFiberSupremum M A previous node child
    have hb := hUnique b (normalizationFiber_isLUB_of_code M A previous node child X b hValues hSup)
    refine ⟨X, ?_, hX, b, congrArg A.encode hb, hSup⟩
    intro c
    constructor
    · intro hc
      have hCarrier := hX c hc
      obtain ⟨d, hd⟩ := (A.encode_mem_iff c).mp hCarrier
      refine ⟨hCarrier, ?_⟩
      rw [← hd] at hc ⊢
      exact (hValues d).mp hc
    · rintro ⟨hc, hFiber⟩
      obtain ⟨d, rfl⟩ := (A.encode_mem_iff c).mp hc
      exact (hValues d).mpr hFiber

/-- A graph entry assigning the joined coefficient to a normalized child. -/
noncomputable def normalizationPairFormula
    (order : MembershipLanguage.BoundedFormula Empty 2) : MembershipLanguage.Formula (Fin 5) :=
  Formula.iExs (Fin 1)
    ((normalizationCoefficientFormula order).relabel
        ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 0] ⊓
      NameFormula.kuratowskiPair.relabel ![Sum.inl 3, Sum.inr 0, Sum.inl 4])

theorem normalizationPairFormula_realizes (previous node child entry : M.1.Carrier) :
    (normalizationPairFormula A.orderFormula).Realize
        ![A.carrierCode, previous, node, child, entry] ↔
      IsKuratowskiPair M.1 child (A.encode (normalizedCoefficient M A previous node child))
        entry := by
  simp only [normalizationPairFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_relabel, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
    NameFormula.kuratowskiPair_realizes]
  constructor
  · rintro ⟨w, hCoefficient, hPair⟩
    have hCode := (normalizationCoefficientFormula_realizes M A previous node child (w 0)).mp
      hCoefficient
    change IsKuratowskiPair M.1 child (w 0) entry at hPair
    rw [hCode] at hPair
    exact hPair
  · intro hPair
    exact ⟨![A.encode (normalizedCoefficient M A previous node child)],
      (normalizationCoefficientFormula_realizes M A previous node child _).mpr rfl, hPair⟩

/-- The normalized name assigns each supported child the join of all coefficients in its fiber. -/
@[expose] def IsNormalizationStep (previous node output : M.1.Carrier) : Prop :=
  ∀ entry, M.1.mem entry output ↔ ∃ child,
    (∃ b : B, IsNormalizationCoefficient M previous node child (A.encode b)) ∧
      IsKuratowskiPair M.1 child (A.encode (normalizedCoefficient M A previous node child)) entry

/-- Replacement forms one normalized graph entry for each supported child. -/
theorem zfcModel_normalizationStep (previous node : M.1.Carrier) :
    ∃! output, IsNormalizationStep M A previous node output := by
  obtain ⟨inputs, hInputs⟩ := zfcModel_normalizationInputDomain M A previous node
  have hFormula (child entry : M.1.Carrier) :
      (normalizationPairFormula A.orderFormula).Realize
          (Fin.snoc (Fin.snoc ![A.carrierCode, previous, node] child) entry) ↔
        IsKuratowskiPair M.1 child (A.encode (normalizedCoefficient M A previous node child))
          entry := by
    have hIndex : Fin.snoc (Fin.snoc ![A.carrierCode, previous, node] child) entry =
        ![A.carrierCode, previous, node, child, entry] := by
      funext i
      fin_cases i <;> rfl
    rw [hIndex]
    exact normalizationPairFormula_realizes M A previous node child entry
  have hUnique (child : M.1.Carrier) (_ : M.1.mem child inputs) :
      ∃! entry, (normalizationPairFormula A.orderFormula).Realize
        (Fin.snoc (Fin.snoc ![A.carrierCode, previous, node] child) entry) := by
    obtain ⟨entry, hPair⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M child
      (A.encode (normalizedCoefficient M A previous node child))
    exact ⟨entry, (hFormula child entry).mpr hPair, fun e he ↦
      NameRankFormula.zfcModel_kuratowskiPair_unique M ((hFormula child e).mp he) hPair⟩
  obtain ⟨output, hOutput⟩ := zfcModel_replacementImageWithParams M
    (normalizationPairFormula A.orderFormula) ![A.carrierCode, previous, node] inputs hUnique
  have hStep : IsNormalizationStep M A previous node output := by
    intro entry
    rw [hOutput entry]
    exact exists_congr (fun child ↦ and_congr (hInputs child) (hFormula child entry))
  refine ⟨output, hStep, ?_⟩
  intro other hOther
  exact M.2.extensionality other output (fun entry ↦ (hOther entry).trans (hStep entry).symm)

/-- Each one-step output is a function, including when its inputs contain repeated children. -/
theorem normalizationStep_isFunction {previous node output : M.1.Carrier}
    (hStep : IsNormalizationStep M A previous node output) :
    MCompleteBooleanAlgebra.IsBooleanNameFunctionCode A output := by
  intro p q child b c hp hq hPairP hPairQ
  obtain ⟨childP, _, hP⟩ := (hStep p).mp hp
  obtain ⟨childQ, _, hQ⟩ := (hStep q).mp hq
  obtain ⟨rfl, hb⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hP hPairP
  obtain ⟨rfl, hc⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hQ hPairQ
  exact hb.symm.trans hc

/-- The operation graph for normalization. Free variables are the Boolean carrier, original
name, previous-value graph and output name. -/
noncomputable def normalizationStepFormula
    (order : MembershipLanguage.BoundedFormula Empty 2) : MembershipLanguage.Formula (Fin 4) :=
  Formula.iAlls (Fin 1)
    ((membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 3))).iff
      (Formula.iExs (Fin 1)
        (normalizationInputFormula.relabel
            ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 2), Sum.inl (Sum.inl 1), Sum.inr 0] ⊓
          (normalizationPairFormula order).relabel
            ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 2), Sum.inl (Sum.inl 1),
              Sum.inr 0, Sum.inl (Sum.inr 0)])))

theorem normalizationStepFormula_realizes (previous node output : M.1.Carrier) :
    (normalizationStepFormula A.orderFormula).Realize ![A.carrierCode, node, previous, output] ↔
      IsNormalizationStep M A previous node output := by
  simp only [normalizationStepFormula, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_rel₂, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
    Term.realize_var, MembershipModel.relMap_membership, comp_cons, comp_nil,
    Sum.elim_inl, Sum.elim_inr]
  have hBody (entry child : M.1.Carrier) :
      (normalizationInputFormula.Realize ![A.carrierCode, previous, node, child] ∧
        (normalizationPairFormula A.orderFormula).Realize
          ![A.carrierCode, previous, node, child, entry]) ↔
      (∃ b : B, IsNormalizationCoefficient M previous node child (A.encode b)) ∧
        IsKuratowskiPair M.1 child (A.encode (normalizedCoefficient M A previous node child))
          entry :=
    and_congr (normalizationInputFormula_realizes M A previous node child)
      (normalizationPairFormula_realizes M A previous node child entry)
  constructor
  · intro h entry
    refine (h ![entry]).trans ?_
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w 0, (hBody entry (w 0)).mp hw⟩
    · rintro ⟨child, hc⟩
      exact ⟨![child], (hBody entry child).mpr hc⟩
  · intro h w
    refine (h (w 0)).trans ?_
    constructor
    · rintro ⟨child, hc⟩
      exact ⟨![child], (hBody (w 0) child).mpr hc⟩
    · rintro ⟨v, hv⟩
      exact ⟨v 0, (hBody (w 0) (v 0)).mp hv⟩

/-- The normalization operation has one parameter, the coded Boolean carrier. -/
noncomputable def normalizationStepOperation
    (order : MembershipLanguage.BoundedFormula Empty 2) :
    MembershipLanguage.BoundedFormula Empty 4 :=
  asOperationFormula (normalizationStepFormula order)

theorem normalizationStepOperation_realizes (previous node output : M.1.Carrier) :
    OperationFormulaRealizes M.1 ![A.carrierCode] (normalizationStepOperation A.orderFormula)
      node previous output ↔ IsNormalizationStep M A previous node output := by
  rw [normalizationStepOperation, OperationFormulaRealizes_asOperationFormula]
  have hIndex : Fin.snoc (Fin.snoc (Fin.snoc ![A.carrierCode] node) previous) output =
      ![A.carrierCode, node, previous, output] := by
    funext i
    fin_cases i <;> rfl
  rw [hIndex]
  exact normalizationStepFormula_realizes M A previous node output

theorem normalizationStepOperation_totalFunctional :
    IsTotalFunctionalOperationFormula M.1 ![A.carrierCode]
      (normalizationStepOperation A.orderFormula) := by
  constructor
  · intro node previous
    obtain ⟨output, hStep, _⟩ := zfcModel_normalizationStep M A previous node
    exact ⟨output, (normalizationStepOperation_realizes M A previous node output).mpr hStep⟩
  · intro node previous x y hx hy
    have hX := (normalizationStepOperation_realizes M A previous node x).mp hx
    have hY := (normalizationStepOperation_realizes M A previous node y).mp hy
    exact M.2.extensionality x y (fun entry ↦ (hX entry).trans (hY entry).symm)

end Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationFibers

end
