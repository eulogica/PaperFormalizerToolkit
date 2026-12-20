module

public import Toolkit.Foundations.SetTheory.CorazzaForcing
import Mathlib.Tactic.FinCases

/-!
# Boolean names functional at every subname

The current Boolean-name predicate checks functionality at the root. A canonical function
name also requires every descendant to be functional. Here that requirement is expressed by
a set of names closed under all subname steps, with functionality at every member.
-/

public section

namespace Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.MCompleteBooleanAlgebra
open Toolkit.Foundations.SetTheory.ModelInternalRecursion

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)

/-- A represented set of function names closed under their subnames. -/
@[expose] def IsHereditaryNameDomain (domain : M.1.Carrier) : Prop :=
  IsForcingNameClosure A.booleanNamePreorder domain ∧
    ∀ name, M.1.mem name domain → IsBooleanNameFunctionCode A name

/-- A name belongs to a represented domain in which every subname is a function. -/
@[expose] def IsHereditaryBooleanNameCode (name : M.1.Carrier) : Prop :=
  ∃ domain, M.1.mem name domain ∧ IsHereditaryNameDomain M A domain

/-- Names with hereditary function-valuedness and model-internal subname closure. -/
abbrev HereditaryBooleanName := {name : M.1.Carrier // IsHereditaryBooleanNameCode M A name}

theorem hereditaryName_isInternalName {name : M.1.Carrier}
    (h : IsHereditaryBooleanNameCode M A name) : IsInternalName A.booleanNamePreorder name := by
  obtain ⟨d, hName, hClosure, _⟩ := h
  exact ⟨d, hName, hClosure⟩

theorem hereditaryName_isFunction {name : M.1.Carrier}
    (h : IsHereditaryBooleanNameCode M A name) : IsBooleanNameFunctionCode A name := by
  obtain ⟨d, hName, _, hFunction⟩ := h
  exact hFunction name hName

theorem hereditaryName_isMBooleanName {name : M.1.Carrier}
    (h : IsHereditaryBooleanNameCode M A name) : IsMBooleanNameCode A name :=
  (A.zfcModel_mBooleanNameCode_iff_closureFunctionCode M name).mpr
    ⟨hereditaryName_isInternalName M A h, hereditaryName_isFunction M A h⟩

/-- The same hereditary domain witnesses hereditary function-valuedness for every member. -/
theorem hereditaryNameDomain_member {domain name : M.1.Carrier}
    (hDomain : IsHereditaryNameDomain M A domain) (hName : M.1.mem name domain) :
    IsHereditaryBooleanNameCode M A name :=
  ⟨domain, hName, hDomain⟩

/-- Every graph entry of a hereditary name has a hereditary subname and a Boolean coefficient. -/
theorem hereditaryName_decompose_pair_member (name : HereditaryBooleanName M A)
    {entry : M.1.Carrier} (hEntry : M.1.mem entry name.1) :
    ∃ child : HereditaryBooleanName M A, ∃ b : B,
      IsKuratowskiPair M.1 child.1 (A.encode b) entry := by
  obtain ⟨d, hName, hClosure, hFunction⟩ := name.2
  obtain ⟨child, coefficient, hPair, hChild, hCoefficient⟩ := hClosure name.1 hName entry hEntry
  obtain ⟨b, rfl⟩ := (A.encode_mem_iff coefficient).mp hCoefficient
  exact ⟨⟨child, d, hChild, hClosure, hFunction⟩, b, hPair⟩

/-- A common hereditary domain for two hereditary names is obtained by taking a binary union. -/
theorem zfcModel_commonHereditaryNameDomain (s t : HereditaryBooleanName M A) :
    ∃ d, M.1.mem s.1 d ∧ M.1.mem t.1 d ∧ IsHereditaryNameDomain M A d := by
  obtain ⟨sd, hs, hsClosure, hsFunction⟩ := s.2
  obtain ⟨td, ht, htClosure, htFunction⟩ := t.2
  obtain ⟨d, hUnion, hClosure⟩ := zfcModel_binaryUnionOfForcingNameClosures M
    A.booleanNamePreorder sd td hsClosure htClosure
  refine ⟨d, (hUnion _).mpr (Or.inl hs), (hUnion _).mpr (Or.inr ht), hClosure, ?_⟩
  intro name hName
  rcases (hUnion name).mp hName with h | h
  · exact hsFunction name h
  · exact htFunction name h

/-- A function whose entries have subnames in a common hereditary domain is hereditary. -/
theorem hereditaryName_of_function_over_domain (name domain : M.1.Carrier)
    (hDomain : IsHereditaryNameDomain M A domain) (hFunction : IsBooleanNameFunctionCode A name)
    (hEntries : ∀ entry, M.1.mem entry name → ∃ child coefficient,
      IsKuratowskiPair M.1 child coefficient entry ∧ M.1.mem child domain ∧
        M.1.mem coefficient A.carrierCode) :
    IsHereditaryBooleanNameCode M A name := by
  obtain ⟨single, hSingle⟩ := M.2.pairing name name
  obtain ⟨d, hUnion⟩ := zfcModel_binaryUnion M domain single
  have hName : M.1.mem name d := (hUnion name).mpr (Or.inr ((hSingle name).mpr (Or.inl rfl)))
  have hMem (x : M.1.Carrier) : M.1.mem x d ↔ M.1.mem x domain ∨ x = name := by
    rw [hUnion x, hSingle x, or_self]
  refine ⟨d, hName, ?_, ?_⟩
  · intro x hx entry he
    rcases (hMem x).mp hx with hOld | rfl
    · obtain ⟨child, c, hPair, hChild, hc⟩ := hDomain.1 x hOld entry he
      exact ⟨child, c, hPair, (hMem child).mpr (Or.inl hChild), hc⟩
    · obtain ⟨child, c, hPair, hChild, hc⟩ := hEntries entry he
      exact ⟨child, c, hPair, (hMem child).mpr (Or.inl hChild), hc⟩
  · intro x hx
    rcases (hMem x).mp hx with hOld | rfl
    · exact hDomain.2 x hOld
    · exact hFunction

private theorem comp_cons (f : α → β) (a : α) (as : Fin n → α) :
    f ∘ Matrix.vecCons a as = Matrix.vecCons (f a) (f ∘ as) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem comp_nil (f : α → β) : f ∘ (![] : Fin 0 → α) = ![] :=
  funext (fun i ↦ Fin.elim0 i)

/-- The free variable is a set of graph entries. This formula tests function-valuedness. -/
noncomputable def functionNameFormula : MembershipLanguage.Formula (Fin 1) :=
  Formula.iAlls (Fin 5)
    ((membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
      membershipSymbol.formula₂ (Term.var (Sum.inr 1)) (Term.var (Sum.inl 0)) ⊓
      NameFormula.kuratowskiPair.relabel ![Sum.inr 2, Sum.inr 3, Sum.inr 0] ⊓
      NameFormula.kuratowskiPair.relabel ![Sum.inr 2, Sum.inr 4, Sum.inr 1]).imp
      ((Term.var (Sum.inr 3)).equal (Term.var (Sum.inr 4))))

theorem functionNameFormula_realizes (name : M.1.Carrier) :
    functionNameFormula.Realize ![name] ↔ IsBooleanNameFunctionCode A name := by
  simp only [functionNameFormula, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_equal, Formula.realize_rel₂, Formula.realize_relabel, Term.realize_var,
    MembershipModel.relMap_membership, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
    NameFormula.kuratowskiPair_realizes, IsBooleanNameFunctionCode, and_imp]
  exact ⟨fun h p q s b c ↦ h ![p, q, s, b, c], fun h w ↦ h (w 0) (w 1) (w 2) (w 3) (w 4)⟩

/-- The free variables are the Boolean carrier and the proposed name. -/
noncomputable def hereditaryNameFormula : MembershipLanguage.Formula (Fin 2) :=
  Formula.iExs (Fin 1)
    (NameFormula.nameClosureBody ⊓ Formula.iAlls (Fin 1)
      ((membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inr 0)))).imp
        (functionNameFormula.relabel ![Sum.inr 0])))

theorem hereditaryNameFormula_realizes (name : M.1.Carrier) :
    hereditaryNameFormula.Realize ![A.carrierCode, name] ↔
      IsHereditaryBooleanNameCode M A name := by
  simp only [hereditaryNameFormula, Formula.realize_iExs, Formula.realize_inf,
    NameFormula.nameClosureBody_realizes, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_rel₂, Term.realize_var, MembershipModel.relMap_membership,
    Formula.realize_relabel, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
    functionNameFormula_realizes M A]
  constructor
  · rintro ⟨w, ⟨hName, hClosure⟩, hFunction⟩
    exact ⟨w 0, hName, (fun x hx e he ↦ hClosure x e ⟨hx, he⟩),
      fun x hx ↦ hFunction ![x] hx⟩
  · rintro ⟨d, hName, hClosure, hFunction⟩
    exact ⟨![d], ⟨hName, fun x e h ↦ hClosure x h.1 e h.2⟩, fun w ↦ hFunction (w 0)⟩

/-- All function names whose domains are subsets of the represented set `domain`. -/
@[expose] def IsBooleanFunctionStage (domain stage : M.1.Carrier) : Prop :=
  ∀ name, M.1.mem name stage ↔ IsBooleanNameFunctionCode A name ∧
    ∀ entry, M.1.mem entry name → ∃ child coefficient,
      IsKuratowskiPair M.1 child coefficient entry ∧ M.1.mem child domain ∧
        M.1.mem coefficient A.carrierCode

/-- Power Set and Separation form the full successor stage over any represented domain. -/
theorem zfcModel_booleanFunctionStage (domain : M.1.Carrier) :
    ∃! stage, IsBooleanFunctionStage M A domain stage := by
  obtain ⟨product, hProduct⟩ := zfcModel_kuratowskiCrossProduct M domain A.carrierCode
  obtain ⟨power, hPower⟩ := M.2.power_set product
  obtain ⟨stage, hStage⟩ := M.2.separation
    (φ := NameRankFormula.asBounded functionNameFormula) (params := ![]) power
  have hFunction (name : M.1.Carrier) :
      M.1.realizesBounded (NameRankFormula.asBounded functionNameFormula) (Fin.snoc ![] name) ↔
        IsBooleanNameFunctionCode A name := by
    change (NameRankFormula.asBounded functionNameFormula).Realize (fun e ↦ nomatch e)
      (Fin.snoc ![] name) ↔ _
    have hIndex : Fin.snoc (![] : Fin 0 → M.1.Carrier) name = ![name] := by
      funext i
      fin_cases i
      rfl
    exact (NameRankFormula.realize_asBounded functionNameFormula M.1 _).trans
      (by rw [hIndex]; exact functionNameFormula_realizes M A name)
  have hSpec : IsBooleanFunctionStage M A domain stage := by
    intro name
    rw [hStage name, hFunction name, hPower name]
    constructor
    · rintro ⟨hEntries, hFunc⟩
      refine ⟨hFunc, fun entry he ↦ ?_⟩
      obtain ⟨child, c, hChild, hc, hPair⟩ := (hProduct entry).mp (hEntries entry he)
      exact ⟨child, c, hPair, hChild, hc⟩
    · rintro ⟨hFunc, hEntries⟩
      refine ⟨fun entry he ↦ ?_, hFunc⟩
      obtain ⟨child, c, hPair, hChild, hc⟩ := hEntries entry he
      exact (hProduct entry).mpr ⟨child, c, hChild, hc, hPair⟩
  refine ⟨stage, hSpec, ?_⟩
  intro other hOther
  exact M.2.extensionality other stage (fun name ↦ (hOther name).trans (hSpec name).symm)

theorem booleanFunctionStage_member_isHereditary {domain stage name : M.1.Carrier}
    (hDomain : IsHereditaryNameDomain M A domain)
    (hStage : IsBooleanFunctionStage M A domain stage) (hName : M.1.mem name stage) :
    IsHereditaryBooleanNameCode M A name := by
  obtain ⟨hFunction, hEntries⟩ := (hStage name).mp hName
  exact hereditaryName_of_function_over_domain M A name domain hDomain hFunction hEntries

/-- Adjoining a full successor stage preserves hereditary function-valuedness and closure. -/
theorem zfcModel_extendHereditaryNameDomain (domain : M.1.Carrier)
    (hDomain : IsHereditaryNameDomain M A domain) :
    ∃ stage extended, IsBooleanFunctionStage M A domain stage ∧
      (∀ x, M.1.mem x extended ↔ M.1.mem x domain ∨ M.1.mem x stage) ∧
      IsHereditaryNameDomain M A extended := by
  obtain ⟨stage, hStage, _⟩ := zfcModel_booleanFunctionStage M A domain
  obtain ⟨extended, hExtended⟩ := zfcModel_binaryUnion M domain stage
  refine ⟨stage, extended, hStage, hExtended, ?_, ?_⟩
  · intro name hName entry hEntry
    rcases (hExtended name).mp hName with hOld | hNew
    · obtain ⟨child, c, hPair, hChild, hc⟩ := hDomain.1 name hOld entry hEntry
      exact ⟨child, c, hPair, (hExtended child).mpr (Or.inl hChild), hc⟩
    · obtain ⟨_, hEntries⟩ := (hStage name).mp hNew
      obtain ⟨child, c, hPair, hChild, hc⟩ := hEntries entry hEntry
      exact ⟨child, c, hPair, (hExtended child).mpr (Or.inl hChild), hc⟩
  · intro name hName
    rcases (hExtended name).mp hName with hOld | hNew
    · exact hDomain.2 name hOld
    · exact ((hStage name).mp hNew).1

private noncomputable def entrySupportFormula : MembershipLanguage.Formula (Fin 3) :=
  Formula.iAlls (Fin 1)
    ((membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 2))).imp
      (Formula.iExs (Fin 2)
        (NameFormula.kuratowskiPair.relabel ![Sum.inr 0, Sum.inr 1, Sum.inl (Sum.inr 0)] ⊓
          membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inl 0))) ⊓
          membershipSymbol.formula₂ (Term.var (Sum.inr 1)) (Term.var (Sum.inl (Sum.inl 1))))))

private theorem entrySupportFormula_realizes (domain name : M.1.Carrier) :
    entrySupportFormula.Realize ![domain, A.carrierCode, name] ↔
      ∀ entry, M.1.mem entry name → ∃ child coefficient,
        IsKuratowskiPair M.1 child coefficient entry ∧ M.1.mem child domain ∧
          M.1.mem coefficient A.carrierCode := by
  simp only [entrySupportFormula, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_rel₂, Formula.realize_relabel, Term.realize_var,
    MembershipModel.relMap_membership, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
    NameFormula.kuratowskiPair_realizes, and_assoc]
  constructor
  · intro h entry he
    obtain ⟨w, hw⟩ := h ![entry] he
    exact ⟨w 0, w 1, hw⟩
  · intro h w he
    obtain ⟨child, c, hData⟩ := h (w 0) he
    exact ⟨![child, c], hData⟩

/-- The free variables are the predecessor domain, Boolean carrier and successor stage. -/
noncomputable def booleanFunctionStageFormula : MembershipLanguage.Formula (Fin 3) :=
  Formula.iAlls (Fin 1)
    ((membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 2))).iff
      (functionNameFormula.relabel ![Sum.inr 0] ⊓
        entrySupportFormula.relabel ![Sum.inl 0, Sum.inl 1, Sum.inr 0]))

theorem booleanFunctionStageFormula_realizes (domain stage : M.1.Carrier) :
    booleanFunctionStageFormula.Realize ![domain, A.carrierCode, stage] ↔
      IsBooleanFunctionStage M A domain stage := by
  simp only [booleanFunctionStageFormula, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_inf, Formula.realize_rel₂, Formula.realize_relabel, Term.realize_var,
    MembershipModel.relMap_membership, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
    functionNameFormula_realizes M A]
  constructor
  · intro h name
    exact (h ![name]).trans
      (and_congr Iff.rfl (entrySupportFormula_realizes M A domain name))
  · intro h w
    exact (h (w 0)).trans
      (and_congr Iff.rfl (entrySupportFormula_realizes M A domain (w 0)).symm)

/-- A hereditary domain admits one represented ordinal rank graph that decreases at every
subname entry. The graph comes from the separate Jech definable-rank source result. -/
theorem hereditaryName_rankCertificate (name : HereditaryBooleanName M A) :
    ∃ domain rankGraph, M.1.mem name.1 domain ∧ IsHereditaryNameDomain M A domain ∧
      IsInternalNameRankGraph M.1 domain rankGraph ∧
      ∀ parent entry, M.1.mem parent domain → M.1.mem entry parent →
        ∃ child coefficient childRank parentRank,
          IsKuratowskiPair M.1 child coefficient entry ∧ M.1.mem child domain ∧
          M.1.mem coefficient A.carrierCode ∧
          HasInternalNameRank M.1 rankGraph child childRank ∧
          HasInternalNameRank M.1 rankGraph parent parentRank ∧ M.1.mem childRank parentRank := by
  obtain ⟨domain, hName, hDomain⟩ := name.2
  let J := Toolkit.Foundations.SetTheory.JechRank.jech_ch6_lemma6_3_definable_rank
  obtain ⟨rankGraph, hRanks, hProvenance⟩ :=
    NameRankFormula.zfcModel_definableRankGraphOn M J domain
  refine ⟨domain, rankGraph, hName, hDomain, hRanks, ?_⟩
  intro parent entry hParent hEntry
  obtain ⟨child, coefficient, hPair, hChild, hCoefficient⟩ := hDomain.1 parent hParent entry hEntry
  obtain ⟨childRank, parentRank, hChildRank, hParentRank, hLess⟩ :=
    zfcModel_internalNameEntry_rankStrictlyLowers M J A.booleanNamePreorder domain rankGraph
      hDomain.1 hRanks hProvenance parent child coefficient entry hParent hEntry hPair
  exact ⟨child, coefficient, childRank, parentRank, hPair, hChild, hCoefficient,
    hChildRank, hParentRank, hLess⟩

end Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames

end
