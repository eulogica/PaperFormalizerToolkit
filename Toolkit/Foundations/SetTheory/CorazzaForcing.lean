module

public import Papers.DixmierSpectra260926319v2.Helpers.ForcingSemantics
public import Papers.DixmierSpectra260926319v2.Helpers.ModelTheoryZF
public import Toolkit.Foundations.SetTheory.JechRank
public import Toolkit.Foundations.SetTheory.ModelInternalRecursion

/-!
# Model-coded Boolean-valued forcing over arbitrary ZFC models

This module prepares Corazza's forcing theorem over arbitrary, possibly externally ill-founded,
semantic ZFC models. Boolean-algebra operations and joins are represented by elements and graphs in
the model; completeness and genericity range over model-coded subsets. The positive condition set is
derived by Separation, while name coefficients range over all of `B`, including zero. The
rank-and-function code below is a candidate representation of Corazza's internally constructed
names; its equivalence to that hierarchy is not yet proved. This initial module imports the
paper-specific semantic ZFC helper, so it is not yet an independent Toolkit foundation. Corazza's
Proposition 11, which compares genericity by joins and by dense sets, is proved here; it is not
instantiated by the current Sacks forcing helpers. -/

@[expose] public section

namespace Toolkit.Foundations.SetTheory.CorazzaForcing

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics

universe u v

/-- A coded unary function graph: its members are exactly the Kuratowski pairs of an input code
and the code of its image. -/
def IsCodedUnaryGraph (M : MembershipModel) (graph : M.Carrier)
    {α : Type u} (code : α → M.Carrier) (f : α → α) : Prop :=
  ∀ entry, M.mem entry graph ↔
    ∃ x, M.IsKuratowskiPair (code x) (code (f x)) entry

/-- A coded binary function graph, using the nested Kuratowski-pair code `((x,y),f(x,y))`. -/
def IsCodedBinaryGraph (M : MembershipModel) (graph : M.Carrier)
    {α : Type u} (code : α → M.Carrier) (f : α → α → α) : Prop :=
  ∀ entry, M.mem entry graph ↔
    ∃ x y pair, M.IsKuratowskiPair (code x) (code y) pair ∧
      M.IsKuratowskiPair pair (code (f x y)) entry

/-- The externalized Boolean algebra is coded by a set of the model. Its three operations have
M-coded function graphs, and its completeness axiom applies to every subset code in the model.
This does not assert external completeness for arbitrary subsets of `B`. -/
structure MCompleteBooleanAlgebra (M : ZFCModel) (B : Type v) [BooleanAlgebra B] where
  carrierCode : M.1.Carrier
  encode : B → M.1.Carrier
  encode_injective : Function.Injective encode
  encode_mem_iff : ∀ x, M.1.mem x carrierCode ↔ ∃ b, encode b = x
  infGraph : M.1.Carrier
  infGraph_correct : IsCodedBinaryGraph M.1 infGraph encode (fun x y => x ⊓ y)
  supGraph : M.1.Carrier
  supGraph_correct : IsCodedBinaryGraph M.1 supGraph encode (fun x y => x ⊔ y)
  complGraph : M.1.Carrier
  complGraph_correct : IsCodedUnaryGraph M.1 complGraph encode (fun x => xᶜ)
  internal_supremum : ∀ X,
    (∀ x, M.1.mem x X → M.1.mem x carrierCode) →
    ∃ s, (∀ b, M.1.mem (encode b) X → b ≤ s) ∧
      ∀ t, (∀ b, M.1.mem (encode b) X → b ≤ t) → s ≤ t
  internal_infimum : ∀ X,
    (∀ x, M.1.mem x X → M.1.mem x carrierCode) →
    ∃ i, (∀ b, M.1.mem (encode b) X → i ≤ b) ∧
      ∀ t, (∀ b, M.1.mem (encode b) X → t ≤ b) → t ≤ i
  orderFormula : MembershipLanguage.BoundedFormula Empty 2
  orderFormula_correct : ∀ x y,
    orderFormula.Realize (fun e => nomatch e) ![x, y] ↔
      ∃ b c, encode b = x ∧ encode c = y ∧ b ≤ c

namespace MCompleteBooleanAlgebra

variable {M : ZFCModel} {B : Type v} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B)

/-- A model code for a subset of the Boolean algebra carrier. -/
def IsSubsetCode (X : M.1.Carrier) : Prop :=
  ∀ x, M.1.mem x X → M.1.mem x A.carrierCode

/-- The external Boolean supremum of the encoded elements of an internal subset code. -/
def IsSupremumCode (X : M.1.Carrier) (s : B) : Prop :=
  (∀ b, M.1.mem (A.encode b) X → b ≤ s) ∧
    ∀ t, (∀ b, M.1.mem (A.encode b) X → b ≤ t) → s ≤ t

/-- The external Boolean infimum of the encoded elements of an internal subset code. -/
def IsInfimumCode (X : M.1.Carrier) (i : B) : Prop :=
  (∀ b, M.1.mem (A.encode b) X → i ≤ b) ∧
    ∀ t, (∀ b, M.1.mem (A.encode b) X → t ≤ b) → t ≤ i

/-- Membership-language formula for the positive cone: `x ∈ B` and `x ≠ 0`. The parameters
are `(B, 0)` and the final slot is `x`. -/
def positiveConditionFormula : NameRankFormula.Formula (Fin 3) :=
  membershipSymbol.formula₂ (Term.var 2) (Term.var 0) ⊓
    (Term.equal (Term.var 2) (Term.var 1)).not

theorem positiveConditionFormula_realizes (x : M.1.Carrier) :
    positiveConditionFormula.Realize
      ![A.carrierCode, A.encode ⊥, x] ↔
        M.1.mem x A.carrierCode ∧ x ≠ A.encode ⊥ := by
  simp only [positiveConditionFormula, Formula.realize_inf, Formula.realize_rel₂,
    Term.realize_var, MembershipModel.relMap_membership, Formula.realize_not,
    Formula.realize_equal]
  simp

/-- Separation in the given semantic ZFC model constructs the internalized positive cone.
The set is derived from `carrierCode`; it is not an extra source-hypothesis field. -/
theorem zfcModel_positiveCarrierCode :
    ∃ code : M.1.Carrier, ∀ x,
      M.1.mem x code ↔ ∃ b, A.encode b = x ∧ b ≠ ⊥ := by
  obtain ⟨code, hcode⟩ := M.2.separation
    (φ := NameRankFormula.asBounded positiveConditionFormula)
    (params := ![A.carrierCode, A.encode ⊥]) A.carrierCode
  refine ⟨code, ?_⟩
  intro x
  rw [hcode x]
  have hindex : Fin.snoc ![A.carrierCode, A.encode ⊥] x =
      ![A.carrierCode, A.encode ⊥, x] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ k => exact Fin.elim0 k
  constructor
  · rintro ⟨hcarrier, hreal⟩
    change (NameRankFormula.asBounded positiveConditionFormula).Realize
      (fun e => nomatch e) (Fin.snoc ![A.carrierCode, A.encode ⊥] x) at hreal
    have hreal' : positiveConditionFormula.Realize
        (Fin.snoc ![A.carrierCode, A.encode ⊥] x) :=
      (NameRankFormula.realize_asBounded positiveConditionFormula M.1
        (Fin.snoc ![A.carrierCode, A.encode ⊥] x)).mp hreal
    have hreal'' : positiveConditionFormula.Realize
        ![A.carrierCode, A.encode ⊥, x] := by simpa [hindex] using hreal'
    rcases (A.positiveConditionFormula_realizes x).mp hreal'' with ⟨_, hne⟩
    obtain ⟨b, hb⟩ := (A.encode_mem_iff x).mp hcarrier
    have hbx : b ≠ ⊥ := by
      intro hbot
      subst b
      exact hne hb.symm
    exact ⟨b, hb, hbx⟩
  · rintro ⟨b, hb, hbot⟩
    have hcarrier : M.1.mem x A.carrierCode :=
      (A.encode_mem_iff x).2 ⟨b, hb⟩
    have hnotzero : x ≠ A.encode ⊥ := by
      intro hEq
      apply hbot
      exact A.encode_injective (hb.trans hEq)
    have hreal : positiveConditionFormula.Realize
        ![A.carrierCode, A.encode ⊥, x] :=
      (A.positiveConditionFormula_realizes x).2 ⟨hcarrier, hnotzero⟩
    have hreal' : positiveConditionFormula.Realize
        (Fin.snoc ![A.carrierCode, A.encode ⊥] x) := by simpa [hindex] using hreal
    refine ⟨hcarrier, ?_⟩
    exact (NameRankFormula.realize_asBounded positiveConditionFormula M.1
      (Fin.snoc ![A.carrierCode, A.encode ⊥] x)).mpr hreal'

/-- The positive condition set is the Separation result for `B \\ {0}` in `M`. -/
noncomputable def positiveCarrierCode : M.1.Carrier :=
  Classical.choose A.zfcModel_positiveCarrierCode

theorem positiveCarrierCode_mem_iff (x : M.1.Carrier) :
    M.1.mem x A.positiveCarrierCode ↔ ∃ b, A.encode b = x ∧ b ≠ ⊥ :=
  Classical.choose_spec A.zfcModel_positiveCarrierCode x

/-- The name-preorder uses the full Boolean algebra, so name coefficients may equal zero. -/
def booleanNamePreorder : InternalPreorder M.1 where
  conditions := A.carrierCode
  strengthensFormula := A.orderFormula

theorem booleanNamePreorder_isPreorder : A.booleanNamePreorder.IsPreorder := by
  constructor
  · intro p hp
    obtain ⟨b, hb⟩ := (A.encode_mem_iff p).mp hp
    apply (A.orderFormula_correct p p).mpr
    exact ⟨b, b, hb, hb, le_rfl⟩
  · intro p q r hp hq hr hpq hqr
    obtain ⟨b, c, hb, hc, hbc⟩ := (A.orderFormula_correct p q).mp hpq
    obtain ⟨c', d, hc', hd, hcd⟩ := (A.orderFormula_correct q r).mp hqr
    have hcc' : c = c' := A.encode_injective (hc.trans hc'.symm)
    subst c'
    apply (A.orderFormula_correct p r).mpr
    exact ⟨b, d, hb, hd, le_trans hbc hcd⟩

/-- The positive part of the internal Boolean algebra as a forcing preorder; conditions are
exactly `(B⁺)^M`, and strengthening is Boolean refinement. -/
noncomputable def forcingPreorder : InternalPreorder M.1 where
  conditions := A.positiveCarrierCode
  strengthensFormula := A.orderFormula

/-- The Boolean order formulas induce a preorder on the model-coded conditions. -/
theorem forcingPreorder_isPreorder : A.forcingPreorder.IsPreorder := by
  constructor
  · intro p hp
    obtain ⟨b, hb, _hbot⟩ := (A.positiveCarrierCode_mem_iff p).mp hp
    apply (A.orderFormula_correct p p).mpr
    exact ⟨b, b, hb, hb, le_rfl⟩
  · intro p q r hp hq hr hpq hqr
    obtain ⟨b, c, hb, hc, hbc⟩ := (A.orderFormula_correct p q).mp hpq
    obtain ⟨c', d, hc', hd, hcd⟩ := (A.orderFormula_correct q r).mp hqr
    have hcc' : c = c' := A.encode_injective (hc.trans hc'.symm)
    subst c'
    apply (A.orderFormula_correct p r).mpr
    exact ⟨b, d, hb, hd, le_trans hbc hcd⟩

/-- Functionality clause for a set-coded Boolean name: two graph entries with the same name
coordinate have the same Boolean coefficient. Coefficients belong to the full algebra, so zero
coefficients are permitted. -/
def IsBooleanNameFunctionCode {M : ZFCModel} {B : Type v} [BooleanAlgebra B]
    (_A : MCompleteBooleanAlgebra M B) (τ : M.1.Carrier) : Prop :=
  ∀ p q σ b c, M.1.mem p τ → M.1.mem q τ →
    M.1.IsKuratowskiPair σ b p → M.1.IsKuratowskiPair σ c q → b = c

/-- Current internal Boolean-name coding: rank-certified closure under Kuratowski graph entries,
with coefficients in the full coded Boolean algebra and function-valuedness. This defines a
Lean predicate, but has not yet been proved equivalent to Corazza's hierarchy `M^B`. -/
def IsMBooleanNameCode {M : ZFCModel} {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (τ : M.1.Carrier) : Prop :=
  IsRankCodedInternalName A.booleanNamePreorder τ ∧
    IsBooleanNameFunctionCode A τ

/-- Externalized set-coded names satisfying the current rank/function predicate. The missing
bridge to Corazza's hierarchy is explicit; this type is not yet consumed by fullness or truth. -/
abbrev MBooleanName (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) :=
  {τ : M.1.Carrier // IsMBooleanNameCode A τ}

/-- The current rank/function name code is exactly the closure-only internal-name predicate
plus functionality, in a semantic ZFC model. This is a proved local characterization of our
code: it does not yet identify that code with Corazza's recursively constructed hierarchy `M^B`.
The forward direction uses the witness definitions; the reverse direction uses the Jech 6.3
rank-class gate to obtain the set-coded rank graph. -/
theorem zfcModel_mBooleanNameCode_iff_closureFunctionCode
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (τ : M.1.Carrier) :
    IsMBooleanNameCode A τ ↔
      IsInternalName A.booleanNamePreorder τ ∧ IsBooleanNameFunctionCode A τ := by
  constructor
  · rintro ⟨hrank, hfunction⟩
    exact ⟨zfcModel_internalName_of_rankCodedInternalName
      M A.booleanNamePreorder τ hrank, hfunction⟩
  · rintro ⟨hname, hfunction⟩
    exact ⟨NameRankFormula.zfcModel_rankCodedName_of_internalName
      M A.booleanNamePreorder τ hname, hfunction⟩

end MCompleteBooleanAlgebra

namespace BooleanNameFormula

abbrev Formula (α : Type*) := NameRankFormula.Formula α
abbrev Term (α : Type*) := NameRankFormula.Term α

def mem {α : Type*} (x y : Term α) : Formula α :=
  membershipSymbol.formula₂ x y

/-- The graph-entry relation for an internal Boolean name: a coded pair in `tau` has name
coordinate `name` and Boolean coefficient `coefficient`. -/
def IsNameEntry (M : MembershipModel) (tau name coefficient : M.Carrier) : Prop :=
  ∃ entry, M.mem entry tau ∧ IsKuratowskiPair M name coefficient entry

def entryPairMap : Fin 3 → Fin 3 ⊕ Fin 1 :=
  ![Sum.inl 1, Sum.inl 2, Sum.inr 0]

noncomputable def entryWitness : Formula (Fin 3 ⊕ Fin 1) :=
  mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
    NameFormula.kuratowskiPair.relabel entryPairMap

/-- Formula for one graph entry of a Boolean name, with free variables `(tau,name,coefficient)`. -/
noncomputable def entryFormula : Formula (Fin 3) :=
  Formula.iExs (Fin 1) entryWitness

theorem entryWitness_realizes (M : MembershipModel) (tau name coefficient entry : M.Carrier) :
    entryWitness.Realize (Sum.elim ![tau, name, coefficient] ![entry]) ↔
      M.mem entry tau ∧ IsKuratowskiPair M name coefficient entry := by
  have hmap : Sum.elim ![tau, name, coefficient] ![entry] ∘ entryPairMap =
      ![name, coefficient, entry] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  simp only [entryWitness, mem, Formula.realize_inf, Formula.realize_rel₂,
    FirstOrder.Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    MembershipModel.relMap_membership, Formula.realize_relabel]
  rw [hmap, NameFormula.kuratowskiPair_realizes]
  simp

theorem entryFormula_realizes (M : MembershipModel) (tau name coefficient : M.Carrier) :
    entryFormula.Realize ![tau, name, coefficient] ↔
      IsNameEntry M tau name coefficient := by
  rw [entryFormula, Formula.realize_iExs, IsNameEntry]
  constructor
  · rintro ⟨values, hvalues⟩
    have hindex : values = ![values 0] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    rw [hindex] at hvalues
    exact ⟨values 0, (entryWitness_realizes M tau name coefficient (values 0)).mp hvalues⟩
  · rintro ⟨entry, hentry, hpair⟩
    exact ⟨![entry], (entryWitness_realizes M tau name coefficient entry).mpr
      ⟨hentry, hpair⟩⟩

def domainEntryMap : Fin 3 → Fin 2 ⊕ Fin 1 :=
  ![Sum.inl 0, Sum.inl 1, Sum.inr 0]

noncomputable def domainWitness : Formula (Fin 2 ⊕ Fin 1) :=
  entryFormula.relabel domainEntryMap

/-- Formula for the domain of a Boolean-name graph, with free variables `(tau,name)`. -/
noncomputable def domainFormula : Formula (Fin 2) :=
  Formula.iExs (Fin 1) domainWitness

theorem domainWitness_realizes (M : MembershipModel) (tau name coefficient : M.Carrier) :
    domainWitness.Realize (Sum.elim ![tau, name] ![coefficient]) ↔
      IsNameEntry M tau name coefficient := by
  rw [domainWitness, Formula.realize_relabel]
  have hmap : Sum.elim ![tau, name] ![coefficient] ∘ domainEntryMap =
      ![tau, name, coefficient] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  rw [hmap, entryFormula_realizes]

theorem domainFormula_realizes (M : MembershipModel) (tau name : M.Carrier) :
    domainFormula.Realize ![tau, name] ↔
      ∃ coefficient, IsNameEntry M tau name coefficient := by
  rw [domainFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨values, hvalues⟩
    have hindex : values = ![values 0] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    rw [hindex] at hvalues
    exact ⟨values 0, (domainWitness_realizes M tau name (values 0)).mp hvalues⟩
  · rintro ⟨coefficient, hentry⟩
    exact ⟨![coefficient], (domainWitness_realizes M tau name coefficient).mpr hentry⟩

def unaryGraphEntryMap : Fin 3 → Fin 3 ⊕ Fin 1 :=
  ![Sum.inl 1, Sum.inl 2, Sum.inr 0]

noncomputable def unaryGraphEntryWitness : Formula (Fin 3 ⊕ Fin 1) :=
  mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
    NameFormula.kuratowskiPair.relabel unaryGraphEntryMap

noncomputable def unaryGraphFormula : Formula (Fin 3) :=
  Formula.iExs (Fin 1) unaryGraphEntryWitness

def IsUnaryGraphEntry (M : MembershipModel) (graph input output : M.Carrier) : Prop :=
  ∃ entry, M.mem entry graph ∧ IsKuratowskiPair M input output entry

theorem unaryGraphEntryWitness_realizes (M : MembershipModel)
    (graph input output entry : M.Carrier) :
    unaryGraphEntryWitness.Realize (Sum.elim ![graph, input, output] ![entry]) ↔
      M.mem entry graph ∧ IsKuratowskiPair M input output entry := by
  have hmap : Sum.elim ![graph, input, output] ![entry] ∘ unaryGraphEntryMap =
      ![input, output, entry] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  simp only [unaryGraphEntryWitness, mem, Formula.realize_inf, Formula.realize_rel₂,
    FirstOrder.Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    MembershipModel.relMap_membership, Formula.realize_relabel]
  rw [hmap, NameFormula.kuratowskiPair_realizes]
  simp

theorem unaryGraphFormula_realizes (M : MembershipModel) (graph input output : M.Carrier) :
    unaryGraphFormula.Realize ![graph, input, output] ↔
      IsUnaryGraphEntry M graph input output := by
  rw [unaryGraphFormula, Formula.realize_iExs, IsUnaryGraphEntry]
  constructor
  · rintro ⟨values, hvalues⟩
    have hindex : values = ![values 0] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    rw [hindex] at hvalues
    exact ⟨values 0, (unaryGraphEntryWitness_realizes M graph input output (values 0)).mp hvalues⟩
  · rintro ⟨entry, hentry, hpair⟩
    exact ⟨![entry], (unaryGraphEntryWitness_realizes M graph input output entry).mpr
      ⟨hentry, hpair⟩⟩

def atomicValuePairMap : Fin 3 → Fin 5 ⊕ Fin 1 :=
  ![Sum.inl 3, Sum.inl 4, Sum.inr 0]

def atomicValueGraphMap : Fin 3 → Fin 5 ⊕ Fin 1 :=
  ![Sum.inl 1, Sum.inl 2, Sum.inr 0]

noncomputable def atomicValueGraphWitness : Formula (Fin 5 ⊕ Fin 1) :=
  mem (Term.var (Sum.inl 3)) (Term.var (Sum.inl 0)) ⊓
    (mem (Term.var (Sum.inl 4)) (Term.var (Sum.inl 0)) ⊓
      (NameFormula.kuratowskiPair.relabel atomicValuePairMap ⊓
        unaryGraphFormula.relabel atomicValueGraphMap))

/-- A predecessor graph returns a Kuratowski-coded pair of Boolean values at each node. The
first coordinate is equality value and the second is membership value. This entry predicate
does not assert that a recursive solution graph exists or satisfies the atomic equations. -/
def IsAtomicValueGraphEntry (M : MembershipModel) (carrierCode graph node eqCode memCode : M.Carrier) :
    Prop :=
  M.mem eqCode carrierCode ∧ M.mem memCode carrierCode ∧
    ∃ valuePair, IsKuratowskiPair M eqCode memCode valuePair ∧
      IsUnaryGraphEntry M graph node valuePair

/-- Formula reading one `(equality-value,membership-value)` output from a coded predecessor
graph. The five free variables are `(B,graph,node,eqCode,memCode)`. -/
noncomputable def atomicValueGraphFormula : Formula (Fin 5) :=
  Formula.iExs (Fin 1) atomicValueGraphWitness

theorem atomicValueGraphWitness_realizes (M : MembershipModel)
    (carrierCode graph node eqCode memCode valuePair : M.Carrier) :
    atomicValueGraphWitness.Realize
      (Sum.elim ![carrierCode, graph, node, eqCode, memCode] ![valuePair]) ↔
      M.mem eqCode carrierCode ∧ M.mem memCode carrierCode ∧
        IsKuratowskiPair M eqCode memCode valuePair ∧
          IsUnaryGraphEntry M graph node valuePair := by
  have hPairMap :
      Sum.elim ![carrierCode, graph, node, eqCode, memCode] ![valuePair] ∘
        atomicValuePairMap = ![eqCode, memCode, valuePair] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  have hGraphMap :
      Sum.elim ![carrierCode, graph, node, eqCode, memCode] ![valuePair] ∘
        atomicValueGraphMap = ![graph, node, valuePair] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  simp only [atomicValueGraphWitness, mem, Formula.realize_inf, Formula.realize_rel₂,
    FirstOrder.Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    MembershipModel.relMap_membership, Formula.realize_relabel]
  rw [hPairMap, hGraphMap, NameFormula.kuratowskiPair_realizes,
    unaryGraphFormula_realizes]
  simp

theorem atomicValueGraphFormula_realizes (M : MembershipModel)
    (carrierCode graph node eqCode memCode : M.Carrier) :
    atomicValueGraphFormula.Realize ![carrierCode, graph, node, eqCode, memCode] ↔
      IsAtomicValueGraphEntry M carrierCode graph node eqCode memCode := by
  rw [atomicValueGraphFormula, Formula.realize_iExs, IsAtomicValueGraphEntry]
  constructor
  · rintro ⟨values, hvalues⟩
    have hindex : values = ![values 0] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    rw [hindex] at hvalues
    obtain ⟨heq, hmem, hpair, hgraph⟩ :=
      (atomicValueGraphWitness_realizes M carrierCode graph node eqCode memCode
        (values 0)).mp hvalues
    exact ⟨heq, hmem, values 0, hpair, hgraph⟩
  · rintro ⟨heq, hmem, valuePair, hpair, hgraph⟩
    exact ⟨![valuePair],
      (atomicValueGraphWitness_realizes M carrierCode graph node eqCode memCode valuePair).mpr
        ⟨heq, hmem, hpair, hgraph⟩⟩

def binaryGraphLeftMap : Fin 3 → Fin 4 ⊕ Fin 2 :=
  ![Sum.inl 1, Sum.inl 2, Sum.inr 0]

def binaryGraphOutputMap : Fin 3 → Fin 4 ⊕ Fin 2 :=
  ![Sum.inr 0, Sum.inl 3, Sum.inr 1]

noncomputable def binaryGraphEntryWitness : Formula (Fin 4 ⊕ Fin 2) :=
  mem (Term.var (Sum.inr 1)) (Term.var (Sum.inl 0)) ⊓
    (NameFormula.kuratowskiPair.relabel binaryGraphLeftMap ⊓
      NameFormula.kuratowskiPair.relabel binaryGraphOutputMap)

noncomputable def binaryGraphFormula : Formula (Fin 4) :=
  Formula.iExs (Fin 2) binaryGraphEntryWitness

/-- A nested-pair graph entry for a binary operation: `((left,right),output) ∈ graph`. -/
def IsBinaryGraphEntry (M : MembershipModel) (graph left right output : M.Carrier) : Prop :=
  ∃ inputPair entry, M.mem entry graph ∧
    IsKuratowskiPair M left right inputPair ∧ IsKuratowskiPair M inputPair output entry

theorem binaryGraphEntryWitness_realizes (M : MembershipModel)
    (graph left right output inputPair entry : M.Carrier) :
    binaryGraphEntryWitness.Realize
      (Sum.elim ![graph, left, right, output] ![inputPair, entry]) ↔
      M.mem entry graph ∧ IsKuratowskiPair M left right inputPair ∧
        IsKuratowskiPair M inputPair output entry := by
  have hLeft :
      Sum.elim ![graph, left, right, output] ![inputPair, entry] ∘ binaryGraphLeftMap =
        ![left, right, inputPair] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  have hOutput :
      Sum.elim ![graph, left, right, output] ![inputPair, entry] ∘ binaryGraphOutputMap =
        ![inputPair, output, entry] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  simp only [binaryGraphEntryWitness, mem, Formula.realize_inf, Formula.realize_rel₂,
    FirstOrder.Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    MembershipModel.relMap_membership, Formula.realize_relabel]
  rw [hLeft, hOutput, NameFormula.kuratowskiPair_realizes,
    NameFormula.kuratowskiPair_realizes]
  simp

theorem binaryGraphFormula_realizes (M : MembershipModel)
    (graph left right output : M.Carrier) :
    binaryGraphFormula.Realize ![graph, left, right, output] ↔
      IsBinaryGraphEntry M graph left right output := by
  rw [binaryGraphFormula, Formula.realize_iExs, IsBinaryGraphEntry]
  constructor
  · rintro ⟨values, hvalues⟩
    have hindex : values = ![values 0, values 1] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
    rw [hindex] at hvalues
    exact ⟨values 0, values 1,
      (binaryGraphEntryWitness_realizes M graph left right output (values 0) (values 1)).mp
        hvalues⟩
  · rintro ⟨inputPair, entry, hentry, hinput, houtput⟩
    exact ⟨![inputPair, entry],
      (binaryGraphEntryWitness_realizes M graph left right output inputPair entry).mpr
        ⟨hentry, hinput, houtput⟩⟩

def membershipTermEntryMap : Fin 3 → Fin 6 ⊕ Fin 5 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inr 1]

def membershipTermPairMap : Fin 3 → Fin 6 ⊕ Fin 5 :=
  ![Sum.inl 1, Sum.inr 0, Sum.inr 4]

def membershipTermValueMap : Fin 5 → Fin 6 ⊕ Fin 5 :=
  ![Sum.inl 2, Sum.inl 3, Sum.inr 4, Sum.inr 2, Sum.inr 3]

def membershipTermOperationMap : Fin 4 → Fin 6 ⊕ Fin 5 :=
  ![Sum.inl 4, Sum.inr 1, Sum.inr 2, Sum.inl 5]

/-- One membership summand from Corazza's atomic clause. The free variables are
`(tau,sigma,B,previousValues,infGraph,termCode)`; witnesses select a name/coefficient entry,
the coded pair `(sigma,t)`, both previous atomic values, and the pair-coded Boolean meet. -/
noncomputable def membershipTermWitness : Formula (Fin 6 ⊕ Fin 5) :=
  entryFormula.relabel membershipTermEntryMap ⊓
    (NameFormula.kuratowskiPair.relabel membershipTermPairMap ⊓
      (atomicValueGraphFormula.relabel membershipTermValueMap ⊓
        binaryGraphFormula.relabel membershipTermOperationMap))

/-- Formula selecting the Boolean terms `tau(t) ⊓ [[sigma=t]]` that occur in
`[[sigma∈tau]]`. The formula records graph lookup and Boolean meet as coded relations; it does
not assert that the previous-value graph exists. -/
noncomputable def membershipTermFormula : Formula (Fin 6) :=
  Formula.iExs (Fin 5) membershipTermWitness

/-- Semantic meaning of one witnessed membership term, before taking the model-coded set. -/
def IsMembershipTerm (M : MembershipModel)
    (tau sigma carrierCode previousValues infGraph termCode : M.Carrier) : Prop :=
  ∃ name coefficient pairNode eqCode memCode,
    IsNameEntry M tau name coefficient ∧
    IsKuratowskiPair M sigma name pairNode ∧
    IsAtomicValueGraphEntry M carrierCode previousValues pairNode eqCode memCode ∧
    IsBinaryGraphEntry M infGraph coefficient eqCode termCode

theorem membershipTermWitness_realizes (M : MembershipModel)
    (tau sigma carrierCode previousValues infGraph termCode
      name coefficient eqCode memCode pairNode : M.Carrier) :
    membershipTermWitness.Realize
      (Sum.elim ![tau, sigma, carrierCode, previousValues, infGraph, termCode]
        ![name, coefficient, eqCode, memCode, pairNode]) ↔
      IsNameEntry M tau name coefficient ∧
        IsKuratowskiPair M sigma name pairNode ∧
        IsAtomicValueGraphEntry M carrierCode previousValues pairNode eqCode memCode ∧
        IsBinaryGraphEntry M infGraph coefficient eqCode termCode := by
  have hEntryMap :
      Sum.elim ![tau, sigma, carrierCode, previousValues, infGraph, termCode]
        ![name, coefficient, eqCode, memCode, pairNode] ∘ membershipTermEntryMap =
          ![tau, name, coefficient] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  have hPairMap :
      Sum.elim ![tau, sigma, carrierCode, previousValues, infGraph, termCode]
        ![name, coefficient, eqCode, memCode, pairNode] ∘ membershipTermPairMap =
          ![sigma, name, pairNode] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  have hValueMap :
      Sum.elim ![tau, sigma, carrierCode, previousValues, infGraph, termCode]
        ![name, coefficient, eqCode, memCode, pairNode] ∘ membershipTermValueMap =
          ![carrierCode, previousValues, pairNode, eqCode, memCode] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ j => exact Fin.elim0 j
  have hOperationMap :
      Sum.elim ![tau, sigma, carrierCode, previousValues, infGraph, termCode]
        ![name, coefficient, eqCode, memCode, pairNode] ∘ membershipTermOperationMap =
          ![infGraph, coefficient, eqCode, termCode] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ j => exact Fin.elim0 j
  simp only [membershipTermWitness, Formula.realize_inf]
  rw [Formula.realize_relabel, hEntryMap, entryFormula_realizes,
    Formula.realize_relabel, hPairMap, NameFormula.kuratowskiPair_realizes,
    Formula.realize_relabel, hValueMap, atomicValueGraphFormula_realizes,
    Formula.realize_relabel, hOperationMap, binaryGraphFormula_realizes]

theorem membershipTermFormula_realizes (M : MembershipModel)
    (tau sigma carrierCode previousValues infGraph termCode : M.Carrier) :
    membershipTermFormula.Realize
      ![tau, sigma, carrierCode, previousValues, infGraph, termCode] ↔
      IsMembershipTerm M tau sigma carrierCode previousValues infGraph termCode := by
  rw [membershipTermFormula, Formula.realize_iExs, IsMembershipTerm]
  constructor
  · rintro ⟨values, hvalues⟩
    have hindex : values = ![values 0, values 1, values 2, values 3, values 4] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ j => exact Fin.elim0 j
    rw [hindex] at hvalues
    obtain ⟨hentry, hpair, hvalues, hop⟩ :=
      (membershipTermWitness_realizes M tau sigma carrierCode previousValues infGraph termCode
        (values 0) (values 1) (values 2) (values 3) (values 4)).mp hvalues
    exact ⟨values 0, values 1, values 4, values 2, values 3,
      hentry, hpair, hvalues, hop⟩
  · rintro ⟨name, coefficient, pairNode, eqCode, memCode,
      hentry, hpair, hvalues, hop⟩
    exact ⟨![name, coefficient, eqCode, memCode, pairNode],
      (membershipTermWitness_realizes M tau sigma carrierCode previousValues infGraph termCode
        name coefficient eqCode memCode pairNode).mpr ⟨hentry, hpair, hvalues, hop⟩⟩

def equalityImplicationEntryMap : Fin 3 → Fin 7 ⊕ Fin 6 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inr 1]

def equalityImplicationPairMap : Fin 3 → Fin 7 ⊕ Fin 6 :=
  ![Sum.inr 0, Sum.inl 1, Sum.inr 4]

def equalityImplicationValueMap : Fin 5 → Fin 7 ⊕ Fin 6 :=
  ![Sum.inl 2, Sum.inl 3, Sum.inr 4, Sum.inr 2, Sum.inr 3]

def equalityImplicationComplementMap : Fin 3 → Fin 7 ⊕ Fin 6 :=
  ![Sum.inl 4, Sum.inr 1, Sum.inr 5]

def equalityImplicationJoinMap : Fin 4 → Fin 7 ⊕ Fin 6 :=
  ![Sum.inl 5, Sum.inr 5, Sum.inr 3, Sum.inl 6]

/-- One implication term from Corazza's atomic equality clause. The free variables are
`(sigma,tau,B,previousValues,complGraph,supGraph,termCode)`. The previous graph is evaluated
at `(s,tau)`; its membership output is joined with the complement of sigma's coefficient. -/
noncomputable def equalityImplicationWitness : Formula (Fin 7 ⊕ Fin 6) :=
  entryFormula.relabel equalityImplicationEntryMap ⊓
    (NameFormula.kuratowskiPair.relabel equalityImplicationPairMap ⊓
      (atomicValueGraphFormula.relabel equalityImplicationValueMap ⊓
        (unaryGraphFormula.relabel equalityImplicationComplementMap ⊓
          binaryGraphFormula.relabel equalityImplicationJoinMap)))

/-- Formula for the term `coefficientᶜ ⊔ [[s∈tau]]` in one of the two equality meets. -/
noncomputable def equalityImplicationFormula : Formula (Fin 7) :=
  Formula.iExs (Fin 6) equalityImplicationWitness

/-- Semantic witness relation for an equality-clause implication term. -/
def IsEqualityImplicationTerm (M : MembershipModel)
    (sigma tau carrierCode previousValues complGraph supGraph termCode : M.Carrier) : Prop :=
  ∃ name coefficient eqCode memCode pairNode complementCode,
    IsNameEntry M sigma name coefficient ∧
    IsKuratowskiPair M name tau pairNode ∧
    IsAtomicValueGraphEntry M carrierCode previousValues pairNode eqCode memCode ∧
    IsUnaryGraphEntry M complGraph coefficient complementCode ∧
    IsBinaryGraphEntry M supGraph complementCode memCode termCode

theorem equalityImplicationWitness_realizes (M : MembershipModel)
    (sigma tau carrierCode previousValues complGraph supGraph termCode
      name coefficient eqCode memCode pairNode complementCode : M.Carrier) :
    equalityImplicationWitness.Realize
      (Sum.elim ![sigma, tau, carrierCode, previousValues, complGraph, supGraph, termCode]
        ![name, coefficient, eqCode, memCode, pairNode, complementCode]) ↔
      IsNameEntry M sigma name coefficient ∧
        IsKuratowskiPair M name tau pairNode ∧
        IsAtomicValueGraphEntry M carrierCode previousValues pairNode eqCode memCode ∧
        IsUnaryGraphEntry M complGraph coefficient complementCode ∧
        IsBinaryGraphEntry M supGraph complementCode memCode termCode := by
  have hEntryMap :
      Sum.elim ![sigma, tau, carrierCode, previousValues, complGraph, supGraph, termCode]
        ![name, coefficient, eqCode, memCode, pairNode, complementCode] ∘
          equalityImplicationEntryMap = ![sigma, name, coefficient] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  have hPairMap :
      Sum.elim ![sigma, tau, carrierCode, previousValues, complGraph, supGraph, termCode]
        ![name, coefficient, eqCode, memCode, pairNode, complementCode] ∘
          equalityImplicationPairMap = ![name, tau, pairNode] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  have hValueMap :
      Sum.elim ![sigma, tau, carrierCode, previousValues, complGraph, supGraph, termCode]
        ![name, coefficient, eqCode, memCode, pairNode, complementCode] ∘
          equalityImplicationValueMap = ![carrierCode, previousValues, pairNode, eqCode, memCode] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ j => exact Fin.elim0 j
  have hComplementMap :
      Sum.elim ![sigma, tau, carrierCode, previousValues, complGraph, supGraph, termCode]
        ![name, coefficient, eqCode, memCode, pairNode, complementCode] ∘
          equalityImplicationComplementMap = ![complGraph, coefficient, complementCode] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  have hJoinMap :
      Sum.elim ![sigma, tau, carrierCode, previousValues, complGraph, supGraph, termCode]
        ![name, coefficient, eqCode, memCode, pairNode, complementCode] ∘
          equalityImplicationJoinMap = ![supGraph, complementCode, memCode, termCode] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ j => exact Fin.elim0 j
  simp only [equalityImplicationWitness, Formula.realize_inf]
  rw [Formula.realize_relabel, hEntryMap, entryFormula_realizes,
    Formula.realize_relabel, hPairMap, NameFormula.kuratowskiPair_realizes,
    Formula.realize_relabel, hValueMap, atomicValueGraphFormula_realizes,
    Formula.realize_relabel, hComplementMap, unaryGraphFormula_realizes,
    Formula.realize_relabel, hJoinMap, binaryGraphFormula_realizes]

theorem equalityImplicationFormula_realizes (M : MembershipModel)
    (sigma tau carrierCode previousValues complGraph supGraph termCode : M.Carrier) :
    equalityImplicationFormula.Realize
      ![sigma, tau, carrierCode, previousValues, complGraph, supGraph, termCode] ↔
      IsEqualityImplicationTerm M sigma tau carrierCode previousValues complGraph supGraph
        termCode := by
  rw [equalityImplicationFormula, Formula.realize_iExs, IsEqualityImplicationTerm]
  constructor
  · rintro ⟨values, hvalues⟩
    have hindex : values =
        ![values 0, values 1, values 2, values 3, values 4, values 5] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ i =>
                cases i using Fin.cases with
                | zero => rfl
                | succ j => exact Fin.elim0 j
    rw [hindex] at hvalues
    obtain ⟨hentry, hpair, hvalues, hcompl, hjoin⟩ :=
      (equalityImplicationWitness_realizes M sigma tau carrierCode previousValues complGraph
        supGraph termCode (values 0) (values 1) (values 2) (values 3) (values 4) (values 5)).mp
        hvalues
    exact ⟨values 0, values 1, values 2, values 3, values 4, values 5,
      hentry, hpair, hvalues, hcompl, hjoin⟩
  · rintro ⟨name, coefficient, eqCode, memCode, pairNode, complementCode,
      hentry, hpair, hvalues, hcompl, hjoin⟩
    exact ⟨![name, coefficient, eqCode, memCode, pairNode, complementCode],
      (equalityImplicationWitness_realizes M sigma tau carrierCode previousValues complGraph
        supGraph termCode name coefficient eqCode memCode pairNode complementCode).mpr
        ⟨hentry, hpair, hvalues, hcompl, hjoin⟩⟩

end BooleanNameFormula

namespace MCompleteBooleanAlgebra

/-- Separation extracts the set of name coordinates of a closure-coded Boolean name. Pair
coordinates are bounded by the double union of the name graph; the entry formula selects the
first coordinate of each coded `(name,coefficient)` pair. -/
theorem zfcModel_nameDomain (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (tau : M.1.Carrier)
    (hName : IsInternalName A.booleanNamePreorder tau) :
    ∃ domain, ∀ name, M.1.mem name domain ↔
      ∃ coefficient, BooleanNameFormula.IsNameEntry M.1 tau name coefficient := by
  have hPairEntry : ∀ pair, M.1.mem pair tau →
      ∃ name coefficient, IsKuratowskiPair M.1 name coefficient pair := by
    obtain ⟨closure, hTau, hClosed⟩ := hName
    intro pair hpair
    obtain ⟨name, coefficient, hCode, _hName, _hCoefficient⟩ :=
      hClosed tau hTau pair hpair
    exact ⟨name, coefficient, hCode⟩
  obtain ⟨coordinateBound, hCoordinates⟩ :=
    Toolkit.Foundations.SetTheory.ModelInternalRecursion.zfcModel_doubleUnion_pairCoordinates
      M tau hPairEntry
  obtain ⟨domain, hDomain⟩ := M.2.separation
    (φ := NameRankFormula.asBounded BooleanNameFormula.domainFormula)
    (params := ![tau]) coordinateBound
  refine ⟨domain, ?_⟩
  intro name
  have hindex : Fin.snoc ![tau] name = ![tau, name] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
  have hreal := NameRankFormula.realize_asBounded
    BooleanNameFormula.domainFormula M.1 (Fin.snoc ![tau] name)
  constructor
  · intro hmem
    rcases (hDomain name).mp hmem with ⟨_hBound, hformula⟩
    change (NameRankFormula.asBounded BooleanNameFormula.domainFormula).Realize
      (fun e => nomatch e) (Fin.snoc ![tau] name) at hformula
    have hformula' := hreal.mp hformula
    rw [hindex] at hformula'
    exact (BooleanNameFormula.domainFormula_realizes M.1 tau name).mp
      hformula'
  · rintro ⟨coefficient, hentry⟩
    obtain ⟨pair, hpair, hKPair⟩ := hentry
    have hentry' : BooleanNameFormula.IsNameEntry M.1 tau name coefficient :=
      ⟨pair, hpair, hKPair⟩
    have hBound : M.1.mem name coordinateBound :=
      (hCoordinates name).2 ⟨pair, name, coefficient, hpair, hKPair, Or.inl rfl⟩
    have hformula :
        (NameRankFormula.asBounded BooleanNameFormula.domainFormula).Realize
          (fun e => nomatch e) (Fin.snoc ![tau] name) := by
      have hformula' := (BooleanNameFormula.domainFormula_realizes M.1 tau name).mpr
        ⟨coefficient, hentry'⟩
      rw [← hindex] at hformula'
      exact hreal.mpr hformula'
    exact (hDomain name).2 ⟨hBound, hformula⟩

/-- Separation turns any membership-formula-definable family of encoded Boolean values into a
model-coded subset of `B`. This is the set-building step needed before applying the internal
completeness fields; it does not assume an external complete-lattice structure on `B`. -/
theorem zfcModel_booleanSubsetOfFormula {n : ℕ} (M : ZFCModel) {B : Type v}
    [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)
    (φ : BooleanNameFormula.Formula (Fin (n + 1)))
    (params : Fin n → M.1.Carrier) :
    ∃ X, A.IsSubsetCode X ∧ ∀ b,
      M.1.mem (A.encode b) X ↔
        φ.Realize (Fin.snoc params (A.encode b)) := by
  obtain ⟨X, hX⟩ := M.2.separation
    (φ := NameRankFormula.asBounded φ) (params := params) A.carrierCode
  refine ⟨X, ?_, ?_⟩
  · change ∀ x, M.1.mem x X → M.1.mem x A.carrierCode
    intro x hx
    exact (hX x).mp hx |>.1
  · intro b
    have hreal := NameRankFormula.realize_asBounded φ M.1
      (Fin.snoc params (A.encode b))
    constructor
    · intro hmem
      exact hreal.mp ((hX (A.encode b)).mp hmem |>.2)
    · intro hφ
      apply (hX (A.encode b)).mpr
      exact ⟨(A.encode_mem_iff (A.encode b)).2 ⟨b, rfl⟩, hreal.mpr hφ⟩

/-- Apply the model-relative completeness field to the formula-defined Boolean subset. -/
theorem zfcModel_booleanSupremumOfFormula {n : ℕ} (M : ZFCModel) {B : Type v}
    [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)
    (φ : BooleanNameFormula.Formula (Fin (n + 1)))
    (params : Fin n → M.1.Carrier) :
    ∃ X s, A.IsSubsetCode X ∧ A.IsSupremumCode X s ∧ ∀ b,
      M.1.mem (A.encode b) X ↔ φ.Realize (Fin.snoc params (A.encode b)) := by
  obtain ⟨X, hSubset, hValues⟩ := A.zfcModel_booleanSubsetOfFormula M φ params
  obtain ⟨s, hSupremum⟩ := A.internal_supremum X hSubset
  exact ⟨X, s, hSubset, hSupremum, hValues⟩

/-- Apply the model-relative completeness field to the formula-defined Boolean subset. -/
theorem zfcModel_booleanInfimumOfFormula {n : ℕ} (M : ZFCModel) {B : Type v}
    [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)
    (φ : BooleanNameFormula.Formula (Fin (n + 1)))
    (params : Fin n → M.1.Carrier) :
    ∃ X i, A.IsSubsetCode X ∧ A.IsInfimumCode X i ∧ ∀ b,
      M.1.mem (A.encode b) X ↔ φ.Realize (Fin.snoc params (A.encode b)) := by
  obtain ⟨X, hSubset, hValues⟩ := A.zfcModel_booleanSubsetOfFormula M φ params
  obtain ⟨i, hInfimum⟩ := A.internal_infimum X hSubset
  exact ⟨X, i, hSubset, hInfimum, hValues⟩

/-- Corazza's membership equation takes the join of the terms `tau(t) ⊓ [[sigma=t]]` over
`t ∈ dom(tau)`. Separation builds those terms and internal completeness supplies their coded
supremum. The previous-value graph is only an input relation: this theorem does not construct it
or prove its recursion equations. -/
theorem zfcModel_membershipTermSupremum (M : ZFCModel) {B : Type v}
    [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)
    (tau sigma previousValues : M.1.Carrier) :
    ∃ termSet supremum, A.IsSubsetCode termSet ∧ A.IsSupremumCode termSet supremum ∧
      ∀ b, M.1.mem (A.encode b) termSet ↔
        BooleanNameFormula.IsMembershipTerm M.1 tau sigma A.carrierCode
          previousValues A.infGraph (A.encode b) := by
  obtain ⟨termSet, supremum, hSubset, hSupremum, hValues⟩ :=
    A.zfcModel_booleanSupremumOfFormula M BooleanNameFormula.membershipTermFormula
      ![tau, sigma, A.carrierCode, previousValues, A.infGraph]
  refine ⟨termSet, supremum, hSubset, hSupremum, ?_⟩
  intro b
  have hindex :
      Fin.snoc ![tau, sigma, A.carrierCode, previousValues, A.infGraph] (A.encode b) =
        ![tau, sigma, A.carrierCode, previousValues, A.infGraph, A.encode b] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ j => exact Fin.elim0 j
  rw [hValues b, hindex]
  exact BooleanNameFormula.membershipTermFormula_realizes M.1 tau sigma
    A.carrierCode previousValues A.infGraph (A.encode b)

/-- One of the two Corazza equality meets: Separation collects implication terms, where
coefficient implication is coded as complement followed by Boolean join. -/
theorem zfcModel_equalityImplicationInfimum (M : ZFCModel) {B : Type v}
    [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)
    (sigma tau previousValues : M.1.Carrier) :
    ∃ termSet infimum, A.IsSubsetCode termSet ∧ A.IsInfimumCode termSet infimum ∧
      ∀ b, M.1.mem (A.encode b) termSet ↔
        BooleanNameFormula.IsEqualityImplicationTerm M.1 sigma tau A.carrierCode
          previousValues A.complGraph A.supGraph (A.encode b) := by
  obtain ⟨termSet, infimum, hSubset, hInfimum, hValues⟩ :=
    A.zfcModel_booleanInfimumOfFormula M BooleanNameFormula.equalityImplicationFormula
      ![sigma, tau, A.carrierCode, previousValues, A.complGraph, A.supGraph]
  refine ⟨termSet, infimum, hSubset, hInfimum, ?_⟩
  intro b
  have hindex :
      Fin.snoc ![sigma, tau, A.carrierCode, previousValues, A.complGraph, A.supGraph]
          (A.encode b) =
        ![sigma, tau, A.carrierCode, previousValues, A.complGraph, A.supGraph, A.encode b] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ i =>
                cases i using Fin.cases with
                | zero => rfl
                | succ j => exact Fin.elim0 j
  rw [hValues b, hindex]
  exact BooleanNameFormula.equalityImplicationFormula_realizes M.1 sigma tau A.carrierCode
    previousValues A.complGraph A.supGraph (A.encode b)

/-- The two equality meets are built on their respective name domains. The second invocation
swaps the names, so its recursive node is (t,sigma), as in Corazza's symmetric equality clause. -/
theorem zfcModel_equalityClauseInfima (M : ZFCModel) {B : Type v}
    [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)
    (sigma tau previousValues : M.1.Carrier) :
    ∃ leftTerms leftInf rightTerms rightInf,
      A.IsSubsetCode leftTerms ∧ A.IsInfimumCode leftTerms leftInf ∧
      A.IsSubsetCode rightTerms ∧ A.IsInfimumCode rightTerms rightInf ∧
      (∀ b, M.1.mem (A.encode b) leftTerms ↔
        BooleanNameFormula.IsEqualityImplicationTerm M.1 sigma tau A.carrierCode
          previousValues A.complGraph A.supGraph (A.encode b)) ∧
      (∀ b, M.1.mem (A.encode b) rightTerms ↔
        BooleanNameFormula.IsEqualityImplicationTerm M.1 tau sigma A.carrierCode
          previousValues A.complGraph A.supGraph (A.encode b)) := by
  obtain ⟨leftTerms, leftInf, hLeftSubset, hLeftInf, hLeftValues⟩ :=
    A.zfcModel_equalityImplicationInfimum M sigma tau previousValues
  obtain ⟨rightTerms, rightInf, hRightSubset, hRightInf, hRightValues⟩ :=
    A.zfcModel_equalityImplicationInfimum M tau sigma previousValues
  exact ⟨leftTerms, leftInf, rightTerms, rightInf, hLeftSubset, hLeftInf,
    hRightSubset, hRightInf, hLeftValues, hRightValues⟩

/-- A one-step output code assembled from a supplied previous-value graph. It contains the
membership join, both symmetric equality meets, their Boolean meet as an infGraph entry, and the
Kuratowski graph-entry shape for the resulting equality/membership value pair at (sigma,tau).
This constructs one output code; it does not construct a total recursion graph. -/
theorem zfcModel_atomicBooleanStepOutputCode (M : ZFCModel) {B : Type v}
    [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)
    (sigma tau previousValues : M.1.Carrier) :
    ∃ membershipTerms membershipValue leftTerms leftInf rightTerms rightInf node valuePair entry,
      A.IsSubsetCode membershipTerms ∧ A.IsSupremumCode membershipTerms membershipValue ∧
      A.IsSubsetCode leftTerms ∧ A.IsInfimumCode leftTerms leftInf ∧
      A.IsSubsetCode rightTerms ∧ A.IsInfimumCode rightTerms rightInf ∧
      (∀ b, M.1.mem (A.encode b) membershipTerms ↔
        BooleanNameFormula.IsMembershipTerm M.1 tau sigma A.carrierCode
          previousValues A.infGraph (A.encode b)) ∧
      (∀ b, M.1.mem (A.encode b) leftTerms ↔
        BooleanNameFormula.IsEqualityImplicationTerm M.1 sigma tau A.carrierCode
          previousValues A.complGraph A.supGraph (A.encode b)) ∧
      (∀ b, M.1.mem (A.encode b) rightTerms ↔
        BooleanNameFormula.IsEqualityImplicationTerm M.1 tau sigma A.carrierCode
          previousValues A.complGraph A.supGraph (A.encode b)) ∧
      BooleanNameFormula.IsBinaryGraphEntry M.1 A.infGraph
        (A.encode leftInf) (A.encode rightInf) (A.encode (leftInf ⊓ rightInf)) ∧
      IsKuratowskiPair M.1 (A.encode (leftInf ⊓ rightInf)) (A.encode membershipValue) valuePair ∧
      IsKuratowskiPair M.1 sigma tau node ∧
      IsKuratowskiPair M.1 node valuePair entry := by
  obtain ⟨membershipTerms, membershipValue, hMembershipSubset, hMembershipSup,
      hMembershipValues⟩ :=
    A.zfcModel_membershipTermSupremum M tau sigma previousValues
  obtain ⟨leftTerms, leftInf, rightTerms, rightInf, hLeftSubset, hLeftInf,
      hRightSubset, hRightInf, hLeftValues, hRightValues⟩ :=
    A.zfcModel_equalityClauseInfima M sigma tau previousValues
  obtain ⟨inputPair, hInputPair⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_exists M (A.encode leftInf) (A.encode rightInf)
  obtain ⟨infEntry, hInfEntry⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_exists M inputPair
      (A.encode (leftInf ⊓ rightInf))
  have hInfGraphMem : M.1.mem infEntry A.infGraph :=
    (A.infGraph_correct infEntry).2 ⟨leftInf, rightInf, inputPair, hInputPair, hInfEntry⟩
  have hInfGraphEntry : BooleanNameFormula.IsBinaryGraphEntry M.1 A.infGraph
      (A.encode leftInf) (A.encode rightInf) (A.encode (leftInf ⊓ rightInf)) :=
    ⟨inputPair, infEntry, hInfGraphMem, hInputPair, hInfEntry⟩
  obtain ⟨valuePair, hValuePair⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_exists M
      (A.encode (leftInf ⊓ rightInf)) (A.encode membershipValue)
  obtain ⟨node, hNode⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M sigma tau
  obtain ⟨entry, hEntry⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M node valuePair
  exact ⟨membershipTerms, membershipValue, leftTerms, leftInf, rightTerms, rightInf,
    node, valuePair, entry, hMembershipSubset, hMembershipSup, hLeftSubset, hLeftInf,
    hRightSubset, hRightInf, hMembershipValues, hLeftValues, hRightValues, hInfGraphEntry,
    hValuePair, hNode, hEntry⟩

/-- Construct the input domain Pred_R(node) and restrict a supplied graph to it. Relation
orientation is R child node: the restricted graph has entries whose input is a predecessor. -/
theorem zfcModel_predecessorRestrictedGraph (M : ZFCModel)
    (P R node fullGraph : M.1.Carrier) :
    ∃ predecessors restrictedGraph,
      (∀ child, M.1.mem child predecessors ↔
        M.1.mem child P ∧
          Toolkit.Foundations.SetTheory.ModelInternalRecursion.InternalRelation
            M.1 R child node) ∧
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsGraphRestriction
        M.1 fullGraph predecessors restrictedGraph := by
  obtain ⟨predecessors, hPred⟩ :=
    Toolkit.Foundations.SetTheory.ModelInternalRecursion.zfcModel_predecessorSet
      M P R node
  obtain ⟨restrictedGraph, hRestricted⟩ :=
    Toolkit.Foundations.SetTheory.ModelInternalRecursion.zfcModel_restrictGraph
      M fullGraph predecessors
  exact ⟨predecessors, restrictedGraph, hPred, hRestricted⟩

/-- Any atomic value lookup in a graph restricted to Pred_R(node) is also a lookup in the
original graph, and its input is in P and satisfies R(input,node). This supplies the exact
predecessor boundary needed by the term formulas when their graph argument is this restriction. -/
theorem zfcModel_atomicValueLookup_predecessor (M : ZFCModel) {B : Type v}
    [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)
    (P R node fullGraph predecessors restrictedGraph input eqCode memCode : M.1.Carrier)
    (hPred : ∀ child, M.1.mem child predecessors ↔
      M.1.mem child P ∧
        Toolkit.Foundations.SetTheory.ModelInternalRecursion.InternalRelation
          M.1 R child node)
    (hRestricted :
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsGraphRestriction
        M.1 fullGraph predecessors restrictedGraph)
    (hLookup : BooleanNameFormula.IsAtomicValueGraphEntry M.1 A.carrierCode
      restrictedGraph input eqCode memCode) :
    BooleanNameFormula.IsAtomicValueGraphEntry M.1 A.carrierCode
        fullGraph input eqCode memCode ∧
      M.1.mem input P ∧
        Toolkit.Foundations.SetTheory.ModelInternalRecursion.InternalRelation
          M.1 R input node := by
  rcases hLookup with ⟨heq, hmem, valuePair, hValuePair, hGraphEntry⟩
  rcases hGraphEntry with ⟨entry, hEntryMem, hOutputPair⟩
  rcases (hRestricted entry).mp hEntryMem with
    ⟨hFullEntry, child, output, hRestrictedPair, hChildPred⟩
  rcases NameRankFormula.zfcModel_kuratowskiPair_injective M hOutputPair hRestrictedPair with
    ⟨rfl, rfl⟩
  rcases (hPred input).mp hChildPred with ⟨hInputDomain, hPredecessor⟩
  exact ⟨⟨heq, hmem, valuePair, hValuePair, ⟨entry, hFullEntry, hOutputPair⟩⟩,
    hInputDomain, hPredecessor⟩

/-- A membership summand read from the restricted graph has its recursive node in the
predecessor relation R(child,parent). Other entry and meet data are preserved. -/
theorem membershipTerm_lookup_isPredecessor (M : ZFCModel) {B : Type v}
    [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)
    (tau sigma pairDomain R parent fullGraph predecessors restrictedGraph infGraph termCode :
      M.1.Carrier)
    (hPred : ∀ child, M.1.mem child predecessors ↔
      M.1.mem child pairDomain ∧
        Toolkit.Foundations.SetTheory.ModelInternalRecursion.InternalRelation
          M.1 R child parent)
    (hRestricted :
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsGraphRestriction
        M.1 fullGraph predecessors restrictedGraph)
    (hTerm : BooleanNameFormula.IsMembershipTerm M.1 tau sigma A.carrierCode
      restrictedGraph infGraph termCode) :
    ∃ name coefficient pairNode eqCode memCode,
      BooleanNameFormula.IsNameEntry M.1 tau name coefficient ∧
      IsKuratowskiPair M.1 sigma name pairNode ∧
      BooleanNameFormula.IsAtomicValueGraphEntry M.1 A.carrierCode
        fullGraph pairNode eqCode memCode ∧
      BooleanNameFormula.IsBinaryGraphEntry M.1 infGraph coefficient eqCode termCode ∧
      M.1.mem pairNode pairDomain ∧
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.InternalRelation
        M.1 R pairNode parent := by
  rcases hTerm with ⟨name, coefficient, pairNode, eqCode, memCode,
    hNameEntry, hPair, hValueEntry, hMeetEntry⟩
  rcases zfcModel_atomicValueLookup_predecessor M A pairDomain R parent fullGraph
      predecessors restrictedGraph pairNode eqCode memCode hPred hRestricted hValueEntry with
    ⟨hFullValueEntry, hDomain, hPredecessor⟩
  exact ⟨name, coefficient, pairNode, eqCode, memCode, hNameEntry, hPair,
    hFullValueEntry, hMeetEntry, hDomain, hPredecessor⟩

/-- An equality implication term read from the restricted graph uses a recursive node in
R(child,parent), with child (name,tau). Applying the theorem with swapped names gives (t,sigma). -/
theorem equalityImplication_lookup_isPredecessor (M : ZFCModel) {B : Type v}
    [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)
    (sigma tau pairDomain R parent fullGraph predecessors restrictedGraph complGraph supGraph
      termCode : M.1.Carrier)
    (hPred : ∀ child, M.1.mem child predecessors ↔
      M.1.mem child pairDomain ∧
        Toolkit.Foundations.SetTheory.ModelInternalRecursion.InternalRelation
          M.1 R child parent)
    (hRestricted :
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsGraphRestriction
        M.1 fullGraph predecessors restrictedGraph)
    (hTerm : BooleanNameFormula.IsEqualityImplicationTerm M.1 sigma tau A.carrierCode
      restrictedGraph complGraph supGraph termCode) :
    ∃ name coefficient eqCode memCode pairNode complementCode,
      BooleanNameFormula.IsNameEntry M.1 sigma name coefficient ∧
      IsKuratowskiPair M.1 name tau pairNode ∧
      BooleanNameFormula.IsAtomicValueGraphEntry M.1 A.carrierCode
        fullGraph pairNode eqCode memCode ∧
      BooleanNameFormula.IsUnaryGraphEntry M.1 complGraph coefficient complementCode ∧
      BooleanNameFormula.IsBinaryGraphEntry M.1 supGraph complementCode memCode termCode ∧
      M.1.mem pairNode pairDomain ∧
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.InternalRelation
        M.1 R pairNode parent := by
  rcases hTerm with ⟨name, coefficient, eqCode, memCode, pairNode, complementCode,
    hNameEntry, hPair, hValueEntry, hComplementEntry, hJoinEntry⟩
  rcases zfcModel_atomicValueLookup_predecessor M A pairDomain R parent fullGraph
      predecessors restrictedGraph pairNode eqCode memCode hPred hRestricted hValueEntry with
    ⟨hFullValueEntry, hDomain, hPredecessor⟩
  exact ⟨name, coefficient, eqCode, memCode, pairNode, complementCode,
    hNameEntry, hPair, hFullValueEntry, hComplementEntry, hJoinEntry,
    hDomain, hPredecessor⟩

end MCompleteBooleanAlgebra

/-- Provenance predicate for the set restriction of Jech's single definable rank formula. This
retains the formula witness that IsInternalNameRankGraph alone forgets. -/
def IsJechDefinableRankGraphOn (Z : ZFCModel.{u})
    (J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank.{u})
    (domain graph : Z.1.Carrier) : Prop :=
  ∀ entry, Z.1.mem entry graph ↔
    ∃ name rank, Z.1.mem name domain ∧ J.formula.Realize ![name, rank] ∧
      IsKuratowskiPair Z.1 name rank entry

/-- A pair-coded name entry lowers the formula-defined Jech rank of its first coordinate below
the rank of its parent name. The three strict membership steps are child ∈ singleton, singleton
∈ pair-entry, and pair-entry ∈ parent. The formula provenance hypothesis is essential: an
arbitrary ordinal-valued graph does not suffice. -/
theorem zfcModel_internalNameEntry_rankStrictlyLowers
    (Z : ZFCModel.{u}) (J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank.{u})
    (P : InternalPreorder Z.1) (domain rankGraph : Z.1.Carrier)
    (hClosure : Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsForcingNameClosure
      P domain)
    (hRankGraph : IsInternalNameRankGraph Z.1 domain rankGraph)
    (hRankProvenance : IsJechDefinableRankGraphOn Z J domain rankGraph)
    (parent child coefficient entry : Z.1.Carrier)
    (hParent : Z.1.mem parent domain) (hEntry : Z.1.mem entry parent)
    (hPair : IsKuratowskiPair Z.1 child coefficient entry) :
    ∃ childRank parentRank,
      HasInternalNameRank Z.1 rankGraph child childRank ∧
      HasInternalNameRank Z.1 rankGraph parent parentRank ∧
      Z.1.mem childRank parentRank := by
  obtain ⟨subname, condition, hClosurePair, hSubname, _hCondition⟩ :=
    hClosure parent hParent entry hEntry
  obtain ⟨rfl, _⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective
    Z hPair hClosurePair
  obtain ⟨childRank, hChildRank, _⟩ := hRankGraph.2 child hSubname
  obtain ⟨parentRank, hParentRank, _⟩ := hRankGraph.2 parent hParent
  have rankFormula_of_graph : ∀ {name rank},
      HasInternalNameRank Z.1 rankGraph name rank → J.formula.Realize ![name, rank] := by
    intro name rank hnameRank
    rcases hnameRank with ⟨rankEntry, hRankEntry, hRankPair⟩
    obtain ⟨name', rank', hNameDomain, hFormula, hRankPair'⟩ :=
      (hRankProvenance rankEntry).mp hRankEntry
    obtain ⟨hNameEq, hRankEq⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_injective Z hRankPair' hRankPair
    subst name'
    subst rank'
    exact hFormula
  rcases hPair with ⟨singleton, unorderedPair, hSingleton, hUnordered, hEntryPair⟩
  obtain ⟨singletonRank, hSingletonRank, _⟩ := J.unique_value Z singleton
  obtain ⟨entryRank, hEntryRank, _⟩ := J.unique_value Z entry
  have hChildInSingleton : Z.1.mem child singleton := (hSingleton child).2 rfl
  have hSingletonInEntry : Z.1.mem singleton entry :=
    (hEntryPair singleton).2 (Or.inl rfl)
  have hChildRankInSingletonRank : Z.1.mem childRank singletonRank :=
    J.lowers_membership Z singleton child singletonRank childRank
      hChildInSingleton hSingletonRank (rankFormula_of_graph hChildRank)
  have hSingletonRankInEntryRank : Z.1.mem singletonRank entryRank :=
    J.lowers_membership Z entry singleton entryRank singletonRank
      hSingletonInEntry hEntryRank hSingletonRank
  have hEntryRankInParentRank : Z.1.mem entryRank parentRank :=
    J.lowers_membership Z parent entry parentRank entryRank
      hEntry (rankFormula_of_graph hParentRank) hEntryRank
  have hParentOrdinal :=
    J.ordinal_value Z parent parentRank (rankFormula_of_graph hParentRank)
  have hSingletonRankInParentRank :=
    hParentOrdinal.1 entryRank hEntryRankInParentRank singletonRank hSingletonRankInEntryRank
  have hChildRankInParentRank :=
    hParentOrdinal.1 singletonRank hSingletonRankInParentRank childRank
      hChildRankInSingletonRank
  exact ⟨childRank, parentRank, hChildRank, hParentRank, hChildRankInParentRank⟩

/-- For an entry of sigma, the equality-recursion child (name,tau) has rank pair strictly below
(sigma,tau). The common closure contains all three names; the supplied graph retains its Jech
formula provenance. -/
theorem zfcModel_equalityChildPairRankBelow
    (Z : ZFCModel.{u}) (J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank.{u})
    (P : InternalPreorder Z.1) (domain rankGraph : Z.1.Carrier)
    (hClosure : Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsForcingNameClosure
      P domain)
    (hRankGraph : IsInternalNameRankGraph Z.1 domain rankGraph)
    (hRankProvenance : IsJechDefinableRankGraphOn Z J domain rankGraph)
    (sigma tau name coefficient entry : Z.1.Carrier)
    (hSigma : Z.1.mem sigma domain) (hTau : Z.1.mem tau domain)
    (hEntry : Z.1.mem entry sigma)
    (hPair : IsKuratowskiPair Z.1 name coefficient entry) :
    ∃ nameRank sigmaRank tauRank,
      HasInternalNameRank Z.1 rankGraph name nameRank ∧
      HasInternalNameRank Z.1 rankGraph sigma sigmaRank ∧
      HasInternalNameRank Z.1 rankGraph tau tauRank ∧
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsPairRankBelow
        Z.1 nameRank tauRank sigmaRank tauRank := by
  obtain ⟨nameRank, sigmaRank, hNameRank, hSigmaRank, hStrict⟩ :=
    zfcModel_internalNameEntry_rankStrictlyLowers Z J P domain rankGraph hClosure
      hRankGraph hRankProvenance sigma name coefficient entry hSigma hEntry hPair
  obtain ⟨tauRank, hTauRank, _⟩ := hRankGraph.2 tau hTau
  have hBelow :
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsPairRankBelow
        Z.1 nameRank tauRank sigmaRank tauRank := by
    apply Or.inl
    exact ⟨⟨Or.inr hStrict, Or.inl rfl⟩, Or.inl hStrict⟩
  exact ⟨nameRank, sigmaRank, tauRank, hNameRank, hSigmaRank, hTauRank, hBelow⟩

/-- For an entry of tau, the membership-recursion child (sigma,name) has rank pair strictly
below (sigma,tau). This orientation differs from the equality clause, whose child is (name,tau). -/
theorem zfcModel_membershipChildPairRankBelow
    (Z : ZFCModel.{u}) (J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank.{u})
    (P : InternalPreorder Z.1) (domain rankGraph : Z.1.Carrier)
    (hClosure : Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsForcingNameClosure
      P domain)
    (hRankGraph : IsInternalNameRankGraph Z.1 domain rankGraph)
    (hRankProvenance : IsJechDefinableRankGraphOn Z J domain rankGraph)
    (sigma tau name coefficient entry : Z.1.Carrier)
    (hSigma : Z.1.mem sigma domain) (hTau : Z.1.mem tau domain)
    (hEntry : Z.1.mem entry tau)
    (hPair : IsKuratowskiPair Z.1 name coefficient entry) :
    ∃ sigmaRank nameRank tauRank,
      HasInternalNameRank Z.1 rankGraph sigma sigmaRank ∧
      HasInternalNameRank Z.1 rankGraph name nameRank ∧
      HasInternalNameRank Z.1 rankGraph tau tauRank ∧
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsPairRankBelow
        Z.1 sigmaRank nameRank sigmaRank tauRank := by
  obtain ⟨nameRank, tauRank, hNameRank, hTauRank, hStrict⟩ :=
    zfcModel_internalNameEntry_rankStrictlyLowers Z J P domain rankGraph hClosure
      hRankGraph hRankProvenance tau name coefficient entry hTau hEntry hPair
  obtain ⟨sigmaRank, hSigmaRank, _⟩ := hRankGraph.2 sigma hSigma
  have hBelow :
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsPairRankBelow
        Z.1 sigmaRank nameRank sigmaRank tauRank := by
    apply Or.inl
    exact ⟨⟨Or.inl rfl, Or.inr hStrict⟩, Or.inr hStrict⟩
  exact ⟨sigmaRank, nameRank, tauRank, hSigmaRank, hNameRank, hTauRank, hBelow⟩

/-- Convert a strict pair-rank comparison on four name ranks into an edge of the Separation-coded
pullback relation on name-pair nodes. The rank graph and pair domain are supplied explicitly. -/
theorem zfcModel_pairRankBelow_implies_namePairEdge
    (Z : ZFCModel.{u}) (domain rankGraph namePairs relation : Z.1.Carrier)
    (hNamePairs : ∀ node, Z.1.mem node namePairs ↔
      ∃ left right, Z.1.mem left domain ∧ Z.1.mem right domain ∧
        IsKuratowskiPair Z.1 left right node)
    (hRelation :
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsNamePairRankRelationCode
        Z.1 rankGraph namePairs relation)
    (sourceLeft sourceRight targetLeft targetRight sourceLeftRank sourceRightRank
      targetLeftRank targetRightRank : Z.1.Carrier)
    (hSourceLeft : Z.1.mem sourceLeft domain) (hSourceRight : Z.1.mem sourceRight domain)
    (hTargetLeft : Z.1.mem targetLeft domain) (hTargetRight : Z.1.mem targetRight domain)
    (hSourceLeftRank : HasInternalNameRank Z.1 rankGraph sourceLeft sourceLeftRank)
    (hSourceRightRank : HasInternalNameRank Z.1 rankGraph sourceRight sourceRightRank)
    (hTargetLeftRank : HasInternalNameRank Z.1 rankGraph targetLeft targetLeftRank)
    (hTargetRightRank : HasInternalNameRank Z.1 rankGraph targetRight targetRightRank)
    (hBelow :
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsPairRankBelow
        Z.1 sourceLeftRank sourceRightRank targetLeftRank targetRightRank) :
    ∃ sourceNode targetNode,
      IsKuratowskiPair Z.1 sourceLeft sourceRight sourceNode ∧
      IsKuratowskiPair Z.1 targetLeft targetRight targetNode ∧
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.InternalRelation
        Z.1 relation sourceNode targetNode := by
  obtain ⟨sourceNode, hSourceNode⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_exists Z sourceLeft sourceRight
  obtain ⟨targetNode, hTargetNode⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_exists Z targetLeft targetRight
  have hSourceNodeMem : Z.1.mem sourceNode namePairs :=
    (hNamePairs sourceNode).2
      ⟨sourceLeft, sourceRight, hSourceLeft, hSourceRight, hSourceNode⟩
  have hTargetNodeMem : Z.1.mem targetNode namePairs :=
    (hNamePairs targetNode).2
      ⟨targetLeft, targetRight, hTargetLeft, hTargetRight, hTargetNode⟩
  obtain ⟨sourceRanks, hSourceRanks⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_exists Z sourceLeftRank sourceRightRank
  obtain ⟨targetRanks, hTargetRanks⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_exists Z targetLeftRank targetRightRank
  have hSourceRankPair :=
    (Toolkit.Foundations.SetTheory.ModelInternalRecursion.namePairRankFormula_realizes
      Z.1 rankGraph sourceNode sourceRanks).2
      ⟨sourceLeft, sourceRight, sourceLeftRank, sourceRightRank,
        hSourceNode, hSourceRanks, hSourceLeftRank, hSourceRightRank⟩
  have hTargetRankPair :=
    (Toolkit.Foundations.SetTheory.ModelInternalRecursion.namePairRankFormula_realizes
      Z.1 rankGraph targetNode targetRanks).2
      ⟨targetLeft, targetRight, targetLeftRank, targetRightRank,
        hTargetNode, hTargetRanks, hTargetLeftRank, hTargetRightRank⟩
  have hPairRankCode :=
    (Toolkit.Foundations.SetTheory.ModelInternalRecursion.pairRankCodeFormula_realizes
      Z.1 sourceRanks targetRanks).2
      ⟨sourceLeftRank, sourceRightRank, targetLeftRank, targetRightRank,
        hSourceRanks, hTargetRanks, hBelow⟩
  have hBelowNamePair :
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.NamePairRankBelow
        Z.1 rankGraph sourceNode targetNode :=
    ⟨sourceRanks, targetRanks, hSourceRankPair, hTargetRankPair,
      (Toolkit.Foundations.SetTheory.ModelInternalRecursion.pairRankCodeFormula_realizes
        Z.1 sourceRanks targetRanks).mp hPairRankCode⟩
  exact ⟨sourceNode, targetNode, hSourceNode, hTargetNode,
    (hRelation sourceNode targetNode hSourceNodeMem hTargetNodeMem).2 hBelowNamePair⟩

/-- An equality-recursion child arising from a coded name entry is an edge below the parent in
the Separation-coded name-pair relation. The rank graph must carry the uniform Jech formula
provenance used by the rank-lowering lemma. This proves only the predecessor edge, not a Boolean
valuation or recursion equation. -/
theorem zfcModel_equalityChildNamePairEdge
    (Z : ZFCModel.{u}) (J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank.{u})
    (P : InternalPreorder Z.1) (domain rankGraph namePairs nameRelation : Z.1.Carrier)
    (hClosure : Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsForcingNameClosure
      P domain)
    (hRankGraph : IsInternalNameRankGraph Z.1 domain rankGraph)
    (hRankProvenance : IsJechDefinableRankGraphOn Z J domain rankGraph)
    (hNamePairs : ∀ node, Z.1.mem node namePairs ↔
      ∃ left right, Z.1.mem left domain ∧ Z.1.mem right domain ∧
        IsKuratowskiPair Z.1 left right node)
    (hRelation :
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsNamePairRankRelationCode
        Z.1 rankGraph namePairs nameRelation)
    (sigma tau name coefficient entry : Z.1.Carrier)
    (hSigma : Z.1.mem sigma domain) (hTau : Z.1.mem tau domain)
    (hEntry : Z.1.mem entry sigma)
    (hPair : IsKuratowskiPair Z.1 name coefficient entry) :
    ∃ sourceNode targetNode,
      IsKuratowskiPair Z.1 name tau sourceNode ∧
      IsKuratowskiPair Z.1 sigma tau targetNode ∧
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.InternalRelation
        Z.1 nameRelation sourceNode targetNode := by
  obtain ⟨subname, condition, hClosurePair, hSubname, _⟩ :=
    hClosure sigma hSigma entry hEntry
  obtain ⟨hNameEq, _⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_injective Z hClosurePair hPair
  subst subname
  obtain ⟨nameRank, sigmaRank, tauRank, hNameRank, hSigmaRank, hTauRank, hBelow⟩ :=
    zfcModel_equalityChildPairRankBelow Z J P domain rankGraph hClosure
      hRankGraph hRankProvenance sigma tau name coefficient entry hSigma hTau hEntry hPair
  exact zfcModel_pairRankBelow_implies_namePairEdge Z domain rankGraph namePairs
    nameRelation hNamePairs hRelation name tau sigma tau
    nameRank tauRank sigmaRank tauRank hSubname hTau hSigma hTau
    hNameRank hTauRank hSigmaRank hTauRank hBelow

/-- A membership-recursion child arising from a coded name entry is an edge below the parent in
the Separation-coded name-pair relation. The child coordinates are sigma,name, matching
Corazza's membership clause. This proves only the predecessor edge. -/
theorem zfcModel_membershipChildNamePairEdge
    (Z : ZFCModel.{u}) (J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank.{u})
    (P : InternalPreorder Z.1) (domain rankGraph namePairs nameRelation : Z.1.Carrier)
    (hClosure : Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsForcingNameClosure
      P domain)
    (hRankGraph : IsInternalNameRankGraph Z.1 domain rankGraph)
    (hRankProvenance : IsJechDefinableRankGraphOn Z J domain rankGraph)
    (hNamePairs : ∀ node, Z.1.mem node namePairs ↔
      ∃ left right, Z.1.mem left domain ∧ Z.1.mem right domain ∧
        IsKuratowskiPair Z.1 left right node)
    (hRelation :
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.IsNamePairRankRelationCode
        Z.1 rankGraph namePairs nameRelation)
    (sigma tau name coefficient entry : Z.1.Carrier)
    (hSigma : Z.1.mem sigma domain) (hTau : Z.1.mem tau domain)
    (hEntry : Z.1.mem entry tau)
    (hPair : IsKuratowskiPair Z.1 name coefficient entry) :
    ∃ sourceNode targetNode,
      IsKuratowskiPair Z.1 sigma name sourceNode ∧
      IsKuratowskiPair Z.1 sigma tau targetNode ∧
      Toolkit.Foundations.SetTheory.ModelInternalRecursion.InternalRelation
        Z.1 nameRelation sourceNode targetNode := by
  obtain ⟨subname, condition, hClosurePair, hSubname, _⟩ :=
    hClosure tau hTau entry hEntry
  obtain ⟨hNameEq, _⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_injective Z hClosurePair hPair
  subst subname
  obtain ⟨sigmaRank, nameRank, tauRank, hSigmaRank, hNameRank, hTauRank, hBelow⟩ :=
    zfcModel_membershipChildPairRankBelow Z J P domain rankGraph hClosure
      hRankGraph hRankProvenance sigma tau name coefficient entry hSigma hTau hEntry hPair
  exact zfcModel_pairRankBelow_implies_namePairEdge Z domain rankGraph namePairs
    nameRelation hNamePairs hRelation sigma name sigma tau
    sigmaRank nameRank sigmaRank tauRank hSigma hSubname hSigma hTau
    hSigmaRank hNameRank hSigmaRank hTauRank hBelow
/-- Corazza's join-based genericity predicate over the family of all subsets of the full Boolean
algebra `B` coded in `M`. The generic filter is on all of `B`; the associated forcing conditions
are separately the positive cone `B⁺`. -/
def IsMBooleanGeneric (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (U : Set B) : Prop :=
  ∀ X, A.IsSubsetCode X → ∀ s, A.IsSupremumCode X s → s ∈ U →
    ∃ b, M.1.mem (A.encode b) X ∧ b ∈ U

/-- An ultrafilter on the externalized Boolean algebra `B^M`. -/
structure MBooleanUltrafilter (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) where
  carrier : Set B
  top_mem : (⊤ : B) ∈ carrier
  bot_not_mem : (⊥ : B) ∉ carrier
  upward : ∀ {a b : B}, a ≤ b → a ∈ carrier → b ∈ carrier
  inf_mem : ∀ {a b : B}, a ∈ carrier → b ∈ carrier → a ⊓ b ∈ carrier
  sup_mem_iff : ∀ a b : B, a ⊔ b ∈ carrier ↔ a ∈ carrier ∨ b ∈ carrier
  compl_mem_iff : ∀ a : B, aᶜ ∈ carrier ↔ a ∉ carrier

/-- An ultrafilter which is generic over `M` in Corazza's join-based sense. -/
abbrev MGenericUltrafilter (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) :=
  {U : MBooleanUltrafilter M A // IsMBooleanGeneric M A U.carrier}

/-- The dense-set formulation of `B`-genericity used to obtain a `GenericForcingContext`. -/
def MeetsMInternalDense (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (U : Set B) : Prop :=
  ∀ D : M.1.Carrier,
    Papers.DixmierSpectra260926319v2.ForcingSemantics.InternalDense
      A.forcingPreorder D →
      ∃ b : B, M.1.mem (A.encode b) D ∧ b ∈ U

/-- The order of the Boolean algebra as a formula in chosen free variables. -/
noncomputable def orderFormulaAt {M : ZFCModel} {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) {α : Type*} (i j : α) : BooleanNameFormula.Formula α :=
  A.orderFormula.toFormula.relabel (Sum.elim (fun e : Empty ↦ nomatch e) ![i, j])

theorem orderFormulaAt_realizes {M : ZFCModel} {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) {α : Type*} (i j : α) (v : α → M.1.Carrier) :
    (orderFormulaAt A i j).Realize v ↔ ∃ b c, A.encode b = v i ∧ A.encode c = v j ∧ b ≤ c := by
  rw [orderFormulaAt, Formula.realize_relabel, BoundedFormula.realize_toFormula,
    ← A.orderFormula_correct]
  have h1 : (v ∘ Sum.elim (fun e : Empty ↦ nomatch e) ![i, j]) ∘ Sum.inl =
      fun e : Empty ↦ nomatch e := by
    funext e
    exact nomatch e
  have h2 : (v ∘ Sum.elim (fun e : Empty ↦ nomatch e) ![i, j]) ∘ Sum.inr = ![v i, v j] := by
    exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [h1, h2]

/-- The nonzero elements below a given element or below a member of a given set, as a formula. The
parameters are the set, the element and the code of zero, followed by the free variable. -/
noncomputable def belowFormula {M : ZFCModel} {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) : BooleanNameFormula.Formula (Fin 4) :=
  (Term.equal (Term.var 3) (Term.var 2)).not ⊓
    (orderFormulaAt A 3 1 ⊔
      (Formula.iExs (Fin 1)
        (membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
          orderFormulaAt A (Sum.inl 3) (Sum.inr 0)) : BooleanNameFormula.Formula (Fin 4)))

theorem belowFormula_realizes {M : ZFCModel} {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (X : M.1.Carrier) (c b : B) :
    (belowFormula A).Realize ![X, A.encode c, A.encode ⊥, A.encode b] ↔
      b ≠ ⊥ ∧ (b ≤ c ∨ ∃ x, M.1.mem (A.encode x) X ∧ b ≤ x) := by
  rw [belowFormula, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    Formula.realize_sup, orderFormulaAt_realizes, Formula.realize_iExs]
  refine and_congr ?_ (or_congr ?_ ?_)
  · change A.encode b ≠ A.encode ⊥ ↔ b ≠ ⊥
    exact A.encode_injective.ne_iff
  · constructor
    · rintro ⟨b', c', hb, hc, hle⟩
      have hb' : b' = b := A.encode_injective hb
      have hc' : c' = c := A.encode_injective hc
      rwa [hb', hc'] at hle
    · exact fun h ↦ ⟨b, c, rfl, rfl, h⟩
  · constructor
    · rintro ⟨x, hx⟩
      rw [Formula.realize_inf, Formula.realize_rel₂, MembershipModel.relMap_membership,
        orderFormulaAt_realizes] at hx
      obtain ⟨hx1, b', x', hb, hx', hle⟩ := hx
      have hb' : b' = b := A.encode_injective hb
      refine ⟨x', ?_, hb' ▸ hle⟩
      rw [hx']
      exact hx1
    · rintro ⟨x, hx, hle⟩
      refine ⟨fun _ ↦ A.encode x, ?_⟩
      rw [Formula.realize_inf, Formula.realize_rel₂, MembershipModel.relMap_membership,
        orderFormulaAt_realizes]
      exact ⟨hx, b, x, rfl, rfl, hle⟩

/-- **Genericity by joins and by dense sets**: [an ultrafilter on a Boolean algebra which is
complete in M meets every set in M with join in the ultrafilter exactly when it meets every dense
set of nonzero elements in M](goal).

This is Proposition 11 of §3 of P. Corazza, *Forcing with non-wellfounded models*, Australasian
Journal of Logic 5 (2007), 20–57, p. 34, DOI 10.26686/ajl.v5i0.1784. The algebra is represented by
`A.encode`, and the nonzero elements by the code `A.positiveCarrierCode`. A dense set of nonzero
elements has join 1. Conversely, for a set X with join s the nonzero elements below the complement
of s or below an element of X form a dense set. -/
theorem corazza_ch3_proposition11
    {M : ZFCModel} {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (U : MBooleanUltrafilter M A) :
    IsMBooleanGeneric M A U.carrier ↔ MeetsMInternalDense M A U.carrier := by
  constructor
  · intro hU D hD
    refine hU D (fun x hx ↦ ?_) ⊤ ⟨fun _ _ ↦ le_top, fun t ht ↦ ?_⟩ U.top_mem
    · obtain ⟨b, hb, -⟩ := (A.positiveCarrierCode_mem_iff x).mp (hD.1 x hx)
      exact (A.encode_mem_iff x).mpr ⟨b, hb⟩
    · by_contra htop
      have h1 : tᶜ ≠ ⊥ := fun h ↦ htop (compl_eq_bot.mp h).ge
      obtain ⟨q, hq, hqt, hqD⟩ := hD.2 (A.encode tᶜ)
        ((A.positiveCarrierCode_mem_iff _).mpr ⟨tᶜ, rfl, h1⟩)
      obtain ⟨b, c, hb, hc, hle⟩ := (A.orderFormula_correct q (A.encode tᶜ)).mp hqt
      obtain ⟨b', hb', hne⟩ := (A.positiveCarrierCode_mem_iff q).mp hq
      have h2 : b' = b := A.encode_injective (hb'.trans hb.symm)
      have h3 : c = tᶜ := A.encode_injective hc
      refine hne (h2 ▸ ?_)
      refine disjoint_self.mp ((disjoint_compl_right (a := t)).mono (ht b ?_) (h3 ▸ hle))
      rw [hb]
      exact hqD
  · intro hU X hX s hs hsU
    obtain ⟨D, hD, hDb⟩ := A.zfcModel_booleanSubsetOfFormula M (belowFormula A)
      ![X, A.encode sᶜ, A.encode ⊥]
    have hD' (b : B) : M.1.mem (A.encode b) D ↔
        b ≠ ⊥ ∧ (b ≤ sᶜ ∨ ∃ x, M.1.mem (A.encode x) X ∧ b ≤ x) := by
      rw [hDb, ← belowFormula_realizes]
      have h1 : Fin.snoc ![X, A.encode sᶜ, A.encode ⊥] (A.encode b) =
          ![X, A.encode sᶜ, A.encode ⊥, A.encode b] := by
        refine funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr ⟨rfl, ?_⟩⟩)
        exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
      rw [h1]
    have hdense : InternalDense A.forcingPreorder D := by
      refine ⟨fun q hq ↦ ?_, fun p hp ↦ ?_⟩
      · obtain ⟨b, hb⟩ := (A.encode_mem_iff q).mp (hD q hq)
        rw [← hb] at hq
        exact (A.positiveCarrierCode_mem_iff q).mpr ⟨b, hb, ((hD' b).mp hq).1⟩
      · obtain ⟨b, hb, hne⟩ := (A.positiveCarrierCode_mem_iff p).mp hp
        have key {d : B} (hd : d ≤ b) (hdD : M.1.mem (A.encode d) D) :
            ∃ q, A.forcingPreorder.IsCondition q ∧ A.forcingPreorder.Strengthens q p ∧
              M.1.mem q D :=
          ⟨A.encode d, (A.positiveCarrierCode_mem_iff _).mpr ⟨d, rfl, ((hD' d).mp hdD).1⟩,
            (A.orderFormula_correct _ _).mpr ⟨d, b, rfl, hb, hd⟩, hdD⟩
        by_cases hbs : b ≤ sᶜ
        · exact key le_rfl ((hD' b).mpr ⟨hne, Or.inl hbs⟩)
        · obtain ⟨x, hx, hbx⟩ : ∃ x, M.1.mem (A.encode x) X ∧ b ⊓ x ≠ ⊥ := by
            by_contra hcon
            push Not at hcon
            refine hbs (le_compl_comm.mp (hs.2 bᶜ fun x hx ↦ ?_))
            exact (disjoint_iff.mpr (hcon x hx)).symm.le_compl_right
          exact key inf_le_left ((hD' _).mpr ⟨hbx, Or.inr ⟨x, hx, inf_le_right⟩⟩)
    obtain ⟨b, hbD, hbU⟩ := hU D hdense
    obtain ⟨-, hbs | ⟨x, hx, hbx⟩⟩ := (hD' b).mp hbD
    · exact ((U.compl_mem_iff s).mp (U.upward hbs hbU) hsU).elim
    · exact ⟨x, hx, U.upward hbx hbU⟩

/-- The carrier-level filter induced by an ultrafilter on the externalized Boolean algebra.
Only positive Boolean elements are included, in agreement with Corazza's forcing order `B⁺`. -/
def genericCarrier {M : ZFCModel} {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (U : MBooleanUltrafilter M A) : Set M.1.Carrier :=
  {p | ∃ b, A.encode b = p ∧ b ∈ U.carrier}

/-- A Corazza-generic ultrafilter induces a filter generic for the positive-cone preorder.
Corazza's Proposition 11, proved above, converts join-genericity to meeting all internally coded
dense subsets of `B⁺`. This construction does not produce atomic forcing
relations or a Boolean-valued name evaluation. -/
theorem genericFilter_ofMGenericUltrafilter
    {M : ZFCModel} {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (U : MGenericUltrafilter M A) :
    GenericFilter A.forcingPreorder (genericCarrier A U.1) := by
  let V := U.1
  have hMeet : MeetsMInternalDense M A V.carrier :=
    (corazza_ch3_proposition11 A V).mp U.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨b, rfl, hbU⟩
    have hbot : b ≠ ⊥ := by
      intro hb
      subst b
      exact V.bot_not_mem hbU
    exact (A.positiveCarrierCode_mem_iff (A.encode b)).2 ⟨b, rfl, hbot⟩
  · exact ⟨A.encode ⊤, ⟨⊤, rfl, V.top_mem⟩⟩
  · intro p q hp hq hpq
    rcases hp with ⟨b, hpb, hbU⟩
    obtain ⟨c, hqc, _hcne⟩ := (A.positiveCarrierCode_mem_iff q).mp hq
    obtain ⟨b', c', hb', hc', hle⟩ := (A.orderFormula_correct p q).mp hpq
    have hbEq : b = b' := (A.encode_injective (hb'.trans hpb.symm)).symm
    have hcEq : c' = c := A.encode_injective (hc'.trans hqc.symm)
    subst b'
    subst c'
    exact ⟨c, hqc, V.upward hle hbU⟩
  · intro p q hp hq
    rcases hp with ⟨b, hpb, hbU⟩
    rcases hq with ⟨c, hqc, hcU⟩
    let d : B := b ⊓ c
    have hdU : d ∈ V.carrier := V.inf_mem hbU hcU
    refine ⟨A.encode d, ⟨d, rfl, hdU⟩, ?_, ?_⟩
    · apply (A.orderFormula_correct (A.encode d) p).mpr
      exact ⟨d, b, rfl, hpb, by dsimp [d]; exact inf_le_left⟩
    · apply (A.orderFormula_correct (A.encode d) q).mpr
      exact ⟨d, c, rfl, hqc, by dsimp [d]; exact inf_le_right⟩
  · intro D hD
    obtain ⟨b, hmem, hbU⟩ := hMeet D hD
    exact ⟨A.encode b, ⟨b, rfl, hbU⟩, hmem⟩

/-- Package the preceding filter as the existing model-relative forcing context for `B⁺`. -/
noncomputable def genericContext_ofMGenericUltrafilter
    {M : ZFCModel} {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (U : MGenericUltrafilter M A) :
    GenericForcingContext M.1 where
  forcing := A.forcingPreorder
  preorder := A.forcingPreorder_isPreorder
  generic := genericCarrier A U.1
  genericFilter := genericFilter_ofMGenericUltrafilter A U

end Toolkit.Foundations.SetTheory.CorazzaForcing

end
