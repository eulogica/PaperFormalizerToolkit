module

public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanQuotient
public import Papers.DixmierSpectra260926319v2.Helpers.IterationData
import Mathlib.Tactic.FinCases

/-!
# Extensionality in the generic Boolean quotient

Genericity decides internally coded meets by deciding the join of the complementary
terms. The two coded inclusion meets in Boolean equality then give extensionality
in the quotient.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanQuotientExtensionality

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanReflexivity
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanQuotient
open Papers.DixmierSpectra260926319v2.IterationData.GenericQuotientInterface (membershipModel)
open Toolkit.Foundations.SetTheory.CorazzaForcing

universe v

private abbrev F (α : Type*) := NameRankFormula.Formula α

/-- Free variables are the set of inputs, the complement graph, and the output. -/
private noncomputable def complementImageFormula : F (Fin 3) :=
  Formula.iExs (Fin 1)
    (membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
      BooleanNameFormula.unaryGraphFormula.relabel ![Sum.inl 1, Sum.inr 0, Sum.inl 2])

private theorem complementImageFormula_realizes (S : MembershipModel)
    (X complGraph x : S.Carrier) :
    complementImageFormula.Realize ![X, complGraph, x] ↔
      ∃ y, S.mem y X ∧ BooleanNameFormula.IsUnaryGraphEntry S complGraph y x := by
  have h (w : Fin 1 → S.Carrier) :
      (membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
        BooleanNameFormula.unaryGraphFormula.relabel ![Sum.inl 1, Sum.inr 0, Sum.inl 2] :
          F (Fin 3 ⊕ Fin 1)).Realize (Sum.elim ![X, complGraph, x] w) ↔
      S.mem (w 0) X ∧ BooleanNameFormula.IsUnaryGraphEntry S complGraph (w 0) x := by
    have hm : Sum.elim ![X, complGraph, x] w ∘ ![Sum.inl 1, Sum.inr 0, Sum.inl 2] =
        ![complGraph, w 0, x] := by
      funext i
      fin_cases i <;> rfl
    simp only [Formula.realize_inf, Formula.realize_rel₂, Term.realize_var,
      MembershipModel.relMap_membership, Formula.realize_relabel, hm,
      BooleanNameFormula.unaryGraphFormula_realizes]
    rfl
  rw [complementImageFormula, Formula.realize_iExs]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w 0, (h w).mp hw⟩, fun ⟨y, hy⟩ ↦ ⟨![y], (h ![y]).mpr hy⟩⟩

variable (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B)

/-- Separation codes the image of an internal set of Boolean values under complement. -/
theorem zfcModel_complementSubsetCode (X : M.1.Carrier) :
    ∃ Y, A.IsSubsetCode Y ∧ ∀ b,
      M.1.mem (A.encode b) Y ↔ M.1.mem (A.encode bᶜ) X := by
  obtain ⟨Y, hY⟩ := M.2.separation
    (φ := NameRankFormula.asBounded complementImageFormula)
    (params := ![X, A.complGraph]) A.carrierCode
  have hImage x : M.1.mem x Y ↔ M.1.mem x A.carrierCode ∧
      ∃ y, M.1.mem y X ∧ BooleanNameFormula.IsUnaryGraphEntry M.1 A.complGraph y x := by
    have hIndex : Fin.snoc ![X, A.complGraph] x = ![X, A.complGraph, x] := by
      funext i
      fin_cases i <;> rfl
    have hReal := NameRankFormula.realize_asBounded complementImageFormula M.1
      (Fin.snoc ![X, A.complGraph] x)
    have hBounded : M.1.realizesBounded (NameRankFormula.asBounded complementImageFormula)
        (Fin.snoc ![X, A.complGraph] x) ↔ complementImageFormula.Realize ![X, A.complGraph, x] := by
      change (NameRankFormula.asBounded complementImageFormula).Realize (fun e => nomatch e)
        (Fin.snoc ![X, A.complGraph] x) ↔ _
      exact hReal.trans (by rw [hIndex])
    exact (hY x).trans (and_congr Iff.rfl
      (hBounded.trans (complementImageFormula_realizes M.1 X A.complGraph x)))
  refine ⟨Y, fun x hx ↦ ((hImage x).mp hx).1, fun b ↦ ?_⟩
  constructor
  · intro hb
    obtain ⟨_, input, hInput, entry, hEntry, hPair⟩ := (hImage (A.encode b)).mp hb
    obtain ⟨a, hEncoded⟩ := (A.complGraph_correct entry).mp hEntry
    obtain ⟨hA, hComp⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hPair hEncoded
    have hB : b = aᶜ := A.encode_injective hComp
    simpa only [hB, compl_compl, ← hA] using hInput
  · intro hb
    obtain ⟨entry, hPair⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_exists M (A.encode bᶜ) (A.encode b)
    have hEncoded : IsKuratowskiPair M.1 (A.encode bᶜ) (A.encode (bᶜ)ᶜ) entry := by
      simpa only [compl_compl] using hPair
    exact (hImage _).mpr ⟨(A.encode_mem_iff _).mpr ⟨b, rfl⟩, A.encode bᶜ, hb,
      entry, (A.complGraph_correct entry).mpr ⟨bᶜ, hEncoded⟩, hPair⟩

variable (U : MGenericUltrafilter M A)

/-- A coded join belongs to the generic ultrafilter exactly when some term does. -/
theorem genericSupremum_mem_iff (X : M.1.Carrier) (b : B)
    (hX : A.IsSubsetCode X) (hSup : A.IsSupremumCode X b) :
    b ∈ U.1.carrier ↔ ∃ t, M.1.mem (A.encode t) X ∧ t ∈ U.1.carrier :=
  ⟨U.2 X hX b hSup, fun ⟨t, ht, htU⟩ ↦ U.1.upward (hSup.1 t ht) htU⟩

/-- A coded meet belongs to the generic ultrafilter exactly when every term does. -/
theorem genericInfimum_mem_iff (X : M.1.Carrier) (b : B)
    (hInf : A.IsInfimumCode X b) :
    b ∈ U.1.carrier ↔ ∀ t, M.1.mem (A.encode t) X → t ∈ U.1.carrier := by
  constructor
  · intro hb t ht
    exact U.1.upward (hInf.1 t ht) hb
  · intro hAll
    by_contra hNot
    obtain ⟨Y, hY, hCompl⟩ := zfcModel_complementSubsetCode M A X
    have hSup : A.IsSupremumCode Y bᶜ := by
      constructor
      · intro t ht
        simpa only [compl_compl] using compl_le_compl (hInf.1 tᶜ ((hCompl t).mp ht))
      · intro u hu
        have hLower : uᶜ ≤ b := hInf.2 uᶜ (fun t ht ↦ by
          have ht' : M.1.mem (A.encode tᶜ) Y := by
            apply (hCompl tᶜ).mpr
            simpa only [compl_compl] using ht
          simpa only [compl_compl] using compl_le_compl (hu tᶜ ht'))
        simpa only [compl_compl] using compl_le_compl hLower
    obtain ⟨t, ht, htU⟩ := (genericSupremum_mem_iff M A U Y bᶜ hY hSup).mp
      ((U.1.compl_mem_iff b).mpr hNot)
    have htNot : tᶜ ∉ U.1.carrier := (U.1.compl_mem_iff tᶜ).mp (by
      simpa only [compl_compl] using htU)
    exact htNot (hAll tᶜ ((hCompl t).mp ht))

variable (defaultOutputPair : M.1.Carrier) (P : InternalPreorder M.1)

local notation "Names" => Subtype (IsInternalName P)
local notation "value" => atomicBooleanValuationOfNames M A defaultOutputPair P

/-- Equal collections of members modulo a generic ultrafilter imply equality of the names
modulo that ultrafilter. -/
theorem equalValue_mem_of_memberValue_mem_iff (s t : Names)
    (hSame : ∀ v : Names, (value v s).2 ∈ U.1.carrier ↔ (value v t).2 ∈ U.1.carrier) :
    (value s t).1 ∈ U.1.carrier := by
  obtain ⟨_, l, r, hLeft, hRight, hValue⟩ :=
    atomicBooleanValuationOfNames_equations M A defaultOutputPair P s t
  have hInclusion (x y : Names) (i : B)
      (hBound : IsGLB (atomicInclusionTerms M A defaultOutputPair P x y) i)
      (hTransfer : ∀ v : Names, (value v x).2 ∈ U.1.carrier → (value v y).2 ∈ U.1.carrier) :
      i ∈ U.1.carrier := by
    obtain ⟨X, _, hCode⟩ := atomicInclusionTerms_hasSubsetCode M A defaultOutputPair P x y
    have hInf : A.IsInfimumCode X i :=
      ⟨fun b hb ↦ hBound.1 ((hCode b).mp hb),
        fun d hd ↦ hBound.2 (fun b hb ↦ hd b ((hCode b).mpr hb))⟩
    apply (genericInfimum_mem_iff M A U X i hInf).mpr
    intro b hb
    obtain ⟨v, c, hEntry, rfl⟩ := (hCode b).mp hb
    by_cases hc : c ∈ U.1.carrier
    · exact U.1.upward le_sup_right (hTransfer v (U.1.upward
        (atomicMembership_coefficient_le M A defaultOutputPair P x v c hEntry) hc))
    · exact U.1.upward le_sup_left ((U.1.compl_mem_iff c).mpr hc)
  rw [hValue]
  exact U.1.inf_mem
    (hInclusion s t l hLeft (fun v ↦ (hSame v).mp))
    (hInclusion t s r hRight (fun v ↦ (hSame v).mpr))

/-- The quotient by a model-generic ultrafilter satisfies extensionality. -/
theorem quotientModel_extensionality :
    ExtensionalityProperty (quotientModel M A defaultOutputPair P U.1) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro s t hMembers
  apply (nameClass_eq_iff M A defaultOutputPair P U.1 s t).mpr
  apply equalValue_mem_of_memberValue_mem_iff M A U defaultOutputPair P s t
  intro v
  exact (quotientModel_mem_nameClass_iff M A defaultOutputPair P U.1 v s).symm.trans
    ((hMembers (nameClass M A defaultOutputPair P U.1 v)).trans
      (quotientModel_mem_nameClass_iff M A defaultOutputPair P U.1 v t))

/-- The existing positive-condition quotient has the same membership relation as the
direct Boolean quotient on positive names. -/
theorem booleanGenericQuotient_mem_iff
    (x y : QuotientNames M A defaultOutputPair A.forcingPreorder U.1) :
    (booleanGenericQuotient M A defaultOutputPair U).extensionMember x y ↔
      quotientMember M A defaultOutputPair A.forcingPreorder U.1 x y := by
  refine Quotient.inductionOn₂ x y ?_
  intro s t
  exact genericallyMember_iff_value_mem M A defaultOutputPair U s t

/-- Extensionality also holds for the quotient built through the positive-condition interface. -/
theorem booleanGenericQuotient_extensionality :
    ExtensionalityProperty (membershipModel (booleanGenericQuotient M A defaultOutputPair U)) := by
  intro x y h
  apply quotientModel_extensionality M A U defaultOutputPair A.forcingPreorder x y
  intro z
  exact (booleanGenericQuotient_mem_iff M A U defaultOutputPair z x).symm.trans
    ((h z).trans (booleanGenericQuotient_mem_iff M A U defaultOutputPair z y))

/-- The positive-condition quotient realizes the first-order extensionality axiom. -/
theorem booleanGenericQuotient_realizes_extensionality :
    (membershipModel (booleanGenericQuotient M A defaultOutputPair U)).Carrier ⊨
      extensionalitySentence :=
  (MembershipModel.realizes_extensionality _).mpr
    (booleanGenericQuotient_extensionality M A U defaultOutputPair)

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanQuotientExtensionality

end
