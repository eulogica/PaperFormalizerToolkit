module

public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleFormula
public import Papers.DixmierSpectra260926319v2.Helpers.IterationData

/-!
# The ultrafilter quotient of internal names

The verified Boolean atomic laws give an equivalence relation and compatible membership
on the name quotient. The construction requires a coded internally complete algebra
and an ultrafilter on its external carrier. For a generic ultrafilter the same laws also
construct the existing forcing and quotient interfaces for the positive conditions.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanQuotient

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanReflexivity
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleFormula
open Toolkit.Foundations.SetTheory.CorazzaForcing

universe v

variable (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)

section Quotient

variable (P : InternalPreorder M.1) (U : MBooleanUltrafilter M A)

local notation "Names" => Subtype (IsInternalName P)
local notation "value" => atomicBooleanValuationOfNames M A defaultOutputPair P

/-- Equality of names modulo the ultrafilter. -/
noncomputable def nameSetoid : Setoid Names where
  r x y := (value x y).1 ∈ U.carrier
  iseqv :=
    ⟨fun x ↦ by
        rw [atomicBooleanValuationOfNames_equality_refl M A defaultOutputPair P x]
        exact U.top_mem,
      fun {x y} h ↦ by
        rw [atomicBooleanValuationOfNames_equality_symm M A defaultOutputPair P y x]
        exact h,
      fun {x y z} hxy hyz ↦
        U.upward
          (atomicBooleanValuationOfNames_atomicLaws M A defaultOutputPair P x y z).transitivity
          (U.inf_mem hxy hyz)⟩

/-- Boolean membership is invariant under equality modulo the ultrafilter in both positions. -/
theorem member_respects {x x' y y' : Names}
    (hx : (nameSetoid M A defaultOutputPair P U).r x x')
    (hy : (nameSetoid M A defaultOutputPair P U).r y y') :
    (value x y).2 ∈ U.carrier ↔ (value x' y').2 ∈ U.carrier := by
  have transfer {a a' b b' : Names}
      (ha : (nameSetoid M A defaultOutputPair P U).r a a')
      (hb : (nameSetoid M A defaultOutputPair P U).r b b')
      (hm : (value a b).2 ∈ U.carrier) :
      (value a' b').2 ∈ U.carrier := by
    have hm' : (value a' b).2 ∈ U.carrier :=
      U.upward (atomicBooleanValuationOfNames_atomicLaws M A defaultOutputPair P a b a').memberCongr
        (U.inf_mem hm ha)
    exact U.upward
      (atomicBooleanValuationOfNames_atomicLaws M A defaultOutputPair P a' b b').containerCongr
      (U.inf_mem hm' hb)
  exact ⟨transfer hx hy,
    transfer ((nameSetoid M A defaultOutputPair P U).symm hx)
      ((nameSetoid M A defaultOutputPair P U).symm hy)⟩

/-- The carrier of the atomic ultrafilter quotient. -/
abbrev QuotientNames := Quotient (nameSetoid M A defaultOutputPair P U)

/-- The class of an internal name in the ultrafilter quotient. -/
noncomputable def nameClass (x : Names) : QuotientNames M A defaultOutputPair P U :=
  Quotient.mk _ x

/-- Membership on the quotient of internal names. -/
noncomputable def quotientMember (x y : QuotientNames M A defaultOutputPair P U) : Prop :=
  Quotient.liftOn₂ x y (fun s t ↦ (value s t).2 ∈ U.carrier)
    (fun _ _ _ _ hS hT ↦ propext (member_respects M A defaultOutputPair P U hS hT))

/-- The membership-language structure carried by the ultrafilter quotient. -/
noncomputable def quotientModel : MembershipModel :=
  ⟨QuotientNames M A defaultOutputPair P U, quotientMember M A defaultOutputPair P U⟩

theorem nameClass_eq_iff (x y : Names) :
    nameClass M A defaultOutputPair P U x = nameClass M A defaultOutputPair P U y ↔
      (value x y).1 ∈ U.carrier :=
  Quotient.eq

theorem quotientModel_mem_nameClass_iff (x y : Names) :
    (quotientModel M A defaultOutputPair P U).mem
        (nameClass M A defaultOutputPair P U x) (nameClass M A defaultOutputPair P U y) ↔
      (value x y).2 ∈ U.carrier :=
  Iff.rfl

/-- Realization in the quotient with the specified names as parameters. -/
def quotientRealizes {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty n)
    (xs : Fin n → Names) : Prop :=
  letI : MembershipLanguage.Structure (QuotientNames M A defaultOutputPair P U) :=
    membershipStructure _ (quotientMember M A defaultOutputPair P U)
  φ.Realize (fun e ↦ nomatch e) (fun i ↦ nameClass M A defaultOutputPair P U (xs i))

theorem quotientRealizes_eqBound_iff {n : ℕ} (i j : Fin n) (xs : Fin n → Names) :
    quotientRealizes M A defaultOutputPair P U (eqBound i j) xs ↔
      (value (xs i) (xs j)).1 ∈ U.carrier :=
  nameClass_eq_iff M A defaultOutputPair P U (xs i) (xs j)

theorem quotientRealizes_memBound_iff {n : ℕ} (i j : Fin n) (xs : Fin n → Names) :
    quotientRealizes M A defaultOutputPair P U (memBound i j) xs ↔
      (value (xs i) (xs j)).2 ∈ U.carrier :=
  quotientModel_mem_nameClass_iff M A defaultOutputPair P U (xs i) (xs j)

end Quotient

section PositiveForcing

variable (U : MGenericUltrafilter M A)

local notation "Context" => genericContext_ofMGenericUltrafilter A U
local notation "value" =>
  atomicBooleanValuationOfNames M A defaultOutputPair (MCompleteBooleanAlgebra.forcingPreorder A)

/-- A condition forces an atom when its Boolean element is below the atom's value. -/
noncomputable def booleanAtomicForcing : AtomicForcing Context where
  equal p s t := ∃ b, A.encode b = p.1 ∧ b ≤ (value s t).1
  member p s t := ∃ b, A.encode b = p.1 ∧ b ≤ (value s t).2

private theorem exists_generic_below_iff (b : B) :
    (∃ p : ForcingCondition Context, p.1 ∈ genericCarrier A U.1 ∧
      ∃ a : B, A.encode a = p.1 ∧ a ≤ b) ↔ b ∈ U.1.carrier := by
  constructor
  · rintro ⟨p, ⟨a, hA, ha⟩, a', hA', hLe⟩
    have hEq := A.encode_injective (hA.trans hA'.symm)
    subst a'
    exact U.1.upward hLe ha
  · intro hb
    have hPositive : b ≠ ⊥ := fun heq ↦ U.1.bot_not_mem (heq ▸ hb)
    have hCond : A.forcingPreorder.IsCondition (A.encode b) :=
      (A.positiveCarrierCode_mem_iff _).mpr ⟨b, rfl, hPositive⟩
    exact ⟨⟨A.encode b, hCond⟩, ⟨b, rfl, hb⟩, b, rfl, le_rfl⟩

theorem genericallyEqual_iff_value_mem (s t : ForcingName Context) :
    GenericallyEqual (booleanAtomicForcing M A defaultOutputPair U) s t ↔
      (value s t).1 ∈ U.1.carrier :=
  exists_generic_below_iff M A U (value s t).1

theorem genericallyMember_iff_value_mem (s t : ForcingName Context) :
    GenericallyMember (booleanAtomicForcing M A defaultOutputPair U) s t ↔
      (value s t).2 ∈ U.1.carrier :=
  exists_generic_below_iff M A U (value s t).2

/-- The Boolean atoms instantiate the existing positive-condition generic quotient interface. -/
noncomputable def booleanGenericQuotient :
    GenericQuotientInterface Context (booleanAtomicForcing M A defaultOutputPair U) where
  nameSetoid := nameSetoid M A defaultOutputPair A.forcingPreorder U.1
  nameSetoid_iff s t := (genericallyEqual_iff_value_mem M A defaultOutputPair U s t).symm
  member_respects := by
    intro s s' t t' hs ht
    exact (genericallyMember_iff_value_mem M A defaultOutputPair U s t).trans
      ((member_respects M A defaultOutputPair A.forcingPreorder U.1 hs ht).trans
        (genericallyMember_iff_value_mem M A defaultOutputPair U s' t').symm)

end PositiveForcing


section ChangeOfConditions

variable (P Q : InternalPreorder M.1)
variable (hConditions : ∀ c, P.IsCondition c → Q.IsCondition c)

/-- A name remains a name when the permitted coefficient set is enlarged. -/
def nameOfConditionsSubset (s : Subtype (IsInternalName P)) : Subtype (IsInternalName Q) := by
  refine ⟨s.1, ?_⟩
  obtain ⟨domain, hs, hClosure⟩ := s.2
  refine ⟨domain, hs, ?_⟩
  intro n hn p hp
  obtain ⟨sub, c, hPair, hSub, hC⟩ := hClosure n hn p hp
  exact ⟨sub, c, hPair, hSub, hConditions c hC⟩

/-- Enlarging the coefficient set leaves both selected atomic values unchanged. The same
stage graph serves the larger coefficient set because the underlying name codes are unchanged. -/
theorem atomicValue_of_conditionsSubset (s t : Subtype (IsInternalName P)) :
    atomicBooleanValuationOfNames M A defaultOutputPair Q
        (nameOfConditionsSubset M P Q hConditions s) (nameOfConditionsSubset M P Q hConditions t) =
      atomicBooleanValuationOfNames M A defaultOutputPair P s t := by
  let s' := nameOfConditionsSubset M P Q hConditions s
  let t' := nameOfConditionsSubset M P Q hConditions t
  let code := atomicBooleanStageValueCodeOfNames M A defaultOutputPair P s t
  have hCode : IsAtomicBooleanStageValueCode M A defaultOutputPair P s.1 t.1 code :=
    atomicBooleanStageValueCodeOfNames_spec M A defaultOutputPair P s t
  have hCode' : IsAtomicBooleanStageValueCode M A defaultOutputPair Q s'.1 t'.1 code := by
    obtain ⟨domain, pairs, relation, graph, node, entry, hClosed, hS, hT, hPairs,
      hRel, hOn, hWF, hSol, hNode, hNodeMem, hEntry, hPair⟩ := hCode
    refine ⟨domain, pairs, relation, graph, node, entry, ?_, hS, hT, hPairs,
      hRel, hOn, hWF, hSol, hNode, hNodeMem, hEntry, hPair⟩
    intro n hn p hp
    obtain ⟨sub, c, hp, hSub, hC⟩ := hClosed n hn p hp
    exact ⟨sub, c, hp, hSub, hConditions c hC⟩
  have hSameCode := atomicBooleanStageValueCode_unique M A defaultOutputPair Q
    s'.1 t'.1 code (atomicBooleanStageValueCodeOfNames M A defaultOutputPair Q s' t')
    hCode' (atomicBooleanStageValueCodeOfNames_spec M A defaultOutputPair Q s' t')
  have hPair' := atomicBooleanValuationOfNames_spec M A defaultOutputPair Q s' t'
  rw [← hSameCode] at hPair'
  have hPair := atomicBooleanValuationOfNames_spec M A defaultOutputPair P s t
  obtain ⟨he, hm⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hPair' hPair
  exact Prod.ext (A.encode_injective he) (A.encode_injective hm)

variable (U : MBooleanUltrafilter M A)

/-- The induced inclusion between ultrafilter quotients when the coefficient set is enlarged. -/
noncomputable def quotientEmbeddingOfConditionsSubset :
    QuotientNames M A defaultOutputPair P U ↪ QuotientNames M A defaultOutputPair Q U where
  toFun := Quotient.lift
    (fun s ↦ nameClass M A defaultOutputPair Q U (nameOfConditionsSubset M P Q hConditions s))
    (by
      intro s t h
      apply (nameClass_eq_iff M A defaultOutputPair Q U _ _).mpr
      rw [atomicValue_of_conditionsSubset M A defaultOutputPair P Q hConditions s t]
      exact h)
  inj' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro s t h
    have he := (nameClass_eq_iff M A defaultOutputPair Q U
      (nameOfConditionsSubset M P Q hConditions s)
      (nameOfConditionsSubset M P Q hConditions t)).mp h
    rw [atomicValue_of_conditionsSubset M A defaultOutputPair P Q hConditions s t] at he
    exact Quotient.sound he

/-- The inclusion preserves and reflects the descended membership relation. -/
theorem quotientEmbeddingOfConditionsSubset_mem_iff
    (x y : QuotientNames M A defaultOutputPair P U) :
    quotientMember M A defaultOutputPair Q U
        (quotientEmbeddingOfConditionsSubset M A defaultOutputPair P Q hConditions U x)
        (quotientEmbeddingOfConditionsSubset M A defaultOutputPair P Q hConditions U y) ↔
      quotientMember M A defaultOutputPair P U x y := by
  refine Quotient.inductionOn₂ x y ?_
  intro s t
  change (atomicBooleanValuationOfNames M A defaultOutputPair Q
    (nameOfConditionsSubset M P Q hConditions s)
    (nameOfConditionsSubset M P Q hConditions t)).2 ∈ U.carrier ↔
      (atomicBooleanValuationOfNames M A defaultOutputPair P s t).2 ∈ U.carrier
  rw [atomicValue_of_conditionsSubset M A defaultOutputPair P Q hConditions s t]

end ChangeOfConditions

/-- Positive Boolean coefficients are also coefficients in the full Boolean algebra. -/
theorem positiveConditions_subset_full (p : M.1.Carrier)
    (h : A.forcingPreorder.IsCondition p) : A.booleanNamePreorder.IsCondition p := by
  obtain ⟨b, hb, _⟩ := (A.positiveCarrierCode_mem_iff p).mp h
  exact (A.encode_mem_iff p).mpr ⟨b, hb⟩

/-- The positive-condition quotient embeds into the quotient using all Boolean coefficients. -/
noncomputable def positiveQuotientEmbedding (U : MBooleanUltrafilter M A) :
    QuotientNames M A defaultOutputPair A.forcingPreorder U ↪
      QuotientNames M A defaultOutputPair A.booleanNamePreorder U :=
  quotientEmbeddingOfConditionsSubset M A defaultOutputPair A.forcingPreorder
    A.booleanNamePreorder (positiveConditions_subset_full M A) U

theorem positiveQuotientEmbedding_mem_iff (U : MBooleanUltrafilter M A)
    (x y : QuotientNames M A defaultOutputPair A.forcingPreorder U) :
    quotientMember M A defaultOutputPair A.booleanNamePreorder U
        (positiveQuotientEmbedding M A defaultOutputPair U x)
        (positiveQuotientEmbedding M A defaultOutputPair U y) ↔
      quotientMember M A defaultOutputPair A.forcingPreorder U x y :=
  quotientEmbeddingOfConditionsSubset_mem_iff M A defaultOutputPair A.forcingPreorder
    A.booleanNamePreorder (positiveConditions_subset_full M A) U x y

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanQuotient

end
