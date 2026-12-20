module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax

/-!
# Represented real upper cuts and pairs of cuts

The rational carrier and its strict-order graph are supplied. Separation
collects the cuts inside the represented power set of that carrier. Taking
a Kuratowski square yields the represented carrier of ordered pairs of cuts.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
  (InternalRelation zfcModel_kuratowskiProduct)

/-- A nonempty proper subset of the supplied rational carrier with the closed
upper-cut convention. A rational belongs to the cut exactly when all strictly
larger represented rationals do. See Steven Sabean's Boolean-valued formalization
of Takeuti's cut convention for a related construction.
[InternalRealSyntax.lean](https://github.com/SteveWmoc/boolean-valued-analysis/blob/b3a635d373a0391af3d37586125ad2acf23a7e13/BooleanValuedAnalysis/SetTheory/InternalRealSyntax.lean#L144) -/
def IsInternalRealUpperCut (M : MembershipModel)
    (rationals strictLess cut : M.Carrier) : Prop :=
  InternalSubset M cut rationals ∧
    (∃ q : M.Carrier, M.mem q rationals ∧ M.mem q cut) ∧
    (∃ q : M.Carrier, M.mem q rationals ∧ ¬ M.mem q cut) ∧
    ∀ q : M.Carrier, M.mem q rationals →
      (M.mem q cut ↔
        ∀ r : M.Carrier, M.mem r rationals → InternalRelation M strictLess q r → M.mem r cut)

private noncomputable def realUpperClosureAt {α : Type*}
    (rationals strictLess cut : α) : MembershipLanguage.Formula α :=
  allOne fun i q => (memAt q (i rationals)).imp
    ((memAt q (i cut)).iff
      (allOne fun j r => (memAt r (j (i rationals))).imp
        ((valueAt (j (i strictLess)) (j q) r).imp (memAt r (j (i cut))))))

private theorem realize_realUpperClosureAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (rationals strictLess cut : α) :
    (realUpperClosureAt rationals strictLess cut).Realize v ↔
      ∀ q : M.Carrier, M.mem q (v rationals) →
        (M.mem q (v cut) ↔
          ∀ r : M.Carrier, M.mem r (v rationals) → InternalRelation M (v strictLess) q r →
            M.mem r (v cut)) := by
  simp only [realUpperClosureAt, realize_allOne M, Formula.realize_imp, Formula.realize_iff,
    realize_memAt M, realize_valueAt M, Sum.elim_inl, Sum.elim_inr,
    InternalRelation, InternalFunctionValue,
    ForcingSemantics.IsKuratowskiPair, ForcingSemantics.IsSingleton, ForcingSemantics.IsUnorderedPair,
    MembershipModel.IsKuratowskiPair, MembershipModel.IsUnorderedPair]

/-- Membership-language syntax for a represented closed upper cut. -/
@[no_expose] noncomputable def internalRealUpperCutFormula {α : Type*}
    (rationals strictLess cut : α) : MembershipLanguage.Formula α :=
  internalSubsetFormula cut rationals ⊓
    ((exOne fun i q => memAt q (i rationals) ⊓ memAt q (i cut)) ⊓
      ((exOne fun i q => memAt q (i rationals) ⊓ (memAt q (i cut)).not) ⊓
        realUpperClosureAt rationals strictLess cut))

theorem internalRealUpperCutFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (rationals strictLess cut : α) :
    (internalRealUpperCutFormula rationals strictLess cut).Realize v ↔
      IsInternalRealUpperCut M (v rationals) (v strictLess) (v cut) := by
  simp only [internalRealUpperCutFormula, IsInternalRealUpperCut, Formula.realize_inf,
    internalSubsetFormula_realizes M, realize_exOne M, realize_memAt M, Formula.realize_not,
    realize_realUpperClosureAt M, Sum.elim_inl, Sum.elim_inr]

/-- The represented set of exactly the upper cuts for the supplied rational data. -/
def IsInternalRealUpperCutCarrier (M : MembershipModel)
    (rationals strictLess reals : M.Carrier) : Prop :=
  ∀ cut : M.Carrier, M.mem cut reals ↔ IsInternalRealUpperCut M rationals strictLess cut

/-- Membership-language syntax for the family of all represented cuts. -/
@[no_expose] noncomputable def internalRealUpperCutCarrierFormula {α : Type*}
    (rationals strictLess reals : α) : MembershipLanguage.Formula α :=
  allOne fun i cut => (memAt cut (i reals)).iff
    (internalRealUpperCutFormula (i rationals) (i strictLess) cut)

theorem internalRealUpperCutCarrierFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (rationals strictLess reals : α) :
    (internalRealUpperCutCarrierFormula rationals strictLess reals).Realize v ↔
      IsInternalRealUpperCutCarrier M (v rationals) (v strictLess) (v reals) := by
  simp only [internalRealUpperCutCarrierFormula, IsInternalRealUpperCutCarrier, realize_allOne M,
    Formula.realize_iff, realize_memAt M, internalRealUpperCutFormula_realizes M,
    Sum.elim_inl, Sum.elim_inr]

/-- Power Set and Separation collect the represented closed upper cuts. -/
theorem zfcModel_internalRealUpperCuts (Z : ZFCModel)
    (rationals strictLess : Z.1.Carrier) :
    ∃ reals : Z.1.Carrier, IsInternalRealUpperCutCarrier Z.1 rationals strictLess reals := by
  let formula : MembershipLanguage.Formula (Fin 3) := internalRealUpperCutFormula 0 1 2
  let params : Fin 2 → Z.1.Carrier := ![rationals, strictLess]
  obtain ⟨powers, hPowers⟩ := Z.2.power_set rationals
  obtain ⟨reals, hReals⟩ := zfcModel_separateMembershipFormula Z formula params powers
  refine ⟨reals, fun cut => ?_⟩
  have hTruth : formula.Realize (Fin.snoc params cut) ↔
      IsInternalRealUpperCut Z.1 rationals strictLess cut :=
    internalRealUpperCutFormula_realizes Z.1 (Fin.snoc params cut) 0 1 2
  exact ⟨fun h => hTruth.mp ((hReals cut).mp h).2,
    fun h => (hReals cut).mpr ⟨(hPowers cut).mpr h.1, hTruth.mpr h⟩⟩

/-- The complex-pair carrier consists of represented ordered pairs of the real codes. -/
def IsInternalComplexPairCarrier (M : MembershipModel) (reals pairs : M.Carrier) : Prop :=
  ∀ p : M.Carrier, M.mem p pairs ↔
    ∃ x y : M.Carrier, M.mem x reals ∧ M.mem y reals ∧ M.IsKuratowskiPair x y p

/-- The model contains both the upper-cut carrier and its Kuratowski square. -/
theorem zfcModel_internalRealUpperCutsAndComplexPairs (Z : ZFCModel)
    (rationals strictLess : Z.1.Carrier) :
    ∃ reals pairs : Z.1.Carrier,
      IsInternalRealUpperCutCarrier Z.1 rationals strictLess reals ∧
        IsInternalComplexPairCarrier Z.1 reals pairs := by
  obtain ⟨reals, hReals⟩ := zfcModel_internalRealUpperCuts Z rationals strictLess
  obtain ⟨pairs, hPairs⟩ := zfcModel_kuratowskiProduct Z reals
  exact ⟨reals, pairs, hReals, hPairs⟩

end Papers.DixmierSpectra260926319v2.Certificate
