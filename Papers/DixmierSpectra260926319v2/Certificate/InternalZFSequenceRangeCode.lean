module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFPrefixRangeRecursion

/-!
# The formula for coding the range of a represented sequence

The formula says that a represented set is the range of a graph, lies
in a supplied family of subsets, and has the given value under the code.
Extensionality and graph functionality determine the output uniquely.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

def IsInternalUnrestrictedRange (M : MembershipModel)
    (target graph range : M.Carrier) : Prop :=
  ∀ y, M.mem y range ↔ M.mem y target ∧ ∃ x, InternalFunctionValue M graph x y

def IsInternalSequenceRangeCode (M : MembershipModel)
    (target family code graph output : M.Carrier) : Prop :=
  ∃ range, M.mem range family ∧ IsInternalUnrestrictedRange M target graph range ∧
    InternalFunctionValue M code range output

@[no_expose] noncomputable def internalUnrestrictedRangeFormula {α : Type*}
    (target graph range : α) : MembershipLanguage.Formula α :=
  allOne fun i y => (memAt y (i range)).iff
    (memAt y (i target) ⊓ (exOne fun j x => valueAt (j (i graph)) x (j y)))

theorem internalUnrestrictedRangeFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (target graph range : α) :
    (internalUnrestrictedRangeFormula target graph range).Realize valuation ↔
      IsInternalUnrestrictedRange M (valuation target) (valuation graph) (valuation range) := by
  simp only [internalUnrestrictedRangeFormula, IsInternalUnrestrictedRange, realize_allOne M, Formula.realize_iff,
    Formula.realize_inf, realize_exOne M, realize_memAt M, realize_valueAt M, Sum.elim_inl, Sum.elim_inr]

@[no_expose] noncomputable def internalSequenceRangeCodeFormula {α : Type*}
    (target family code graph output : α) : MembershipLanguage.Formula α :=
  exOne fun i range => memAt range (i family) ⊓
    (internalUnrestrictedRangeFormula (i target) (i graph) range ⊓ valueAt (i code) range (i output))

theorem internalSequenceRangeCodeFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (target family code graph output : α) :
    (internalSequenceRangeCodeFormula target family code graph output).Realize valuation ↔
      IsInternalSequenceRangeCode M (valuation target) (valuation family) (valuation code)
        (valuation graph) (valuation output) := by
  simp only [internalSequenceRangeCodeFormula, IsInternalSequenceRangeCode, realize_exOne M,
    Formula.realize_inf, realize_memAt M, internalUnrestrictedRangeFormula_realizes M, realize_valueAt M,
    Sum.elim_inl, Sum.elim_inr]

/-- Coding a represented range in the domain of the code graph gives one output. -/
theorem internalSequenceRangeCode_existsUnique (M : MembershipModel) (hZF : SatisfiesZF M)
    {target family code graph range : M.Carrier} (hCode : IsInternalInjection M family target code)
    (hRange : IsInternalUnrestrictedRange M target graph range) (hMember : M.mem range family) :
    ∃! output, M.mem output target ∧ IsInternalSequenceRangeCode M target family code graph output := by
  obtain ⟨output, hOutput⟩ : ∃ output, InternalFunctionValue M code range output :=
    hCode.1.2.1 range hMember
  refine ⟨output, ⟨hCode.2.1 range output hOutput, range, hMember, hRange, hOutput⟩, ?_⟩
  rintro other ⟨_, range', _, hRange', hOther⟩
  have hEq : range' = range :=
    hZF.extensionality range' range fun x ↦ (hRange' x).trans (hRange x).symm
  subst range'
  exact graphValue_unique M hCode.1 hOther hOutput

end Papers.DixmierSpectra260926319v2.Certificate
