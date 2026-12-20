module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax
public import Toolkit.Foundations.SetTheory.ModelZF

/-!
# Set-valued ordinal recursion in a semantic ZF model

Jech's ordinal sequence recursion takes a function on the shorter
sequences in a fixed set to a sequence of the given ordinal length.
The operation here is specified by a membership-language formula with
a finite tuple of parameters.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory ForcingSemantics
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

def IsInternalSequenceRestriction (M : MembershipModel)
    (target index graph restriction : M.Carrier) : Prop :=
  IsInternalSequenceIn M index target restriction ∧
    ∀ x y, InternalFunctionValue M restriction x y ↔
      M.mem x index ∧ InternalFunctionValue M graph x y

/-- Jech, *Set Theory* (2003), Corollary 2.16, printed p. 22, in the
existence form for a formula-defined operation on the shorter sequences. -/
axiom jech2003_corollary_2_16_ordinal_sequence_recursion {n : ℕ}
    (M : MembershipModel) (hZF : SatisfiesZF M) (ordinal target : M.Carrier)
    (hOrdinal : IsMembershipOrdinal M ordinal)
    (operation : MembershipLanguage.Formula (Fin (n + 2)))
    (params : Fin n → M.Carrier)
    (hTotal : ∀ index initialSequence, M.mem index ordinal → IsInternalSequenceIn M index target initialSequence →
      ∃! output, M.mem output target ∧
        operation.Realize (Fin.snoc (Fin.snoc params initialSequence) output)) :
    ∃ graph, IsInternalSequenceIn M ordinal target graph ∧
      ∀ index output, M.mem index ordinal → InternalFunctionValue M graph index output →
        ∃ initialSequence, IsInternalSequenceRestriction M target index graph initialSequence ∧
          operation.Realize (Fin.snoc (Fin.snoc params initialSequence) output)

end Papers.DixmierSpectra260926319v2.Certificate
