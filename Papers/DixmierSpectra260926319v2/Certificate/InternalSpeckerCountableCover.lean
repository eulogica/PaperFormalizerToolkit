module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalCHConsistency
public import Toolkit.Foundations.SetTheory.ModelZF

/-!
# Specker's noninjection theorem for a represented countable cover

Here reals are coded by the power set of the model's omega. The cover is
one represented sequence of individually countable sets. The countability
witnesses need not form a represented sequence.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

/-- A represented sequence of countable subsets whose union is the target set. -/
def IsInternalCountableCover (M : MembershipModel) (omega target sequence : M.Carrier) : Prop :=
  IsFunctionGraphOn M omega sequence ∧
    (∀ index piece, InternalFunctionValue M sequence index piece →
      (∀ x, M.mem x piece → M.mem x target) ∧
        ∃ injection, IsInternalInjection M piece omega injection) ∧
    ∀ x, M.mem x target →
      ∃ index piece, M.mem index omega ∧
        InternalFunctionValue M sequence index piece ∧ M.mem x piece

universe u

/-- Specker's theorem as given in Halbeisen, *Combinatorial Set Theory* (2012),
Proposition 4.12, pp. 86–87. A countable cover of the real codes by
countable sets prevents an injection from the model's first uncountable ordinal. -/
axiom halbeisen2012_proposition_4_12_specker
    (M : MembershipModel.{u}) (hZF : SatisfiesZF M)
    {omega omegaOne reals sequence : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals) (hCover : IsInternalCountableCover M omega reals sequence) :
    ¬ ∃ injection, IsInternalInjection M omegaOne reals injection

end Papers.DixmierSpectra260926319v2.Certificate
