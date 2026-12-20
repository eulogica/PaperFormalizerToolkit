module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalSpeckerCountableCover

/-!
# The quotient-cardinality obstruction from a countable cover

Once the real codes for countable well-orders give a represented surjection
onto the first uncountable ordinal, that ordinal is a represented surjective
image of the reals. Specker's theorem supplies the noninjection.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

/-- A represented function with the specified domain and exactly the specified range. -/
def IsInternalSurjection (M : MembershipModel) (domain range graph : M.Carrier) : Prop :=
  IsFunctionGraphOn M domain graph ∧
    (∀ x y, InternalFunctionValue M graph x y → M.mem y range) ∧
    ∀ y, M.mem y range → ∃ x, M.mem x domain ∧ InternalFunctionValue M graph x y

universe u

/-- Halbeisen, *Combinatorial Set Theory* (2012), Theorem 4.11, p. 86.
The surjection from the real codes onto the first uncountable ordinal exists in ZF. -/
axiom halbeisen2012_theorem_4_11_reals_surject_omegaOne
    (M : MembershipModel.{u}) (hZF : SatisfiesZF M)
    {omega omegaOne reals : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals) :
    ∃ graph, IsInternalSurjection M reals omegaOne graph

/-- The first two conclusions of the countable-cover obstruction, with the
real-code surjection onto omega-one supplied as a represented graph. -/
theorem internalQuotientCardinalityObstruction_of_countableCover
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega omegaOne reals sequence realOrdinalCode : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals)
    (hCover : IsInternalCountableCover M omega reals sequence)
    (hCode : IsInternalSurjection M reals omegaOne realOrdinalCode) :
    (¬ ∃ injection, IsInternalInjection M omegaOne reals injection) ∧
      ∃ quotient graph, IsInternalSurjection M reals quotient graph ∧
        ¬ ∃ injection, IsInternalInjection M quotient reals injection := by
  have hNoInjection := halbeisen2012_proposition_4_12_specker M hZF hOmega hOmegaOne hReals hCover
  exact ⟨hNoInjection, omegaOne, realOrdinalCode, hCode, hNoInjection⟩

end Papers.DixmierSpectra260926319v2.Certificate
