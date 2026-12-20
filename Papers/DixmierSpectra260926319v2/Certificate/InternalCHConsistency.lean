module

public import Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion

/-!
# The relative consistency consequence of internal CH

All cardinal comparisons are represented by sets in the supplied membership
model. Its power set of omega and its least uncountable ordinal determine
the continuum hypothesis. Gödel's relative consistency theorem supplies
the cited existence implication for models. To apply the final transport
to the Dixmier assertion, supply the exact membership sentence and the
proof of its truth in every semantic ZFC model satisfying internal CH.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory ForcingSemantics
open Helpers.JechModelRelativeRecursion

universe u

/-- The least inductive set in the internal membership relation. -/
def IsInternalOmega (M : MembershipModel.{u}) (ω : M.Carrier) : Prop :=
  M.IsInductiveSet ω ∧
    ∀ a, M.IsInductiveSet a → ∀ x, M.mem x ω → M.mem x a

/-- The graph internally contains the ordered pair with the stated coordinates. -/
def InternalFunctionValue (M : MembershipModel.{u}) (graph x y : M.Carrier) : Prop :=
  ∃ p, M.mem p graph ∧ M.IsKuratowskiPair x y p

/-- There is a graph in the model for an injection from the first set into the second. -/
def IsInternalInjection (M : MembershipModel.{u}) (a b graph : M.Carrier) : Prop :=
  IsFunctionGraphOn M a graph ∧
    (∀ x y, InternalFunctionValue M graph x y → M.mem y b) ∧
    ∀ x x' y, InternalFunctionValue M graph x y →
      InternalFunctionValue M graph x' y → x = x'

/-- The injection graph has the entire internal target as its range. -/
def IsInternalBijection (M : MembershipModel.{u}) (a b graph : M.Carrier) : Prop :=
  IsInternalInjection M a b graph ∧
    ∀ y, M.mem y b → ∃ x, InternalFunctionValue M graph x y

/-- The least ordinal with no injection into the internal natural numbers. -/
def IsInternalOmegaOne (M : MembershipModel.{u}) (ω ω₁ : M.Carrier) : Prop :=
  IsMembershipOrdinal M ω₁ ∧
    (¬ ∃ f, IsInternalInjection M ω₁ ω f) ∧
    ∀ α, M.mem α ω₁ → ∃ f, IsInternalInjection M α ω f

/-- The internal power set of omega and the first uncountable ordinal are
in bijection via a graph in the membership model. -/
def SatisfiesInternalCH (M : ZFCModel.{u}) : Prop :=
  ∃ ω ω₁ reals bijection, IsInternalOmega M.1 ω ∧
    IsInternalOmegaOne M.1 ω ω₁ ∧ M.1.IsPowerSet ω reals ∧
    IsInternalBijection M.1 reals ω₁ bijection

/-- Truth of a closed membership sentence in the supplied model. -/
def zfcModelRealizes (M : ZFCModel.{u}) (φ : MembershipLanguage.Sentence) : Prop :=
  φ.Realize (M := M.1.Carrier)

/-- Gödel (1939), Theorems 7–10 and final argument, printed pp. 223–224,
DOI 10.1073/pnas.25.4.220. This is its relative-consistency consequence
in terms of satisfiability of ZFC and ZFC with the internal continuum
hypothesis. The target model may differ from the given model. -/
axiom godel1939_relativeConsistency_CH :
    Nonempty (ZFCModel.{u}) → Nonempty { M : ZFCModel.{u} // SatisfiesInternalCH M }

/-- Transport relative consistency from CH to a fixed membership sentence
that holds in each ZFC model of CH. -/
theorem zfcModel_satisfiability_iff_of_internalCH
    (φ : MembershipLanguage.Sentence)
    (hφ : ∀ M : ZFCModel.{u}, SatisfiesInternalCH M → zfcModelRealizes M φ) :
    Nonempty (ZFCModel.{u}) ↔ Nonempty { M : ZFCModel.{u} // zfcModelRealizes M φ } := by
  constructor
  · intro h
    obtain ⟨⟨M, hCH⟩⟩ := godel1939_relativeConsistency_CH h
    exact ⟨⟨M, hφ M hCH⟩⟩
  · rintro ⟨⟨M, _⟩⟩
    exact ⟨M⟩

end Papers.DixmierSpectra260926319v2.Certificate