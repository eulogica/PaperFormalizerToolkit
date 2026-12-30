module

public import Papers.DixmierSpectra260926319v2.Certificate.SacksNegative
public import Toolkit.Foundations.SetTheory.SacksModel

/-!
# The negative half of the independence of the measurable Dixmier problem

The assertion that all simple separable C*-algebras not of type I have isomorphic spectra, as
measurable spaces, can't be proved in ZFC, if ZFC is consistent. The formalisation of this statement
consists of two theorems.

* `exists_countable_zfcModel_reading`: there is a countable model M of ZFC with standard natural
  numbers in which the coded reading principle holds.
* `exists_simple_not_spectrumMeasurableEquiv_of_codedReading`: the coded reading principle implies
  that two simple separable unital C*-algebras not of type I have different spectra.

The second theorem is proved in Lean, hence from the axioms of ZFC. So its conclusion holds in the
model M of the first theorem. This last step, in which the second theorem is interpreted in M, isn't
formalised. The same applies to the arithmetical statement about formal proofs from the axioms of
ZFC. For the continuum hypothesis see `GodelConsistencyCH`.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory TopologicalSpace Toolkit.Tricks.Analysis.Normed
open Toolkit.Foundations.Topology Toolkit.Foundations.SetTheory

/-- **A model of the reading principle**: [there is a countable model of ZFC with standard natural
numbers in which the coded reading principle holds](goal). -/
theorem exists_countable_zfcModel_reading :
    ∃ (M : ZFCModel.{1}) (O : StandardNaturals M.1), Countable M.1.Carrier ∧ O.SatisfiesReading :=
  let ⟨M, O, hM, hZ, hR⟩ := exists_sacksModel
  ⟨⟨M, hZ⟩, O, hM, hR⟩

/-- Under [the coded reading principle](hyp:h), [there are separable unital simple C*-algebras not
of type I whose spectra are not isomorphic as measurable spaces](goal). -/
theorem exists_simple_not_spectrumMeasurableEquiv_of_codedReading
    (h : ∀ d : (ℕ → Bool) → ℕ → Bool, CodedReading Set.univ fun x y ↦ d x = y) :
    ∃ (A B : Type) (_ : CStarAlgebra A) (_ : CStarAlgebra B), SeparableSpace A ∧ SeparableSpace B ∧
      IsTopologicallySimpleCStarAlgebra A ∧ IsTopologicallySimpleCStarAlgebra B ∧
      ¬ IsTypeI A ∧ ¬ IsTypeI B ∧ ¬ SpectrumMeasurableEquiv A B :=
  SacksReading.exists_simple_not_spectrumMeasurableEquiv (sacksReading_of_coded h)

end Papers.DixmierSpectra260926319v2.Certificate
