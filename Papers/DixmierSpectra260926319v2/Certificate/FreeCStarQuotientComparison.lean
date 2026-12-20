module

public import Papers.DixmierSpectra260926319v2.Certificate.DiscreteFullGroupCStar
public import Papers.DixmierSpectra260926319v2.Certificate.GNSQuotientPullback

/-!
# The free-group upper comparison

The full group algebra of the countable free group surjects onto the
unitization of the original algebra. The classwise pullback therefore
gives the measurable quotient embedding and both Borel lifts.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace
open scoped CStarAlgebra
open Toolkit.Tricks.Analysis.Normed
open DiscreteFullGroupCStar

universe u

private theorem exists_denseSeq_first_one (A : Type*) [TopologicalSpace A]
    [One A] [SeparableSpace A] :
    ∃ a : ℕ → A, DenseRange a ∧ a 0 = 1 := by
  obtain ⟨a, ha⟩ := exists_dense_seq A
  let b : ℕ → A := fun
    | 0 => 1
    | n + 1 => a n
  refine ⟨b, ?_, rfl⟩
  apply Dense.mono _ ha
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, rfl⟩

/-- The upper comparison of the full pure-state quotient structures for an
arbitrary separable complex C*-algebra, with lifts in both directions on the
quotient image. -/
theorem nonempty_freeCStar_classwiseEmbedding
    (D : Type u) [NonUnitalCStarAlgebra D] [SeparableSpace D]
    [MeasurableSpace (WeakDual ℂ D)] [BorelSpace (WeakDual ℂ D)]
    [MeasurableSpace (WeakDual ℂ FreeCStar.{u})] [BorelSpace (WeakDual ℂ FreeCStar.{u})] :
    letI : PolishSpace {f : WeakDual ℂ D // IsPureState f} := polishSpace_pureStateWeakStar D
    letI : PolishSpace {f : WeakDual ℂ FreeCStar.{u} // IsPureState f} :=
      polishSpace_pureStateWeakStar FreeCStar.{u}
    Nonempty (ClasswiseBorelEmbedding
      (pureStateGNSBorelPresentation D) (pureStateGNSBorelPresentation FreeCStar.{u})) := by
  let U := Unitization ℂ D
  letI : PolishSpace U := polishSpace_complexUnitization
  letI : MeasurableSpace (WeakDual ℂ U) := borel _
  letI : BorelSpace (WeakDual ℂ U) := ⟨rfl⟩
  letI : PolishSpace {f : WeakDual ℂ D // IsPureState f} := polishSpace_pureStateWeakStar D
  letI : PolishSpace {f : WeakDual ℂ FreeCStar.{u} // IsPureState f} :=
    polishSpace_pureStateWeakStar FreeCStar.{u}
  obtain ⟨a, ha, haOne⟩ := exists_denseSeq_first_one FreeCStar.{u}
  obtain ⟨d, hd, hdOne⟩ := exists_denseSeq_first_one U
  obtain ⟨q, hq⟩ := freeCStar_exists_surjective U
  exact ⟨pureStateClasswiseEmbedding_of_unitizationSurjective q hq a ha haOne d hd hdOne⟩

end Papers.DixmierSpectra260926319v2.Certificate
