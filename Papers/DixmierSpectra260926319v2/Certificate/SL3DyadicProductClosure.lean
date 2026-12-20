module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Metrizable.Urysohn
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicCongruence

/-!
# The compact closure of the dyadic diagonal

The closure is taken in the product of the finite discrete reduction targets.
The integer special linear group has an injective homomorphism with dense range
in this infinite compact metrizable group.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

local instance (n : ℕ) : TopologicalSpace (SL3DyadicFactor n) := ⊥

local instance (n : ℕ) : DiscreteTopology (SL3DyadicFactor n) :=
  discreteTopology_bot (SL3DyadicFactor n)

local instance (n : ℕ) : Finite (SL3DyadicFactor n) := finite_sl3DyadicFactor n

/-- The closure of the simultaneous reduction image in the product of the finite targets. -/
def sl3DyadicProductClosure : Subgroup (∀ n : ℕ, SL3DyadicFactor n) :=
  sl3DyadicDiagonal.range.topologicalClosure

/-- The compact group obtained from the reduction image closure. -/
abbrev SL3DyadicCompletion := ↥sl3DyadicProductClosure

instance sl3DyadicCompletionTopology : TopologicalSpace SL3DyadicCompletion :=
  inferInstanceAs (TopologicalSpace ↥sl3DyadicProductClosure)

instance sl3DyadicCompletionIsTopologicalGroup : IsTopologicalGroup SL3DyadicCompletion :=
  inferInstanceAs (IsTopologicalGroup ↥sl3DyadicProductClosure)

instance sl3DyadicCompletionCompact : CompactSpace SL3DyadicCompletion :=
  isCompact_iff_compactSpace.mp sl3DyadicDiagonal.range.isClosed_topologicalClosure.isCompact

instance sl3DyadicCompletionMetrizable : MetrizableSpace SL3DyadicCompletion := by
  letI : ∀ n : ℕ, SecondCountableTopology (SL3DyadicFactor n) :=
    fun n => @Finite.toSecondCountableTopology (SL3DyadicFactor n) _ (finite_sl3DyadicFactor n)
  letI : SecondCountableTopology (∀ n : ℕ, SL3DyadicFactor n) := inferInstance
  letI : SecondCountableTopology SL3DyadicCompletion :=
    Subtype.secondCountableTopology (sl3DyadicProductClosure : Set (∀ n, SL3DyadicFactor n))
  exact metrizableSpace_of_t3_secondCountable SL3DyadicCompletion

/-- The simultaneous reduction homomorphism with codomain restricted to its closure. -/
def sl3DyadicCompletionMap : SL3Integer →* SL3DyadicCompletion :=
  sl3DyadicDiagonal.codRestrict sl3DyadicProductClosure fun A ↦
    sl3DyadicDiagonal.range.le_topologicalClosure ⟨A, rfl⟩

theorem sl3DyadicCompletionMap_injective : Function.Injective sl3DyadicCompletionMap := by
  intro A B h
  exact sl3DyadicDiagonal_injective (congrArg Subtype.val h)

theorem sl3DyadicCompletionMap_denseRange : DenseRange sl3DyadicCompletionMap := by
  apply Subtype.dense_iff.2
  rw [← Set.range_comp]
  change closure (Set.range sl3DyadicDiagonal) ⊆ closure (Set.range sl3DyadicDiagonal)
  exact Subset.rfl

instance sl3DyadicCompletionInfinite : Infinite SL3DyadicCompletion := by
  let f : ℤ → SL3Integer := fun a ↦
    Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 3) ≠ 1) a
  have hf : Function.Injective f := by
    intro a b hab
    have hEntry := congrArg (fun A : SL3Integer ↦ (A : Matrix (Fin 3) (Fin 3) ℤ) 0 1) hab
    simpa only [f, Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), Matrix.single_apply_same, zero_add]
      using hEntry
  letI : Infinite SL3Integer := Infinite.of_injective f hf
  exact Infinite.of_injective sl3DyadicCompletionMap sl3DyadicCompletionMap_injective

end Papers.DixmierSpectra260926319v2.Certificate
