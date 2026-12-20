module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Function Topology

abbrev StrongBidual (X : Type*) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] :=
  StrongDual ℝ (StrongDual ℝ X)

abbrev WeakStarBidual (X : Type*) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] :=
  WeakDual ℝ (StrongDual ℝ X)

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The transpose on the actual strong duals of topological vector spaces. -/
noncomputable def strongTranspose (R : E →L[ℝ] F) : StrongDual ℝ F →L[ℝ] StrongDual ℝ E :=
  ContinuousLinearMap.precomp ℝ R

/-- The second adjoint for the actual strong dual topologies. -/
noncomputable def strongBidualAdjoint (R : E →L[ℝ] F) : StrongBidual E →L[ℝ] StrongBidual F :=
  strongTranspose (strongTranspose R)

@[simp] theorem strongBidualAdjoint_apply (R : E →L[ℝ] F) (z : StrongBidual E)
    (φ : StrongDual ℝ F) : strongBidualAdjoint R z φ = z (φ.comp R) := rfl

/-- The same second adjoint between the actual weak-star biduals. -/
noncomputable def weakStarBidualAdjoint (R : E →L[ℝ] F) (z : WeakStarBidual E) : WeakStarBidual F :=
  StrongDual.toWeakDual (strongBidualAdjoint R (WeakDual.toStrongDual z))

@[simp] theorem weakStarBidualAdjoint_apply (R : E →L[ℝ] F) (z : WeakStarBidual E)
    (φ : StrongDual ℝ F) : weakStarBidualAdjoint R z φ = z (φ.comp R) := rfl

theorem continuous_weakStarBidualAdjoint (R : E →L[ℝ] F) : Continuous (weakStarBidualAdjoint R) := by
  apply WeakDual.continuous_of_continuous_eval
  intro φ
  exact WeakDual.eval_continuous (φ.comp R)

/-- The canonical evaluation map into the weak-star bidual, for a general
topological real vector space. Each evaluation on the strong dual is continuous. -/
noncomputable def canonicalWeakStarBidual [ContinuousSMul ℝ F] : F →L[ℝ] WeakStarBidual F where
  toFun x := StrongDual.toWeakDual
    { toFun := fun φ : StrongDual ℝ F ↦ φ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_eval_const x }
  map_add' x y := by
    apply DFunLike.ext
    intro φ
    exact φ.map_add x y
  map_smul' a x := by
    apply DFunLike.ext
    intro φ
    exact φ.map_smul a x
  cont := WeakDual.continuous_of_continuous_eval fun φ ↦ φ.continuous

@[simp] theorem canonicalWeakStarBidual_apply [ContinuousSMul ℝ F] (x : F) (φ : StrongDual ℝ F) :
    canonicalWeakStarBidual x φ = φ x := rfl

theorem canonicalWeakStarBidual_injective [ContinuousSMul ℝ F] [SeparatingDual ℝ F] :
    Function.Injective (canonicalWeakStarBidual (F := F)) := by
  intro x y h
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    fun φ ↦ congrArg (fun z : WeakStarBidual F ↦ z φ) h

section NormedSource

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

@[simp] theorem strongBidualAdjoint_canonical_apply (R : X →L[ℝ] F) (x : X) (φ : StrongDual ℝ F) :
    strongBidualAdjoint R (NormedSpace.inclusionInDoubleDual ℝ X x) φ = φ (R x) := rfl

theorem canonicalWeakStarBidual_comp [ContinuousSMul ℝ F] (R : X →L[ℝ] F) (x : X) :
    canonicalWeakStarBidual (R x) =
      StrongDual.toWeakDual (strongBidualAdjoint R (NormedSpace.inclusionInDoubleDual ℝ X x)) := by
  apply DFunLike.ext
  intro φ
  rfl

theorem strongBidualAdjoint_canonical_eq_zero_iff [SeparatingDual ℝ F] (R : X →L[ℝ] F) (x : X) :
    strongBidualAdjoint R (NormedSpace.inclusionInDoubleDual ℝ X x) = 0 ↔ R x = 0 := by
  constructor
  · intro h
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro φ
    exact congrArg (fun z : StrongBidual F ↦ z φ) h
  · intro h
    ext φ
    simp only [strongBidualAdjoint_canonical_apply, h, map_zero, zero_apply]

end NormedSource
end Papers.ComplexityPolishSubgroups20261115.BidualImages
