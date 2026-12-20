module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelOperations
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CanonicalModels

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousConstSMul ℝ F]

/-- A multiplicative Borel-class minimal subgroup containing a real subspace is itself a real
subspace. The competitors are the preimages of the subgroup under scalar multiplication. -/
noncomputable def submoduleOfPiMinimal (X : Submodule ℝ F) (S : Subgroup (Multiplicative F))
    (α : Ordinal.{0}) (hS : BorelHierarchy.IsPi (Multiplicative F) α (S : Set (Multiplicative F)))
    (hContains : ∀ x : F, x ∈ X → Multiplicative.ofAdd x ∈ S)
    (hMin : ∀ L : Subgroup (Multiplicative F),
      BorelHierarchy.IsPi (Multiplicative F) α (L : Set (Multiplicative F)) →
      (∀ x : F, x ∈ X → Multiplicative.ofAdd x ∈ L) → S ≤ L) : Submodule ℝ F where
  carrier := {x | Multiplicative.ofAdd x ∈ S}
  zero_mem' := S.one_mem
  add_mem' hx hy := S.mul_mem hx hy
  smul_mem' t x hx := by
    let f : Multiplicative F →* Multiplicative F :=
      { toFun := fun y ↦ Multiplicative.ofAdd (t • Multiplicative.toAdd y)
        map_one' := by change Multiplicative.ofAdd (t • (0 : F)) = 1; rw [smul_zero]; rfl
        map_mul' := fun y z ↦ by
          change t • (Multiplicative.toAdd y + Multiplicative.toAdd z) =
            t • Multiplicative.toAdd y + t • Multiplicative.toAdd z
          exact smul_add t _ _ }
    have hf : Continuous f := by
      change Continuous (fun y : F ↦ t • y)
      exact continuous_const_smul t
    have hComap :
        BorelHierarchy.IsPi (Multiplicative F) α (S.comap f : Set (Multiplicative F)) :=
      hS.preimage hf
    have hLe : S ≤ S.comap f := hMin _ hComap fun y hy ↦
      hContains (t • y) (X.smul_mem t hy)
    exact hLe hx

end Papers.ComplexityPolishSubgroups20261115.CanonicalModels
