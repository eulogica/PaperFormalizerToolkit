module
public import Papers.LiminaryCharacterization20261113.Helpers.ScalarC0OnePoint
public import Mathlib.Topology.ContinuousMap.Ideals
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Actual scalar characters are point evaluations

The native compact continuous-function character theorem applies to the
actual unitized C0 algebra through its proved concrete OnePoint equivalence.
A nonzero original character cannot correspond to infinity. No spectrum or
evaluation-exhaustion assertion is assumed.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113.Helpers.ScalarC0

open Set Topology
open scoped ZeroAtInfty

universe u

/-- [Every unital complex star-algebra character χ on the continuous complex functions
on a compact Hausdorff space Y is evaluation at some point y of Y, with the same y
working for every function](goal). -/
theorem compact_character_evaluation (Y : Type u) [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (χ : C(Y, ℂ) →⋆ₐ[ℂ] ℂ) :
    ∃ y : Y, ∀ f : C(Y, ℂ), χ f = f y := by
  let L : C(Y, ℂ) →L[ℂ] ℂ := { χ.toLinearMap with cont := map_continuous χ }
  let φ : WeakDual.characterSpace ℂ C(Y, ℂ) := ⟨StrongDual.toWeakDual L, by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    exact ⟨map_one χ, map_mul χ⟩⟩
  obtain ⟨y, hy⟩ := (WeakDual.CharacterSpace.homeoEval Y ℂ).surjective φ
  refine ⟨y, fun f ↦ ?_⟩
  have hf := congrArg (fun ψ : WeakDual.characterSpace ℂ C(Y, ℂ) ↦ ψ f) hy
  exact hf.symm

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

/-- If [the complex star-algebra character χ on continuous functions vanishing at infinity
is nonzero](hyp:hχ), then [there is a point x of the original space such that χ sends
every function to its value at x](goal). -/
theorem nonzero_character_evaluation (χ : C₀(X, ℂ) →⋆ₙₐ[ℂ] ℂ) (hχ : χ ≠ 0) :
    ∃ x : X, ∀ f : C₀(X, ℂ), χ f = f x := by
  let χu : Unitization ℂ C₀(X, ℂ) →⋆ₐ[ℂ] ℂ := Unitization.starLift χ
  let ψ : C(OnePoint X, ℂ) →⋆ₐ[ℂ] ℂ := χu.comp unitizationEquiv.symm.toStarAlgHom
  obtain ⟨p, hp⟩ := compact_character_evaluation (OnePoint X) ψ
  have hrestrict (f : C₀(X, ℂ)) : χ f = zeroExtension f p := by
    have he := hp (zeroExtension f)
    change χu (unitizationEquiv.symm (zeroExtension f)) = _ at he
    rw [unitizationEquiv_symm_zeroExtension] at he
    change (0 : ℂ) + χ f = zeroExtension f p at he
    simpa only [zero_add] using he
  induction p using OnePoint.rec with
  | infty =>
    exfalso
    apply hχ
    ext f
    exact hrestrict f
  | coe x => exact ⟨x, hrestrict⟩

end Papers.LiminaryCharacterization20261113.Helpers.ScalarC0
