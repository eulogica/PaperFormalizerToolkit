module
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# The actual scalar C0 unitization and continuous functions on OnePoint X

The maps retain literal values: a unitized element has value its scalar part
at infinity and scalar part plus its actual C0 function at every old point.
The converse subtracts the actual value at infinity, giving a genuine C0
residual function. Empty and compact original spaces are permitted.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113.Helpers.ScalarC0

open Set Topology Filter
open scoped ZeroAtInfty

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- For [a continuous complex function f vanishing at infinity](hyp:f) on
[the Hausdorff space X](hyp:X), its [zero extension](goal) is the continuous function
on the one-point compactification that agrees with f on X and is zero at infinity. -/
noncomputable def zeroExtension (f : C₀(X, ℂ)) : C(OnePoint X, ℂ) :=
  OnePoint.continuousMapMk f.toContinuousMap 0 (by
    rw [coclosedCompact_eq_cocompact]
    exact zero_at_infty f)

/-- [The zero extension of f has value zero at the added point at infinity](goal). -/
@[simp] theorem zeroExtension_infty (f : C₀(X, ℂ)) :
    zeroExtension f OnePoint.infty = 0 := rfl

/-- [The zero extension of f has value f at x at every original point x](goal). -/
@[simp] theorem zeroExtension_coe (f : C₀(X, ℂ)) (x : X) : zeroExtension f x = f x := rfl

/-- On [the Hausdorff space X](hyp:X), the [zero-extension homomorphism](goal) sends
each continuous complex function vanishing at infinity to its zero extension on the
one-point compactification, preserving addition, multiplication, complex scaling, and
complex conjugation. -/
noncomputable def zeroExtensionHom : C₀(X, ℂ) →⋆ₙₐ[ℂ] C(OnePoint X, ℂ) where
  toFun := zeroExtension
  map_zero' := by ext p; induction p using OnePoint.rec <;> simp
  map_add' f g := by ext p; induction p using OnePoint.rec <;> simp
  map_mul' f g := by ext p; induction p using OnePoint.rec <;> simp
  map_smul' c f := by ext p; induction p using OnePoint.rec <;> simp
  map_star' f := by ext p; induction p using OnePoint.rec <;> simp

/-- On [the Hausdorff space X](hyp:X), the [unitization homomorphism](goal) sends a
scalar-plus-function pair to the continuous function on the one-point compactification
obtained by adding the constant scalar to the function's zero extension. -/
noncomputable def unitizationHom :
    Unitization ℂ C₀(X, ℂ) →⋆ₐ[ℂ] C(OnePoint X, ℂ) :=
  Unitization.starLift zeroExtensionHom

/-- [The image of a under the unitization homomorphism has value equal to the scalar
part of a at infinity](goal). -/
@[simp] theorem unitizationHom_infty (a : Unitization ℂ C₀(X, ℂ)) :
    unitizationHom a OnePoint.infty = a.fst := by
  change algebraMap ℂ C(OnePoint X, ℂ) a.fst OnePoint.infty + zeroExtension a.snd OnePoint.infty = _
  simp

/-- [At an original point x, the image of a under the unitization homomorphism equals
the scalar part of a plus the value of its function part at x](goal). -/
@[simp] theorem unitizationHom_coe (a : Unitization ℂ C₀(X, ℂ)) (x : X) :
    unitizationHom a x = a.fst + a.snd x := by
  change algebraMap ℂ C(OnePoint X, ℂ) a.fst x + zeroExtension a.snd x = _
  simp

/-- [Including f in the unitization with scalar part zero and then applying the
unitization homomorphism gives the zero extension of f](goal). -/
theorem unitizationHom_inr (f : C₀(X, ℂ)) :
    unitizationHom (Unitization.inr f) = zeroExtension f := by
  ext p
  induction p using OnePoint.rec <;> simp

/-- For [a continuous complex function g on the one-point compactification](hyp:g) of
[the Hausdorff space X](hyp:X), the [residual function](goal) on X subtracts the value
of g at infinity from each original value and vanishes at infinity. -/
noncomputable def residual (g : C(OnePoint X, ℂ)) : C₀(X, ℂ) where
  toFun x := g x - g OnePoint.infty
  continuous_toFun := (g.continuous.comp OnePoint.continuous_coe).sub continuous_const
  zero_at_infty' := by
    have ht := (g.continuous.tendsto OnePoint.infty).comp (OnePoint.tendsto_coe_infty (X := X))
    rw [coclosedCompact_eq_cocompact] at ht
    simpa only [Function.comp_def, sub_self] using ht.sub_const (g OnePoint.infty)

/-- [The residual of g at an original point x equals g at x minus g at infinity](goal). -/
@[simp] theorem residual_apply (g : C(OnePoint X, ℂ)) (x : X) :
    residual g x = g x - g OnePoint.infty := rfl

/-- [The unitization homomorphism is injective: equal image functions have equal
scalar parts and equal original function parts](goal). -/
theorem unitizationHom_injective : Function.Injective (unitizationHom (X := X)) := by
  intro a b hab
  have hfst := congrArg (fun g : C(OnePoint X, ℂ) ↦ g OnePoint.infty) hab
  simp only [unitizationHom_infty] at hfst
  apply Unitization.ext hfst
  apply ZeroAtInftyContinuousMap.ext
  intro x
  have hx := congrArg (fun g : C(OnePoint X, ℂ) ↦ g x) hab
  simp only [unitizationHom_coe, hfst] at hx
  exact add_left_cancel hx

/-- [The unitization homomorphism is surjective: every continuous complex function on
the one-point compactification is the image of a scalar-plus-function pair](goal). -/
theorem unitizationHom_surjective : Function.Surjective (unitizationHom (X := X)) := by
  intro g
  refine ⟨Unitization.inl (g OnePoint.infty) + Unitization.inr (residual g), ?_⟩
  ext p
  induction p using OnePoint.rec with
  | infty => simp
  | coe x => simp

/-- For [the Hausdorff space X](hyp:X), the [unitization equivalence](goal) identifies
the unitized algebra of continuous complex functions vanishing at infinity with the
continuous complex functions on the one-point compactification, by adding the scalar
part to the zero extension of the function part. -/
noncomputable def unitizationEquiv :
    Unitization ℂ C₀(X, ℂ) ≃⋆ₐ[ℂ] C(OnePoint X, ℂ) :=
  StarAlgEquiv.ofBijective unitizationHom ⟨unitizationHom_injective, unitizationHom_surjective⟩

/-- [The inverse unitization equivalence sends the zero extension of f to the
scalar-plus-function pair with scalar part zero and function part f](goal). -/
theorem unitizationEquiv_symm_zeroExtension (f : C₀(X, ℂ)) :
    unitizationEquiv.symm (zeroExtension f) = Unitization.inr f := by
  calc
    unitizationEquiv.symm (zeroExtension f) =
        unitizationEquiv.symm (unitizationEquiv (Unitization.inr f)) :=
      congrArg (fun g ↦ unitizationEquiv.symm g) (unitizationHom_inr f).symm
    _ = Unitization.inr f := StarAlgEquiv.symm_apply_apply _ _

end Papers.LiminaryCharacterization20261113.Helpers.ScalarC0
