/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in External/TauCeti/LICENSE.
Adaptation and null-quotient factorization for PedersenFellMooreRanks, 2026.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Topology.Algebra.LinearMapCompletion

public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.Analysis.CStarAlgebra.Completion
public import Mathlib.Analysis.Seminorm
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Canonical completion in a nonunital C*-seminorm

The completion construction follows the full-seminorm completion in TauCeti commit
7550358f47732d3a41117cdb6dc90d7aae03dcad, CrossedProduct/Full.lean, lines 89-323.
It applies directly to an arbitrary nonunital complex star algebra, including the paper's
actual Haar L1 space once its source-backed operations and integrated maps are supplied.
-/

@[expose] public section

noncomputable section

namespace Papers.PedersenFellMooreRanks.CanonicalCStarCompletion

open UniformSpace

universe u v

variable (E : Type u) [NonUnitalRing E] [Module ℂ E] [StarRing E]
  [StarModule ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]

/-- The algebraic laws of a complex nonunital C*-seminorm. -/
structure Data where
  seminorm : Seminorm ℂ E
  mul_le : ∀ x y, seminorm (x * y) ≤ seminorm x * seminorm y
  star_eq : ∀ x, seminorm (star x) = seminorm x
  cstar : ∀ x, seminorm (star x * x) = seminorm x * seminorm x

variable {E}

/-- For [a complex C*-seminorm on the algebra](hyp:_p), the [underlying algebraic
copy](goal) has the same elements as the original algebra. -/
def WithSeminorm (_p : Data E) : Type u := E

namespace WithSeminorm

variable (p : Data E)

/-- For [a C*-seminorm on the algebra](hyp:p), its algebraic copy inherits the
[ring operations and laws, without a required multiplicative identity](goal). -/
instance : NonUnitalRing (WithSeminorm p) :=
  inferInstanceAs (NonUnitalRing E)
/-- For [a C*-seminorm on the algebra](hyp:p), its algebraic copy inherits the
[complex vector space structure](goal). -/
instance : Module ℂ (WithSeminorm p) :=
  inferInstanceAs (Module ℂ E)
/-- For [a C*-seminorm on the algebra](hyp:p), its algebraic copy inherits the
[involution that preserves addition and reverses multiplication](goal). -/
instance : StarRing (WithSeminorm p) :=
  inferInstanceAs (StarRing E)
/-- For [a C*-seminorm on the algebra](hyp:p), its algebraic copy has
[an involution that conjugates complex scalar coefficients](goal). -/
instance : StarModule ℂ (WithSeminorm p) :=
  inferInstanceAs (StarModule ℂ E)
/-- For [a C*-seminorm on the algebra](hyp:p), the inherited operations on its copy
satisfy [multiplying a scalar multiple of the left factor scales the product by that
same scalar](goal). -/
instance : IsScalarTower ℂ (WithSeminorm p) (WithSeminorm p) :=
  inferInstanceAs (IsScalarTower ℂ E E)
/-- For [a C*-seminorm on the algebra](hyp:p), the inherited operations on its copy
satisfy [multiplying by a scalar multiple of the right factor scales the product by that
same scalar](goal). -/
instance : SMulCommClass ℂ (WithSeminorm p) (WithSeminorm p) :=
  inferInstanceAs (SMulCommClass ℂ E E)

/-- For [a C*-seminorm on the algebra](hyp:p), its algebraic copy receives the
[additive group structure with distance given by the seminorm of the difference](goal). -/
instance : SeminormedAddCommGroup (WithSeminorm p) :=
  @AddGroupSeminorm.toSeminormedAddCommGroup (WithSeminorm p) _
    p.seminorm.toAddGroupSeminorm

omit [StarModule ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
/-- For a C*-seminorm on the algebra and [an element of its algebraic copy](hyp:x),
[the element's norm in the copy equals its original seminorm](goal). -/
@[simp] theorem norm_eq (x : WithSeminorm p) : ‖x‖ = p.seminorm x := rfl

/-- For [a C*-seminorm on the algebra](hyp:p), its algebraic copy is a
[complex seminormed vector space whose norm scales by the absolute value of a scalar](goal). -/
instance : NormedSpace ℂ (WithSeminorm p) where
  norm_smul_le c x := (map_smul_eq_mul p.seminorm c x).le

/-- For [a C*-seminorm on the algebra](hyp:p), its algebraic copy has
[uniformly continuous multiplication by every fixed complex scalar](goal). -/
instance : UniformContinuousConstSMul ℂ (WithSeminorm p) :=
  uniformContinuousConstSMul_of_continuousConstSMul _ _

/-- For [a C*-seminorm on the algebra](hyp:p), its algebraic copy is a
[seminormed ring without a required identity, with the norm of a product bounded by
the product of the norms](goal). -/
instance : NonUnitalSeminormedRing (WithSeminorm p) where
  __ : SeminormedAddCommGroup (WithSeminorm p) := inferInstance
  __ : NonUnitalRing (WithSeminorm p) := inferInstance
  norm_mul_le x y := p.mul_le x y

/-- For [a C*-seminorm on the algebra](hyp:p), its algebraic copy has
[a norm-preserving involution](goal). -/
instance : NormedStarGroup (WithSeminorm p) where
  norm_star_le x := (p.star_eq x).le

end WithSeminorm

variable (p : Data E)

/-- For [a C*-seminorm on the algebra](hyp:p), the [completed algebra](goal) is its
completion in the seminorm distance, identifying elements whose difference has seminorm zero. -/
def Carrier : Type u := Completion (WithSeminorm p)

/-- For [a C*-seminorm on the algebra](hyp:p), completing its algebraic copy gives
[a complex C*-algebra without a required multiplicative identity](goal). -/
instance : NonUnitalCStarAlgebra (Completion (WithSeminorm p)) where
  toCStarRing := Completion.cstarRing fun x ↦ (p.cstar x).ge

/-- For [a C*-seminorm on the algebra](hyp:p), the designated completed algebra carries
[the structure of a complex C*-algebra without a required multiplicative identity](goal). -/
instance : NonUnitalCStarAlgebra (Carrier p) :=
  inferInstanceAs (NonUnitalCStarAlgebra (Completion (WithSeminorm p)))

/-- For [a C*-seminorm on the algebra](hyp:p), the [canonical map into its completion](goal)
sends each element to its completion class and preserves addition, complex scalar multiplication,
multiplication, and involution. -/
def of : E →⋆ₙₐ[ℂ] Carrier p where
  toFun x := ((show WithSeminorm p from x) : Completion (WithSeminorm p))
  map_zero' := Completion.coe_zero (α := WithSeminorm p)
  map_add' := Completion.coe_add (α := WithSeminorm p)
  map_smul' := Completion.coe_smul (M := ℂ) (X := WithSeminorm p)
  map_mul' := Completion.coe_mul' (α := WithSeminorm p)
  map_star' := Completion.coe_star (α := WithSeminorm p)

/-- For a C*-seminorm on the algebra and [an element of the algebra](hyp:x),
[the norm of its canonical image in the completion equals its seminorm](goal). -/
@[simp] theorem norm_of (x : E) : ‖of p x‖ = p.seminorm x :=
  Completion.norm_coe (E := WithSeminorm p) x

/-- For a C*-seminorm on the algebra, [the canonical images of the original
elements are dense in the completed algebra](goal). -/
theorem denseRange_of : DenseRange (of p) :=
  Completion.denseRange_coe (α := WithSeminorm p)

/-- For [a C*-seminorm on the algebra](hyp:p), the [null subspace](goal) is the complex
linear subspace of elements mapped to zero by the canonical completion map. -/
def nullSubmodule : Submodule ℂ E := LinearMap.ker (of p : E →ₗ[ℂ] Carrier p)

/-- For a C*-seminorm on the algebra and [an element of the algebra](hyp:x),
[membership in the null subspace is equivalent to having seminorm zero](goal). -/
@[simp] theorem mem_nullSubmodule (x : E) :
    x ∈ nullSubmodule p ↔ p.seminorm x = 0 := by
  change of p x = 0 ↔ _
  rw [← norm_eq_zero, norm_of]

/-- For [a C*-seminorm on the algebra](hyp:p), the [linear map from the quotient by its
null subspace into the completion](goal) sends each equivalence class to the canonical
completion image of any representative. -/
def quotientMap : (E ⧸ nullSubmodule p) →ₗ[ℂ] Carrier p :=
  (nullSubmodule p).liftQ (of p : E →ₗ[ℂ] Carrier p) le_rfl

/-- For a C*-seminorm on the algebra and [an element of the algebra](hyp:x),
[mapping its null-subspace quotient class into the completion gives its canonical
completion image](goal). -/
@[simp] theorem quotientMap_mk (x : E) :
    quotientMap p (Submodule.mkQ (nullSubmodule p) x) = of p x := rfl

/-- For a C*-seminorm on the algebra, [the map from the quotient by the null
subspace has dense range in the completion](goal). -/
theorem denseRange_quotientMap : DenseRange (quotientMap p) := by
  apply (denseRange_of p).mono
  rintro _ ⟨x, rfl⟩
  exact ⟨Submodule.mkQ (nullSubmodule p) x, rfl⟩

open scoped CStarAlgebra

variable {E : Type u} [NonUnitalRing E] [Module ℂ E] [StarRing E]
  [StarModule ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
  (p : Data E) {D : Type v} [NonUnitalCStarAlgebra D]
  (ρ : E →⋆ₙₐ[ℂ] D) (hρ : ∀ x, ‖ρ x‖ ≤ p.seminorm x)

/-- Given [a C*-seminorm on the source algebra](hyp:p) and [a complex linear,
multiplication- and involution-preserving map into a C*-algebra](hyp:ρ) such that
[the norm of every image is at most the source seminorm](hyp:hρ), the
[associated continuous complex linear map](goal) has the same values on the source
equipped with that seminorm. -/
def boundedCLM : WithSeminorm p →L[ℂ] D :=
  ({ toFun := fun x ↦ ρ (show E from x)
     map_add' := map_add ρ
     map_smul' := map_smul ρ } : WithSeminorm p →ₗ[ℂ] D).mkContinuous 1 fun x ↦ by
      change ‖ρ (show E from x)‖ ≤ 1 * p.seminorm x
      simpa only [one_mul] using hρ x

/-- Given a C*-seminorm on the source, a complex linear,
multiplication- and involution-preserving map into a C*-algebra satisfying
the bound by the source seminorm, and [an element of the source algebra](hyp:x),
[extending the associated continuous linear map to the completion and evaluating at
the element's canonical image recovers its original image](goal). -/
theorem boundedCLM_coe (x : E) :
    (boundedCLM p ρ hρ).fromCompletion (of p x) = ρ x :=
  ContinuousLinearMap.fromCompletion_apply_coe (boundedCLM p ρ hρ)
    (show WithSeminorm p from x)

/-- Given [a C*-seminorm on the source algebra](hyp:p) and [a complex linear,
multiplication- and involution-preserving map into a C*-algebra](hyp:ρ) such that
[every image norm is bounded by the source seminorm](hyp:hρ), the
[extension to the completed source algebra](goal) is the continuous extension of that map
and preserves the same algebraic operations.

Adapted from TauCeti CrossedProduct/Full.lean, exact commit7550358f, lines356–406. -/
def lift : Carrier p →⋆ₙₐ[ℂ] D where
  toFun := (boundedCLM p ρ hρ).fromCompletion
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' x y := by
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a b =>
      change (boundedCLM p ρ hρ).fromCompletion
        ((a : Completion (WithSeminorm p)) * (b : Completion (WithSeminorm p))) = _
      rw [← Completion.coe_mul',
        ContinuousLinearMap.fromCompletion_apply_coe,
        ContinuousLinearMap.fromCompletion_apply_coe,
        ContinuousLinearMap.fromCompletion_apply_coe]
      exact map_mul ρ a b
  map_star' x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a =>
      change (boundedCLM p ρ hρ).fromCompletion
        (star (a : Completion (WithSeminorm p))) = _
      rw [← Completion.coe_star,
        ContinuousLinearMap.fromCompletion_apply_coe,
        ContinuousLinearMap.fromCompletion_apply_coe]
      exact map_star ρ a

/-- Given a C*-seminorm on the source, a complex linear,
multiplication- and involution-preserving map into a C*-algebra with
image norms bounded by the source seminorm, and [a source element](hyp:x),
[the extended map at its canonical completion image equals its original image](goal). -/
@[simp] theorem lift_of (x : E) : lift p ρ hρ (of p x) = ρ x :=
  boundedCLM_coe p ρ hρ x

/-- Given a C*-seminorm on the source, a complex linear,
multiplication- and involution-preserving map into a C*-algebra with
image norms bounded by the source seminorm, and [another complex linear,
multiplication- and involution-preserving map from the completion to the same target](hyp:Ψ),
if [the latter map agrees with the original map on every canonical source image](hyp:hΨ),
then [it equals the constructed extension on the entire completion](goal). -/
theorem lift_unique (Ψ : Carrier p →⋆ₙₐ[ℂ] D)
    (hΨ : ∀ x, Ψ (of p x) = ρ x) : Ψ = lift p ρ hρ := by
  apply DFunLike.ext'
  exact (denseRange_of p).equalizer (map_continuous Ψ)
    (map_continuous (lift p ρ hρ)) (funext fun x ↦ by
    exact (hΨ x).trans (lift_of p ρ hρ x).symm)


end Papers.PedersenFellMooreRanks.CanonicalCStarCompletion

