module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Papers.LiminaryCharacterization20261113.Helpers.Spectra
public import Toolkit.Foundations.Algebra.SimpleRings
/-!
# Full operator images of finite-dimensional irreducible representations

Schur's lemma and Jacobson density give the full unitized image. The original nonunital
image is a nonzero two-sided ideal in the simple finite matrix algebra, so it too is full.
-/
public section

universe u

namespace Papers.LiminaryCharacterization20261113
/-- On a finite-dimensional complex vector space with a compatible simple action
of a complex algebra, [every complex linear operator is the action of some element
of that algebra](goal). -/
-- @node: finiteDimensional_simple_action_surjective
lemma finiteDimensional_simple_action_surjective
    {R V : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V]
    [Module R V] [IsScalarTower ℂ R V] [IsSimpleModule R V]
    [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) :
    ∃ r : R, ∀ x : V, r • x = T x := by
  classical
  have hscalar := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed
    (A := R) (V := V) ℂ).2
  let F : Module.End (Module.End R V) V :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := by
        intro c x
        obtain ⟨z, rfl⟩ := hscalar c
        change T (z • x) = z • T x
        exact T.map_smul z x }
  have : Module.Finite (Module.End R V) V :=
    Module.Finite.of_restrictScalars_finite ℂ (Module.End R V) V
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := R) (M := V) F
  exact ⟨r, fun x ↦ congrArg (fun f : Module.End (Module.End R V) V ↦ f x) hr⟩

/-- For a finite-dimensional irreducible Hilbert representation of a C*-algebra,
[every complex linear operator is a scalar multiple of the identity plus the
operator representing some algebra element](goal). -/
-- @node: finiteDimensional_representation_unitized_image
lemma finiteDimensional_representation_unitized_image
    {A : Type*} [NonUnitalCStarAlgebra A] (π : Helpers.HilbertRepresentation A)
    [FiniteDimensional ℂ π.H] (T : π.H →ₗ[ℂ] π.H) :
    ∃ (c : ℂ) (a : A), c • (1 : Module.End ℂ π.H) + (π.ρ a).toLinearMap = T := by
  classical
  let f : A →ₙₐ[ℂ] Module.End ℂ π.H :=
    { toFun := fun a ↦ (π.ρ a).toLinearMap
      map_zero' := by ext x; simp
      map_add' := by intros; ext x; simp
      map_mul' := by intros; ext x; simp
      map_smul' := by intros; ext x; simp }
  let φ : Unitization ℂ A →ₐ[ℂ] Module.End ℂ π.H := f.toAlgHom
  let : Module (Unitization ℂ A) π.H := Module.compHom π.H φ.toRingHom
  have : IsScalarTower ℂ (Unitization ℂ A) π.H :=
    IsScalarTower.of_algebraMap_smul fun c x ↦ by
      change φ (algebraMap ℂ (Unitization ℂ A) c) x = c • x
      rw [φ.commutes]
      rfl
  have : IsSimpleModule (Unitization ℂ A) π.H := by
    have : Nontrivial π.H := π.nontrivial
    refine { eq_bot_or_eq_top := ?_ }
    intro W
    let W' := W.restrictScalars ℂ
    obtain h | h := π.irreducible W' (Submodule.closed_of_finiteDimensional W') (by
      intro a x hx
      have hm := W.smul_mem (Unitization.inr a) hx
      change (algebraMap ℂ (Module.End ℂ π.H) 0 + f a) x ∈ W at hm
      simpa [f, W'] using hm)
    · left
      ext x
      exact SetLike.ext_iff.mp h x
    · right
      ext x
      exact SetLike.ext_iff.mp h x
  obtain ⟨r, hr⟩ := finiteDimensional_simple_action_surjective
    (R := Unitization ℂ A) T
  refine ⟨r.fst, r.snd, ?_⟩
  ext x
  exact hr x

/-- If a complex algebra homomorphism into a simple ring satisfies
[every target element is a scalar multiple of the identity plus an image element](hyp:hfull)
and [some algebra element has nonzero image](hyp:hne), then
[the homomorphism maps onto the entire target ring](goal). -/
-- @node: nonUnital_surjective_of_unitized_image
lemma nonUnital_surjective_of_unitized_image
    {A E : Type*} [NonUnitalCStarAlgebra A] [Ring E] [Algebra ℂ E] [IsSimpleRing E]
    (f : A →ₙₐ[ℂ] E) (hfull : ∀ T : E, ∃ (c : ℂ) (a : A), c • (1 : E) + f a = T)
    (hne : ∃ a : A, f a ≠ 0) : Function.Surjective f := by
  classical
  let J : TwoSidedIdeal E := TwoSidedIdeal.mk' (Set.range f)
    ⟨0, map_zero f⟩
    (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add f a b⟩)
    (by rintro _ ⟨a, rfl⟩; exact ⟨-a, map_neg f a⟩)
    (by
      rintro T _ ⟨b, rfl⟩
      obtain ⟨c, a, rfl⟩ := hfull T
      refine ⟨c • b + a * b, ?_⟩
      simp [add_mul, Algebra.smul_mul_assoc])
    (by
      rintro _ T ⟨b, rfl⟩
      obtain ⟨c, a, rfl⟩ := hfull T
      refine ⟨c • b + b * a, ?_⟩
      simp [mul_add, Algebra.mul_smul_comm])
  obtain ⟨a, ha⟩ := hne
  have haJ : f a ∈ J := by
    change ∃ b, f b = f a - 0
    exact ⟨a, by simp⟩
  have h1 : (1 : E) ∈ J := IsSimpleRing.one_mem_of_ne_zero_mem J ha haJ
  intro T
  have hT : T ∈ J := by
    simpa using J.mul_mem_left T 1 h1
  change ∃ a, f a = T - 0 at hT
  simpa only [sub_zero] using hT

/-- For a finite-dimensional irreducible Hilbert representation of a C*-algebra,
[every continuous complex linear operator on the representation space is the
image of an algebra element](goal). -/
-- @node: finiteDimensional_representation_surjective
lemma finiteDimensional_representation_surjective
    {A : Type*} [NonUnitalCStarAlgebra A] (π : Helpers.HilbertRepresentation A)
    [FiniteDimensional ℂ π.H] : Function.Surjective π.ρ := by
  classical
  have : Nontrivial π.H := π.nontrivial
  have : IsSimpleRing (Module.End ℂ π.H) := Toolkit.Foundations.Algebra.Module.End.isSimpleRing_of_finiteDimensional
  let f : A →ₙₐ[ℂ] Module.End ℂ π.H :=
    { toFun := fun a ↦ (π.ρ a).toLinearMap
      map_zero' := by ext x; simp
      map_add' := by intros; ext x; simp
      map_mul' := by intros; ext x; simp
      map_smul' := by intros; ext x; simp }
  have hne : ∃ a : A, f a ≠ 0 := by
    by_contra h
    push Not at h
    have hall : ∀ a : A, π.ρ a = 0 := by
      intro a
      ext x
      exact congrArg (fun T : Module.End ℂ π.H ↦ T x) (h a)
    have hspan : Submodule.span ℂ (Set.range fun p : A × π.H ↦ π.ρ p.1 p.2) = ⊥ := by
      apply le_antisymm _ bot_le
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨a, x⟩, rfl⟩
      simp [hall]
    have hnd := π.nondegenerate
    rw [hspan, (Submodule.closed_of_finiteDimensional
      (⊥ : Submodule ℂ π.H)).submodule_topologicalClosure_eq] at hnd
    exact bot_ne_top hnd
  intro T
  obtain ⟨a, ha⟩ := nonUnital_surjective_of_unitized_image f
    (finiteDimensional_representation_unitized_image π) hne T.toLinearMap
  refine ⟨a, ?_⟩
  ext x
  exact congrArg (fun S : Module.End ℂ π.H ↦ S x) ha

/-- If [every irreducible representation of A has finite dimension](hyp:hA), then
[A is type I: every compact operator on each irreducible representation space is
the image of an element of A](goal). -/
-- @node: isTypeI_of_finiteWeight
lemma isTypeI_of_finiteWeight {A : Type u} [NonUnitalCStarAlgebra A]
    (hA : FiniteWeight (dimensionWeight A)) : IsTypeI A := by
  intro π T _
  have hfin : FiniteDimensional ℂ π.H := by
    by_contra h
    have ht := hA (Quotient.mk _ π)
    change Helpers.hilbertDimension π.H ≠ ⊤ at ht
    exact ht (by simp [Helpers.hilbertDimension, h])
  exact finiteDimensional_representation_surjective π T

end Papers.LiminaryCharacterization20261113



