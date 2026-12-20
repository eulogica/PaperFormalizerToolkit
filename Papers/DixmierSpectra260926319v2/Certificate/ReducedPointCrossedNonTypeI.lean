module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedPureState
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedSimplicity
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Compact operators and the simple regular point product

A unital representation on an infinite-dimensional Hilbert space pulls
compact operators back to a proper closed two-sided ideal. On a simple
algebra the ideal is zero. A rank-one operator in a regular point
representation then contradicts Type I compact containment.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed
open scoped CStarAlgebra ENNReal InnerProductSpace

/-- A simple algebra has no nonzero compact image under a unital
representation on an infinite-dimensional Hilbert space. -/
theorem eq_zero_of_isCompactOperator_of_simple
    {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hSimple : IsTopologicallySimpleCStarAlgebra A)
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hUnit : ρ 1 = 1) (hInf : ¬ FiniteDimensional ℂ H)
    {a : A} (hCompact : IsCompactOperator (ρ a)) : a = 0 := by
  let S := {x : A | IsCompactOperator (ρ x)}
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk' S
    (by
      change IsCompactOperator (ρ 0)
      rw [map_zero]
      exact isCompactOperator_zero)
    (by
      intro x y hx hy
      change IsCompactOperator (ρ x) at hx
      change IsCompactOperator (ρ y) at hy
      change IsCompactOperator (ρ (x + y))
      rw [map_add]
      exact hx.add hy)
    (by
      intro x hx
      change IsCompactOperator (ρ x) at hx
      change IsCompactOperator (ρ (-x))
      rw [map_neg]
      exact hx.neg)
    (by
      intro x y hy
      change IsCompactOperator (ρ y) at hy
      change IsCompactOperator (ρ (x * y))
      rw [map_mul]
      exact hy.clm_comp (ρ x))
    (by
      intro x y hx
      change IsCompactOperator (ρ x) at hx
      change IsCompactOperator (ρ (x * y))
      rw [map_mul]
      exact hx.comp_clm (ρ y))
  have hI (x : A) : x ∈ I ↔ IsCompactOperator (ρ x) :=
    TwoSidedIdeal.mem_mk' S _ _ _ _ _ x
  have hIS : (I : Set A) = ρ ⁻¹' {T : H →L[ℂ] H | IsCompactOperator T} :=
    Set.ext hI
  have hClosed : IsClosed (I : Set A) := by
    rw [hIS]
    exact isClosed_setOfPred_isCompactOperator.preimage (map_continuous ρ)
  rcases hSimple.2 I hClosed with hBot | hTop
  · have ha := (hI a).mpr hCompact
    rw [hBot, TwoSidedIdeal.mem_bot] at ha
    exact ha
  · exfalso
    have hOne : (1 : A) ∈ I := by
      rw [hTop]
      exact TwoSidedIdeal.mem_top A
    have hh := (hI 1).mp hOne
    rw [hUnit] at hh
    exact hInf (FiniteDimensional.of_isCompactOperator_id hh)

/-- Irreducible representations of a unital C*-algebra preserve the unit. -/
theorem irreducibleRepresentation_map_one {A : Type*} [CStarAlgebra A]
    (π : IrreducibleRepresentation A) : π.val.hom 1 = 1 := by
  let E : π.val.H →L[ℂ] π.val.H := π.val.hom 1
  let F : π.val.H →L[ℂ] π.val.H := E - 1
  let V : ClosedSubmodule ℂ π.val.H := ⟨F.ker, F.isClosed_ker⟩
  have hImage (a : A) (v : π.val.H) : π.val.hom a v ∈ V := by
    have hMul : E * π.val.hom a = π.val.hom a := by
      change π.val.hom 1 * π.val.hom a = π.val.hom a
      rw [← map_mul, one_mul]
    have hEval : E (π.val.hom a v) = π.val.hom a v :=
      congrArg (fun T : π.val.H →L[ℂ] π.val.H => T v) hMul
    change E (π.val.hom a v) - π.val.hom a v = 0
    exact sub_eq_zero.mpr hEval
  rcases π.property.2 V (fun a v _ => hImage a v) with hBot | hTop
  · obtain ⟨a, ha⟩ := π.property.1
    exfalso
    apply ha
    apply ContinuousLinearMap.ext
    intro v
    have hv := hImage a v
    rw [hBot, ClosedSubmodule.mem_bot] at hv
    exact hv
  · apply ContinuousLinearMap.ext
    intro v
    have hv : v ∈ V := by simp [hTop]
    change E v - v = 0 at hv
    exact sub_eq_zero.mp hv

/-- A simple infinite-dimensional unital C*-algebra is antiliminary:
every compact operator in an irreducible image is zero. -/
theorem eq_zero_of_irreducibleRepresentation_compact_of_simple
    {A : Type*} [CStarAlgebra A] (hSimple : IsTopologicallySimpleCStarAlgebra A)
    (hInf : ¬ FiniteDimensional ℂ A) (π : IrreducibleRepresentation A)
    {a : A} (ha : IsCompactOperator (π.val.hom a)) : a = 0 := by
  have hKernel : π.val.kernel = ⊥ :=
    (hSimple.2 π.val.kernel π.val.isClosed_kernel).resolve_right π.kernel_ne_top
  have hInjective : Function.Injective π.val.hom := by
    intro b c hbc
    have hDiff : b - c ∈ π.val.kernel :=
      (π.val.mem_kernel_iff (b - c)).mpr (by rw [map_sub, hbc, sub_self])
    rw [hKernel, TwoSidedIdeal.mem_bot] at hDiff
    exact sub_eq_zero.mp hDiff
  have hSpace : ¬ FiniteDimensional ℂ π.val.H := by
    intro hFinite
    letI : FiniteDimensional ℂ π.val.H := hFinite
    letI : FiniteDimensional ℂ (π.val.H →L[ℂ] π.val.H) :=
      ContinuousLinearMap.finiteDimensional
    exact hInf <| FiniteDimensional.of_injective
      (π.val.hom : A →ₗ[ℂ] (π.val.H →L[ℂ] π.val.H)) hInjective
  exact eq_zero_of_isCompactOperator_of_simple hSimple π.val.hom
    (irreducibleRepresentation_map_one π) hSpace ha

private theorem crossedPointSingle_orthonormal (Γ : Type*) [DecidableEq Γ] :
    Orthonormal ℂ (fun g : Γ => (lp.single 2 g (1 : ℂ) : CrossedPointL2 Γ)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left]
  by_cases h : i = j
  · subst j
    simp
  · simp [lp.single_apply_ne, h, Ne.symm h]

private theorem not_finiteDimensional_crossedPointL2
    (Γ : Type*) [Infinite Γ] : ¬ FiniteDimensional ℂ (CrossedPointL2 Γ) := by
  classical
  intro h
  letI : FiniteDimensional ℂ (CrossedPointL2 Γ) := h
  exact (not_lt_of_ge (Cardinal.aleph0_le_mk Γ))
    (crossedPointSingle_orthonormal Γ).linearIndependent.lt_aleph0_of_finiteDimensional

/-- The group unitaries are linearly independent, as evaluation on the
identity-coordinate vector sends them to the regular orthonormal family. -/
theorem reducedPointCrossedProduct_not_finiteDimensional
    {Γ X : Type*} [Group Γ] [Infinite Γ] [MulAction Γ X]
    [TopologicalSpace X] [CompactSpace X] (x : X) :
    ¬ FiniteDimensional ℂ (ReducedPointCrossedProduct Γ X) := by
  classical
  let δ : CrossedPointL2 Γ := lp.single 2 (1 : Γ) (1 : ℂ)
  let ρ := reducedPointCrossedRepresentation Γ X x
  let L : ReducedPointCrossedProduct Γ X →ₗ[ℂ] CrossedPointL2 Γ :=
    (ContinuousLinearMap.apply ℂ (CrossedPointL2 Γ) δ).toLinearMap.comp ρ.toAlgHom.toLinearMap
  have hEval : L ∘ reducedPointCrossedGenerator Γ X =
      (fun g : Γ => (lp.single 2 g (1 : ℂ) : CrossedPointL2 Γ)) := by
    funext g
    apply lp.ext
    funext t
    change reducedPointCrossedRepresentation Γ X x
      (reducedPointCrossedGenerator Γ X g) δ t = (lp.single 2 g (1 : ℂ) : CrossedPointL2 Γ) t
    rw [reducedPointCrossedRepresentation_generator]
    have hShift := congrArg (fun w : CrossedPointL2 Γ => w t)
      (regularPointLeftShift_apply_single g (1 : Γ) (1 : ℂ))
    simpa only [regularPointLeftShift_apply, mul_one, δ] using hShift
  have hLi : LinearIndependent ℂ (reducedPointCrossedGenerator Γ X) := by
    apply LinearIndependent.of_comp L
    rw [hEval]
    exact (crossedPointSingle_orthonormal Γ).linearIndependent
  intro h
  letI : FiniteDimensional ℂ (ReducedPointCrossedProduct Γ X) := h
  exact (not_lt_of_ge (Cardinal.aleph0_le_mk Γ)) hLi.lt_aleph0_of_finiteDimensional

universe u

/-- A simple regular point product of an infinite group with a free point
has a non-Type-I obstruction in that point representation. -/
theorem reducedPointCrossedProduct_not_isTypeI
    {Γ X : Type u} [Group Γ] [Infinite Γ] [DecidableEq Γ] [MulAction Γ X]
    [TopologicalSpace X] [CompactSpace X] [ContinuousConstSMul Γ X]
    [T1Space X] [NormalSpace X]
    (hSimple : IsTopologicallySimpleCStarAlgebra (ReducedPointCrossedProduct Γ X))
    (x : X) (hFree : ∀ g : Γ, g • x = x → g = 1) :
    ¬ IsTypeI (ReducedPointCrossedProduct Γ X) := by
  intro hTypeI
  let ρ := reducedPointCrossedRepresentation Γ X x
  let π : IrreducibleRepresentation (ReducedPointCrossedProduct Γ X) :=
    ⟨reducedPointCrossedHilbertRepresentation (Γ := Γ) x,
      reducedPointCrossedHilbertRepresentation_isIrreducible x hFree⟩
  let v : CrossedPointL2 Γ := lp.single 2 (1 : Γ) (1 : ℂ)
  have hv : v ≠ 0 := by
    intro hv
    have hi : v (1 : Γ) = 0 := congrArg (fun w : CrossedPointL2 Γ => w (1 : Γ)) hv
    have : (1 : ℂ) = 0 := (lp.single_apply_self (E := fun _ : Γ => ℂ) 2 (1 : Γ) 1).symm.trans hi
    exact one_ne_zero this
  let T := InnerProductSpace.rankOne ℂ v v
  have hT : IsCompactOperator T := by
    dsimp [T]
    rw [InnerProductSpace.rankOne_def']
    exact ((isCompactOperator_id (E := ℂ)).continuous_comp
      (ContinuousLinearMap.toSpanSingleton ℂ v).continuous).comp_clm (innerSL ℂ v)
  obtain ⟨a, ha⟩ := hTypeI π T hT
  change ρ a = T at ha
  have haC : IsCompactOperator (ρ a) := ha.symm ▸ hT
  have ha0 := eq_zero_of_isCompactOperator_of_simple hSimple ρ.toNonUnitalStarAlgHom
    (map_one ρ) (not_finiteDimensional_crossedPointL2 Γ) haC
  rw [ha0, map_zero] at ha
  exact (InnerProductSpace.rankOne_ne_zero (𝕜 := ℂ) hv hv) ha.symm

#print axioms eq_zero_of_irreducibleRepresentation_compact_of_simple
#print axioms reducedPointCrossedProduct_not_isTypeI

end Papers.DixmierSpectra260926319v2.Certificate
