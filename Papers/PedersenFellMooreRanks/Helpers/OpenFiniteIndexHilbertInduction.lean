module

public import Papers.PedersenFellMooreRanks.Helpers.FiniteCountingHilbert
public import Papers.PedersenFellMooreRanks.Helpers.FiniteIndexFrobenius
public import Papers.PedersenFellMooreRanks.Helpers.UnitaryIntertwiners
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Hilbert induction from an arbitrary open finite-index subgroup

The carrier is the finite Hilbert sum over RIGHT cosets H\G. A vector reconstructs the
continuous covariant function f(h*x)=sigma(h)f(x); the group acts by (R(g)f)(x)=f(x*g).
These are Moore (1962), printed page 360, conventions. Evaluation on chosen right-coset
representatives gives an explicit continuous linear equivalence with the actual Mathlib
continuous-coinduction carrier, in its original compact-open topology. Its action is proved
unitary and strongly continuous, without assuming the coinduced action strongly continuous.

For a finite-dimensional inducing representation, continuous Hom spaces are identified with
bounded Hilbert intertwiners. For a finite-dimensional target the checked unitary adjoint
reverses their orientation, giving the multiplicity used by Archbold--Kaniuth Theorem 2.1.
The inducing finite-dimensionality follows from an isometric embedding into a Moore-group
irreducible when this helper is applied to the FC subgroup.

The quotient is discrete when H is open. Actual counting-measure and normalized-measure L2
isometries, invariant quotient measures, and operator formulas are supplied. Inversion turns
our conventions into right covariance by sigma(h^-1) and left translation by g^-1. This is
independent of the semidirect-product models. All bridges here are locally proved; the
published Archbold--Kaniuth multiplicity theorem remains a separate precise source input.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
universe u
namespace Papers.PedersenFellMooreRanks
open scoped ContRepresentation InnerProductSpace
open Set
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G)

/-- For [a subgroup H](hyp:H), the [space of right cosets of H](goal) identifies group
elements that differ by left multiplication by an element of H. -/
abbrev openInductionRightCosets := Quotient (QuotientGroup.rightRel H)

/-- For [a subgroup H](hyp:H), [its space of right cosets is nonempty](goal), since it
contains the coset of the identity. -/
instance openInductionRightCosetsNonempty : Nonempty (openInductionRightCosets H) :=
  ⟨Quotient.mk _ 1⟩

/-- For [a subgroup H](hyp:H) of finite index, [its right cosets form a finite type](goal). -/
noncomputable instance openInductionRightCosetsFintype [H.FiniteIndex] :
    Fintype (openInductionRightCosets H) := by
  let := H.fintypeQuotientOfFiniteIndex
  exact Fintype.ofEquiv (G ⧸ H) (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm

/-- For [a subgroup H](hyp:H) and [a group element g](hyp:g), the [subgroup
coefficient of g](goal) is g times the inverse of the chosen representative of its right coset. -/
noncomputable def openInductionCoefficient (g : G) : H :=
  ⟨g * (Quotient.mk (QuotientGroup.rightRel H) g).out⁻¹,
    QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq
      (Quotient.mk (QuotientGroup.rightRel H) g)))⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- For a subgroup H, [an element h of H](hyp:h), and [a group element g](hyp:g),
[left multiplication of g by h leaves its right coset unchanged](goal). -/
lemma openInduction_coset_mul_left (h : H) (g : G) :
    Quotient.mk (QuotientGroup.rightRel H) (h.1 * g) =
      Quotient.mk (QuotientGroup.rightRel H) g := by
  apply Quotient.sound
  exact ⟨h, rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- For a subgroup H, [an element h of H](hyp:h), and [a group element g](hyp:g),
[the coefficient of h times g is h times the coefficient of g](goal). -/
lemma openInductionCoefficient_mul (h : H) (g : G) :
    openInductionCoefficient H (h.1 * g) = h * openInductionCoefficient H g := by
  apply Subtype.ext
  change (h.1 * g) * (Quotient.mk (QuotientGroup.rightRel H) (h.1 * g)).out⁻¹ = _
  rw [openInduction_coset_mul_left]
  exact mul_assoc _ _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- For a subgroup H and [a right coset q](hyp:q), [the coefficient of the
chosen representative of q is the identity element of H](goal). -/
lemma openInductionCoefficient_out (q : openInductionRightCosets H) :
    openInductionCoefficient H q.out = 1 := by
  apply Subtype.ext
  change q.out * (Quotient.mk (QuotientGroup.rightRel H) q.out).out⁻¹ = 1
  rw [Quotient.out_eq]
  exact mul_inv_cancel _

/-- For [a subgroup H](hyp:H) of finite index and [a unitary representation σ of H](hyp:σ),
the [induced Hilbert space](goal) is the space of vectors indexed by right cosets, with one
copy of the representation space of σ per coset and the sum-of-squares norm. -/
abbrev openFiniteIndexHilbertSpace [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) :=
  PiLp 2 (fun _ : openInductionRightCosets H ↦ σ.H)

/-- For [a subgroup H](hyp:H) of finite index [that is open](hyp:hOpen) and [a unitary
representation σ of H](hyp:σ), [evaluation at the chosen right-coset representatives is a
complex linear equivalence from continuous covariant functions to the induced Hilbert
space](goal). Its inverse reconstructs each function using the subgroup coefficients and σ. -/
noncomputable def openInductionCoordinateEquiv (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) :
    (unitaryToCont σ).coindV (openSubgroupContinuousInclusion H) ≃ₗ[ℂ]
      openFiniteIndexHilbertSpace H σ where
  toFun f := WithLp.toLp 2 (fun q ↦ f.1 q.out)
  invFun v := ⟨⟨fun g ↦ σ.op (openInductionCoefficient H g)
      (v (Quotient.mk (QuotientGroup.rightRel H) g)),
    continuous_of_open_subgroup_covariance H hOpen σ _ (by
      intro h g
      rw [openInductionCoefficient_mul, openInduction_coset_mul_left, σ.map_mul]
      rfl)⟩, by
        intro h g
        change σ.op (openInductionCoefficient H (h.1*g))
          (v (Quotient.mk (QuotientGroup.rightRel H) (h.1*g))) = _
        rw [openInductionCoefficient_mul, openInduction_coset_mul_left, σ.map_mul]
        rfl⟩
  left_inv f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    have hc := f.2 (openInductionCoefficient H g)
      (Quotient.mk (QuotientGroup.rightRel H) g).out
    have heq : (openInductionCoefficient H g).1 *
        (Quotient.mk (QuotientGroup.rightRel H) g).out = g := by
      exact inv_mul_cancel_right g _
    change σ.op (openInductionCoefficient H g)
      (f.1 (Quotient.mk (QuotientGroup.rightRel H) g).out) = f.1 g
    exact hc.symm.trans (congrArg f.1 heq)
  right_inv v := by
    apply (WithLp.equiv 2 _).injective
    funext q
    change σ.op (openInductionCoefficient H q.out)
      (v (Quotient.mk (QuotientGroup.rightRel H) q.out)) = v q
    rw [openInductionCoefficient_out, Quotient.out_eq, σ.map_one]
    rfl
  map_add' f g := rfl
  map_smul' c f := rfl

/-- For a subgroup H of finite index [that is open](hyp:hOpen) and [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, [the space of continuous
covariant functions defining coinduction is finite-dimensional over the complex numbers](goal). -/
lemma openInduction_coind_finiteDimensional (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H] :
    FiniteDimensional ℂ ((unitaryToCont σ).coindV (openSubgroupContinuousInclusion H)) := by
  let e := openInductionCoordinateEquiv H hOpen σ
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- For [a subgroup H](hyp:H) of finite index [that is open](hyp:hOpen) and [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, [evaluation at chosen
right-coset representatives is a continuous complex linear equivalence between the
coinduction space and the induced Hilbert space](goal), obtained by [using finite
dimensionality to make the coordinate equivalence continuous in both directions](step:1). -/
noncomputable def openInductionCoordinateCLE (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H] :
    (unitaryToCont σ).coindV (openSubgroupContinuousInclusion H) ≃L[ℂ]
      openFiniteIndexHilbertSpace H σ := by
  let := openInduction_coind_finiteDimensional H hOpen σ
  exact (openInductionCoordinateEquiv H hOpen σ).toContinuousLinearEquiv

/-- For [a subgroup H](hyp:H) of finite index [that is open](hyp:hOpen) and [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, the [induced action
by bounded complex linear operators](goal) transports right translation through [the
continuous coordinate equivalence](step:1) from [the continuous coinduced representation](step:2). -/
noncomputable def openFiniteIndexHilbertAction (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H] :
    G →* (openFiniteIndexHilbertSpace H σ →L[ℂ] openFiniteIndexHilbertSpace H σ) := by
  let e := openInductionCoordinateCLE H hOpen σ
  let ρ := (unitaryToCont σ).coind (openSubgroupContinuousInclusion H)
  exact {
    toFun := fun g ↦ e.toContinuousLinearMap.comp
      ((ρ g).comp e.symm.toContinuousLinearMap)
    map_one' := by
      apply ContinuousLinearMap.ext
      intro v
      change e (ρ 1 (e.symm v)) = v
      rw [map_one]
      exact e.apply_symm_apply v
    map_mul' := by
      intro g k
      apply ContinuousLinearMap.ext
      intro v
      change e (ρ (g*k) (e.symm v)) = e (ρ g (e.symm (e (ρ k (e.symm v)))))
      rw [e.symm_apply_apply, map_mul]
      rfl }

/-- For a subgroup H of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, [a group element
g](hyp:g), [an induced vector v](hyp:v), and [a right coset q](hyp:q), [the q-coordinate
after acting by g is σ applied at the coefficient of the chosen representative of q times g,
acting on the coordinate of v at the right coset of that product](goal). -/
lemma openFiniteIndexHilbertAction_apply (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (g : G) (v : openFiniteIndexHilbertSpace H σ) (q : openInductionRightCosets H) :
    openFiniteIndexHilbertAction H hOpen σ g v q =
      σ.op (openInductionCoefficient H (q.out*g))
        (v (Quotient.mk (QuotientGroup.rightRel H) (q.out*g))) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- For [a subgroup H](hyp:H) and [a group element g](hyp:g), [right translation by g on
the right cosets of H](goal) sends the coset of x to the coset of x times g; its inverse
is right translation by the inverse of g. -/
noncomputable def openInductionRightTranslate (g : G) :
    openInductionRightCosets H ≃ openInductionRightCosets H where
  toFun := Quotient.map' (fun x ↦ x*g) (by
    intro a b ⟨h, hab⟩
    refine ⟨h, ?_⟩
    change h.1 * b = a at hab
    change h.1 * (b*g) = a*g
    simpa only [mul_assoc] using congrArg (fun x ↦ x*g) hab)
  invFun := Quotient.map' (fun x ↦ x*g⁻¹) (by
    intro a b ⟨h, hab⟩
    refine ⟨h, ?_⟩
    change h.1 * b = a at hab
    change h.1 * (b*g⁻¹) = a*g⁻¹
    simpa only [mul_assoc] using congrArg (fun x ↦ x*g⁻¹) hab)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change Quotient.mk _ ((x*g)*g⁻¹) = Quotient.mk _ x
      rw [mul_inv_cancel_right]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change Quotient.mk _ ((x*g⁻¹)*g) = Quotient.mk _ x
      rw [inv_mul_cancel_right]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- For a subgroup H, [a group element g](hyp:g), and [a right coset q](hyp:q),
[right translation of q by g is the coset of the chosen representative of q times g](goal). -/
lemma openInductionRightTranslate_apply (g : G) (q : openInductionRightCosets H) :
    openInductionRightTranslate H g q = Quotient.mk _ (q.out*g) := by
  have hq := Quotient.out_eq q
  have hh := congrArg (openInductionRightTranslate H g) hq
  exact hh.symm

/-- For a subgroup H of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, [a group element
g](hyp:g), and [two induced vectors v and w](hyp:v,w), [acting by g preserves their
complex inner product](goal). -/
lemma openFiniteIndexHilbertAction_inner (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (g : G) (v w : openFiniteIndexHilbertSpace H σ) :
    inner ℂ (openFiniteIndexHilbertAction H hOpen σ g v)
      (openFiniteIndexHilbertAction H hOpen σ g w) = inner ℂ v w := by
  classical
  simp only [PiLp.inner_apply, openFiniteIndexHilbertAction_apply]
  calc
    _ = ∑ q : openInductionRightCosets H,
        inner ℂ (v (openInductionRightTranslate H g q))
          (w (openInductionRightTranslate H g q)) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [openInductionRightTranslate_apply]
      apply ContinuousLinearMap.inner_map_map_of_mem_unitary
      exact σ.isUnitary _
    _ = ∑ q : openInductionRightCosets H, inner ℂ (v q) (w q) :=
      Equiv.sum_comp (openInductionRightTranslate H g) (fun q ↦ inner ℂ (v q) (w q))

/-- For a subgroup H of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, and [a group element
g](hyp:g), [the induced operator for g is unitary: its adjoint times the operator and the
operator times its adjoint are both the identity](goal). -/
lemma openFiniteIndexHilbertAction_unitary (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (g : G) :
    star (openFiniteIndexHilbertAction H hOpen σ g) * openFiniteIndexHilbertAction H hOpen σ g = 1 ∧
      openFiniteIndexHilbertAction H hOpen σ g *
        star (openFiniteIndexHilbertAction H hOpen σ g) = 1 := by
  let R := openFiniteIndexHilbertAction H hOpen σ
  have hl : star (R g) * R g = 1 :=
    (R g).inner_map_map_iff_adjoint_comp_self.mp (openFiniteIndexHilbertAction_inner H hOpen σ g)
  have hr : R g * R g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have he : star (R g) = R g⁻¹ := by
    calc
      _ = star (R g) * 1 := (mul_one _).symm
      _ = star (R g) * (R g * R g⁻¹) := congrArg (star (R g) * ·) hr.symm
      _ = (star (R g) * R g) * R g⁻¹ := (mul_assoc _ _ _).symm
      _ = R g⁻¹ := by rw [hl, one_mul]
  exact ⟨hl, by rw [he]; exact hr⟩

/-- For a subgroup H of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, and [an induced
vector v](hyp:v), [the vector obtained by acting on v varies continuously with the group
element](goal). -/
lemma openFiniteIndexHilbertAction_stronglyContinuous (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (v : openFiniteIndexHilbertSpace H σ) :
    Continuous (fun g ↦ openFiniteIndexHilbertAction H hOpen σ g v) := by
  let f := (openInductionCoordinateCLE H hOpen σ).symm v
  have h : Continuous (fun g : G ↦ fun q : openInductionRightCosets H ↦ f.1 (q.out*g)) :=
    continuous_pi fun q ↦ f.1.continuous.comp (continuous_const.mul continuous_id)
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : openInductionRightCosets H ↦ σ.H)
  exact e.symm.continuous.comp h

/-- For [a subgroup H](hyp:H) of finite index [that is open](hyp:hOpen) and [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, the [induced unitary
representation of the ambient group](goal) acts by right translation of covariant functions,
expressed in the Hilbert space of right-coset coordinates. -/
noncomputable def openFiniteIndexHilbertInduction (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H] :
    GroupUnitaryRepresentation G where
  H := openFiniteIndexHilbertSpace H σ
  op := openFiniteIndexHilbertAction H hOpen σ
  map_one := (openFiniteIndexHilbertAction H hOpen σ).map_one
  map_mul := (openFiniteIndexHilbertAction H hOpen σ).map_mul
  isUnitary := openFiniteIndexHilbertAction_unitary H hOpen σ
  stronglyContinuous := openFiniteIndexHilbertAction_stronglyContinuous H hOpen σ

/-- For [a subgroup H](hyp:H) of finite index [that is open](hyp:hOpen) and [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, the [equivalence of
continuous representations from Hilbert induction to continuous coinduction](goal) is
[the inverse of the continuous coordinate equivalence](step:1). -/
noncomputable def openFiniteIndexHilbertCoindEquiv (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H] :
    (unitaryToCont (openFiniteIndexHilbertInduction H hOpen σ)).Equiv
      ((unitaryToCont σ).coind (openSubgroupContinuousInclusion H)) := by
  let e := openInductionCoordinateCLE H hOpen σ
  apply ContRepresentation.Equiv.mk e.symm
  intro g
  apply ContinuousLinearMap.ext
  intro v
  change e.symm (e (((unitaryToCont σ).coind
    (openSubgroupContinuousInclusion H)) g (e.symm v))) = _
  exact e.symm_apply_apply _

/-- For [a subgroup H](hyp:H) of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, and [a unitary
representation π of the ambient group](hyp:π), the [complex linear equivalence between
continuous intertwiners from coinduction to π and bounded Hilbert intertwiners from induction
to π](goal) uses [the induced unitary representation](step:1) and [its equivalence with
coinduction](step:2) to transport intertwiners by composition. -/
noncomputable def openFiniteIndexHilbertHomEquiv (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (π : GroupUnitaryRepresentation G) :
    (((unitaryToCont σ).coind (openSubgroupContinuousInclusion H)) →ⁱL unitaryToCont π) ≃ₗ[ℂ]
      intertwinerSpace (openFiniteIndexHilbertInduction H hOpen σ) π := by
  let ρ := openFiniteIndexHilbertInduction H hOpen σ
  let e := openFiniteIndexHilbertCoindEquiv H hOpen σ
  exact {
    toFun := fun T ↦ ⟨T.toContinuousLinearMap.comp e.toContinuousLinearMap,
      (Classical.choose_spec (intertwinerSpace_exists ρ π) _).mpr (by
        intro g v
        change T (e (ρ.op g v)) = π.op g (T (e v))
        exact (congrArg T (e.toContIntertwiningMap.isIntertwining g v)).trans
          (T.isIntertwining g (e v)))⟩
    invFun := fun T ↦ {
      __ := T.1.comp e.symm.toContinuousLinearMap
      isIntertwining' := by
        intro g
        apply ContinuousLinearMap.ext
        intro v
        change T.1 (e.symm (((unitaryToCont σ).coind
          (openSubgroupContinuousInclusion H)) g v)) = π.op g (T.1 (e.symm v))
        exact (congrArg T.1 (e.symm.toContIntertwiningMap.isIntertwining g v)).trans
          ((Classical.choose_spec (intertwinerSpace_exists ρ π) T.1).mp T.2 g (e.symm v)) }
    left_inv := by
      intro T
      apply ContIntertwiningMap.ext
      apply ContinuousLinearMap.ext
      intro v
      change T (e (e.symm v)) = T v
      rw [e.apply_symm_apply]
    right_inv := by
      intro T
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro v
      change T.1 (e.symm (e v)) = T.1 v
      rw [e.symm_apply_apply]
    map_add' := by intro T S; rfl
    map_smul' := by intro c T; rfl }

/-- For a subgroup H of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, and [a unitary
representation π of the ambient group](hyp:π), [the complex dimension of continuous
intertwiners from coinduction of σ to π equals the unitary multiplicity measured by bounded
intertwiners from Hilbert induction of σ to π](goal). -/
lemma openFiniteIndexHilbertMultiplicity (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (π : GroupUnitaryRepresentation G) :
    linearDimension (((unitaryToCont σ).coind (openSubgroupContinuousInclusion H)) →ⁱL
        unitaryToCont π) = unitaryMultiplicity (openFiniteIndexHilbertInduction H hOpen σ) π :=
  linearDimension_congr (openFiniteIndexHilbertHomEquiv H hOpen σ π)

/-- For a subgroup H of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, and [a unitary
representation π of the ambient group](hyp:π) on a finite-dimensional complex space,
[the complex dimension of continuous intertwiners from coinduction of σ to π equals the
unitary multiplicity measured by bounded intertwiners in the reverse direction, from π to
Hilbert induction of σ](goal). -/
lemma openFiniteIndexHilbertMultiplicity_adjoint (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (π : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H] :
    linearDimension (((unitaryToCont σ).coind (openSubgroupContinuousInclusion H)) →ⁱL
        unitaryToCont π) = unitaryMultiplicity π (openFiniteIndexHilbertInduction H hOpen σ) := by
  let : FiniteDimensional ℂ (openFiniteIndexHilbertInduction H hOpen σ).H := by
    change FiniteDimensional ℂ (openFiniteIndexHilbertSpace H σ)
    infer_instance
  exact (openFiniteIndexHilbertMultiplicity H hOpen σ π).trans
    (unitaryMultiplicity_symm _ _)

/-- For [a subgroup H](hyp:H) of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, and [an induced
vector v](hyp:v), the [continuous covariant function represented by v](goal) reconstructs
values on the group from the right-coset coordinates using σ and the subgroup coefficients. -/
noncomputable def openFiniteIndexHilbertFunction (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (v : openFiniteIndexHilbertSpace H σ) : C(G, σ.H) :=
  ((openInductionCoordinateCLE H hOpen σ).symm v).1

/-- For a subgroup H of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, [an induced
vector v](hyp:v), [an element h of H](hyp:h), and [a group element g](hyp:g), [the
function represented by v at h times g equals σ at h applied to its value at g](goal). -/
lemma openFiniteIndexHilbertFunction_covariance (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (v : openFiniteIndexHilbertSpace H σ) (h : H) (g : G) :
    openFiniteIndexHilbertFunction H hOpen σ v (h.1*g) =
      σ.op h (openFiniteIndexHilbertFunction H hOpen σ v g) :=
  ((openInductionCoordinateCLE H hOpen σ).symm v).2 h g

/-- For a subgroup H of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, [an induced
vector v](hyp:v), and [group elements g and x](hyp:g,x), [the function representing the
action of g on v, evaluated at x, equals the function representing v evaluated at x times
g](goal). -/
lemma openFiniteIndexHilbertFunction_action (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (v : openFiniteIndexHilbertSpace H σ) (g x : G) :
    openFiniteIndexHilbertFunction H hOpen σ
      ((openFiniteIndexHilbertInduction H hOpen σ).op g v) x =
        openFiniteIndexHilbertFunction H hOpen σ v (x*g) := by
  have h := (openFiniteIndexHilbertCoindEquiv H hOpen σ).toContIntertwiningMap.isIntertwining g v
  exact congrArg (fun f ↦ f.1 x) h

-- keep: Preserve the verified public openFiniteIndexHilbertFunction_out interface in OpenFiniteIndexHilbertInduction from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For a subgroup H of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, [an induced
vector v](hyp:v), and [a right coset q](hyp:q), [the function represented by v at the
chosen representative of q equals the q-coordinate of v](goal). -/
lemma openFiniteIndexHilbertFunction_out (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (v : openFiniteIndexHilbertSpace H σ) (q : openInductionRightCosets H) :
    openFiniteIndexHilbertFunction H hOpen σ v q.out = v q := by
  have h := (openInductionCoordinateEquiv H hOpen σ).apply_symm_apply v
  exact congrArg (fun w ↦ w q) h

-- keep: Preserve the verified public openFiniteIndexHilbertFunction_inverse_covariance interface in OpenFiniteIndexHilbertInduction from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For a subgroup H of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, [an induced
vector v](hyp:v), [a group element x](hyp:x), and [an element h of H](hyp:h), [the
function represented by v at the inverse of x times h equals σ at the inverse of h applied
to the function's value at the inverse of x](goal). -/
lemma openFiniteIndexHilbertFunction_inverse_covariance (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (v : openFiniteIndexHilbertSpace H σ) (x : G) (h : H) :
    openFiniteIndexHilbertFunction H hOpen σ v (x*h.1)⁻¹ =
      σ.op h⁻¹ (openFiniteIndexHilbertFunction H hOpen σ v x⁻¹) := by
  rw [mul_inv_rev]
  exact openFiniteIndexHilbertFunction_covariance H hOpen σ v h⁻¹ x⁻¹

-- keep: Preserve the verified public openFiniteIndexHilbertFunction_inverse_action interface in OpenFiniteIndexHilbertInduction from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For a subgroup H of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, [an induced
vector v](hyp:v), and [group elements g and x](hyp:g,x), [the function representing the
action of g on v at the inverse of x equals the function representing v at the inverse of
the product of the inverse of g with x](goal). -/
lemma openFiniteIndexHilbertFunction_inverse_action (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (v : openFiniteIndexHilbertSpace H σ) (g x : G) :
    openFiniteIndexHilbertFunction H hOpen σ
      ((openFiniteIndexHilbertInduction H hOpen σ).op g v) x⁻¹ =
        openFiniteIndexHilbertFunction H hOpen σ v (g⁻¹*x)⁻¹ := by
  rw [openFiniteIndexHilbertFunction_action, mul_inv_rev, inv_inv]

/-- For a subgroup H [that is open](hyp:hOpen), [the quotient topology on its
right cosets is discrete](goal): each coset is an open point of the quotient space. -/
lemma openInductionRightCosets_discrete (hOpen : IsOpen (H : Set G)) :
    DiscreteTopology (openInductionRightCosets H) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro q
  change IsOpen {g : G | Quotient.mk (QuotientGroup.rightRel H) g = q}
  have hh : IsOpen ((fun g : G ↦ g*q.out⁻¹) ⁻¹' (H : Set G)) :=
    hOpen.preimage (continuous_id.mul continuous_const)
  convert hh using 1
  ext g
  change Quotient.mk (QuotientGroup.rightRel H) g = q ↔ g*q.out⁻¹ ∈ H
  constructor
  · intro h
    have he : Quotient.mk (QuotientGroup.rightRel H) q.out = Quotient.mk _ g :=
      (Quotient.out_eq q).trans h.symm
    exact QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  · intro h
    have he : Quotient.mk (QuotientGroup.rightRel H) q.out = Quotient.mk _ g :=
      Quotient.sound (QuotientGroup.rightRel_apply.mpr h)
    exact he.symm.trans (Quotient.out_eq q)

open MeasureTheory Measure
open scoped ENNReal

/-- For [a subgroup H](hyp:H) of finite index [that is open](hyp:hOpen) and [a unitary
representation σ of H](hyp:σ), the [complex linear isometry from the induced Hilbert space
onto the space of square-integrable functions on right cosets with counting measure](goal)
regards the coset coordinates as a function, using the Borel measurable sets of the quotient. -/
noncomputable def openInductionCountingL2Equiv (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) :
    letI : MeasurableSpace (openInductionRightCosets H) := borel _
    openFiniteIndexHilbertSpace H σ ≃ₗᵢ[ℂ]
      Lp σ.H 2 (count : Measure (openInductionRightCosets H)) := by
  letI : MeasurableSpace (openInductionRightCosets H) := borel _
  letI := openInductionRightCosets_discrete H hOpen
  letI : BorelSpace (openInductionRightCosets H) := ⟨rfl⟩
  exact finiteCountingL2Equiv

-- keep: Preserve the verified public openInductionCountingMeasure_invariant interface in OpenFiniteIndexHilbertInduction from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For a subgroup H of finite index [that is open](hyp:hOpen) and [a group
element g](hyp:g), [pushing counting measure on the Borel sets of the right-coset space
forward by right translation by g leaves that measure unchanged](goal). -/
lemma openInductionCountingMeasure_invariant (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (g : G) :
    letI : MeasurableSpace (openInductionRightCosets H) := borel _
    (count : Measure (openInductionRightCosets H)).map (openInductionRightTranslate H g) =
      count := by
  let : MeasurableSpace (openInductionRightCosets H) := borel _
  let : DiscreteTopology (openInductionRightCosets H) :=
    openInductionRightCosets_discrete H hOpen
  let : BorelSpace (openInductionRightCosets H) := ⟨rfl⟩
  exact finiteCountingMeasure_invariant _

/-- For [a subgroup H](hyp:H) of finite index [that is open](hyp:hOpen) and [a unitary
representation σ of H](hyp:σ), the [complex linear isometry from the induced Hilbert space
onto square-integrable functions for uniform probability measure on the right cosets](goal)
rescales each coordinate by the square root of the number of cosets, using the Borel measurable
sets of the quotient. -/
noncomputable def openInductionNormalizedL2Equiv (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) :
    letI : MeasurableSpace (openInductionRightCosets H) := borel _
    openFiniteIndexHilbertSpace H σ ≃ₗᵢ[ℂ]
      Lp σ.H 2 ((Fintype.card (openInductionRightCosets H) : ℝ≥0∞)⁻¹ •
        (count : Measure (openInductionRightCosets H))) := by
  letI : MeasurableSpace (openInductionRightCosets H) := borel _
  letI := openInductionRightCosets_discrete H hOpen
  letI : BorelSpace (openInductionRightCosets H) := ⟨rfl⟩
  have hn : Fintype.card (openInductionRightCosets H) ≠ 0 := Fintype.card_ne_zero
  exact finiteCountingScaledL2Equiv _ (by simp) (by simp [hn])

omit [IsTopologicalGroup G] in
-- keep: Preserve the verified public openInductionNormalizedMeasure_univ interface in OpenFiniteIndexHilbertInduction from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For a subgroup H of finite index, [counting measure on the Borel right-coset
space, divided by the number of cosets, assigns mass one to the whole space](goal). -/
lemma openInductionNormalizedMeasure_univ [H.FiniteIndex] :
    letI : MeasurableSpace (openInductionRightCosets H) := borel _
    ((Fintype.card (openInductionRightCosets H) : ℝ≥0∞)⁻¹ •
      (count : Measure (openInductionRightCosets H))) Set.univ = 1 := by
  let : MeasurableSpace (openInductionRightCosets H) := borel _
  exact finiteCountingNormalizedMeasure_univ

-- keep: Preserve the verified public openInductionCountingL2Equiv_action interface in OpenFiniteIndexHilbertInduction from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For a subgroup H of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, [a group element
g](hyp:g), [an induced vector v](hyp:v), and [a right coset q](hyp:q), [the counting-measure
L² function of the vector acted on by g has value at q equal to σ at the coefficient of the
chosen representative of q times g applied to the L² function of v at the right translate of
q by g](goal). -/
lemma openInductionCountingL2Equiv_action (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (g : G) (v : openFiniteIndexHilbertSpace H σ) (q : openInductionRightCosets H) :
    letI : MeasurableSpace (openInductionRightCosets H) := borel _
    openInductionCountingL2Equiv H hOpen σ
        ((openFiniteIndexHilbertInduction H hOpen σ).op g v) q =
      σ.op (openInductionCoefficient H (q.out*g))
        (openInductionCountingL2Equiv H hOpen σ v (openInductionRightTranslate H g q)) := by
  let : MeasurableSpace (openInductionRightCosets H) := borel _
  let : DiscreteTopology (openInductionRightCosets H) := openInductionRightCosets_discrete H hOpen
  let : BorelSpace (openInductionRightCosets H) := ⟨rfl⟩
  change finiteCountingToL2 _ q = σ.op _ (finiteCountingToL2 _ _)
  rw [finiteCountingToL2_apply, finiteCountingToL2_apply, openInductionRightTranslate_apply]
  exact openFiniteIndexHilbertAction_apply H hOpen σ g v q

-- keep: Preserve the verified public openInductionNormalizedL2Equiv_action interface in OpenFiniteIndexHilbertInduction from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For a subgroup H of finite index [that is open](hyp:hOpen), [a unitary
representation σ of H](hyp:σ) on a finite-dimensional complex space, [a group element
g](hyp:g), [an induced vector v](hyp:v), and [a right coset q](hyp:q), [the uniform-measure
L² function of the vector acted on by g has value at q equal to σ at the coefficient of the
chosen representative of q times g applied to the L² function of v at the right translate of
q by g](goal). -/
lemma openInductionNormalizedL2Equiv_action (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) [FiniteDimensional ℂ σ.H]
    (g : G) (v : openFiniteIndexHilbertSpace H σ) (q : openInductionRightCosets H) :
    letI : MeasurableSpace (openInductionRightCosets H) := borel _
    openInductionNormalizedL2Equiv H hOpen σ
        ((openFiniteIndexHilbertInduction H hOpen σ).op g v) q =
      σ.op (openInductionCoefficient H (q.out*g))
        (openInductionNormalizedL2Equiv H hOpen σ v (openInductionRightTranslate H g q)) := by
  let : MeasurableSpace (openInductionRightCosets H) := borel _
  let : DiscreteTopology (openInductionRightCosets H) := openInductionRightCosets_discrete H hOpen
  let : BorelSpace (openInductionRightCosets H) := ⟨rfl⟩
  change finiteCountingScaledL2Equiv _ _ _ _ q = σ.op _ (finiteCountingScaledL2Equiv _ _ _ _ _)
  rw [finiteCountingScaledL2Equiv_apply, finiteCountingScaledL2Equiv_apply,
    openInductionRightTranslate_apply]
  change _ • openFiniteIndexHilbertAction H hOpen σ g v q = _
  rw [openFiniteIndexHilbertAction_apply]
  exact (σ.op _).map_smul _ _ |>.symm

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- For a subgroup H of finite index, [the number of right cosets of H equals
the index of H](goal). -/
lemma openInductionRightCosets_card [H.FiniteIndex] :
    Fintype.card (openInductionRightCosets H) = H.index := by
  let := H.fintypeQuotientOfFiniteIndex
  rw [Subgroup.index, Nat.card_eq_fintype_card]
  exact Fintype.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)

-- keep: Preserve the verified public openInductionNormalizedMeasure_invariant interface in OpenFiniteIndexHilbertInduction from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For a subgroup H of finite index [that is open](hyp:hOpen) and [a group
element g](hyp:g), [pushing uniform probability measure on the Borel right-coset space
forward by right translation by g leaves that measure unchanged](goal). -/
lemma openInductionNormalizedMeasure_invariant (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (g : G) :
    letI : MeasurableSpace (openInductionRightCosets H) := borel _
    ((Fintype.card (openInductionRightCosets H) : ℝ≥0∞)⁻¹ •
      (count : Measure (openInductionRightCosets H))).map (openInductionRightTranslate H g) =
        (Fintype.card (openInductionRightCosets H) : ℝ≥0∞)⁻¹ • count := by
  let : MeasurableSpace (openInductionRightCosets H) := borel _
  let : DiscreteTopology (openInductionRightCosets H) := openInductionRightCosets_discrete H hOpen
  let : BorelSpace (openInductionRightCosets H) := ⟨rfl⟩
  exact finiteCountingScaledMeasure_invariant _ _

end Papers.PedersenFellMooreRanks
