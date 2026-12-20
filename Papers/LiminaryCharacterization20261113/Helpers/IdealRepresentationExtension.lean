module
public import Papers.LiminaryCharacterization20261113.Helpers.IdealRepresentationExtensionCore
public import Papers.LiminaryCharacterization20261113.Helpers.RepresentationDimensions

/-!
# Algebraic laws for the same-carrier extension

The bounded operators constructed from a nondegenerate representation of a closed ideal
form an actual star representation of the ambient algebra.  This module proves the
algebraic laws by testing on the dense ranges of the represented ideal.
-/

@[expose] public section

open Set Filter Topology
open scoped CStarAlgebra

universe u v

namespace Papers.LiminaryCharacterization20261113.Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
variable (σ : HilbertRepresentation.{u, v} (idealSubalgebra I hI))

/-- For a representation of a closed ideal, if [two bounded linear
operators agree on every vector obtained by applying a represented ideal element to
any vector](hyp:h), then [the two operators are equal](goal). -/
theorem idealRepresentation_operator_ext (f g : σ.H →L[ℂ] σ.H)
    (h : ∀ b x, f (σ.ρ b x) = g (σ.ρ b x)) : f = g := by
  have hzero : f - g = 0 :=
    continuousLinearMap_eq_zero_of_dense_operator_ranges
      (fun b : idealSubalgebra I hI ↦ σ.ρ b)
      (σ.nondegenerate_operatorRanges) (f - g) (by
        intro b x
        change f (σ.ρ b x) - g (σ.ρ b x) = 0
        exact sub_eq_zero.mpr (h b x))
  exact sub_eq_zero.mp hzero

/-- For a representation of a closed ideal, [the extended operator
assigned to zero in the ambient algebra is the zero operator](goal). -/
theorem idealExtensionOperator_zero :
    idealExtensionOperator I hI σ (0 : A) = 0 := by
  apply idealRepresentation_operator_ext I hI σ
  intro b x
  rw [idealExtensionOperator_apply_generator]
  have hz : idealLeftMultiplication I hI (0 : A) b = 0 :=
    Subtype.ext (zero_mul _)
  rw [hz, map_zero]
  rfl

/-- For a representation of a closed ideal, [the extended operator
of a sum of two ambient algebra elements is the sum of their extended operators](goal). -/
theorem idealExtensionOperator_add (a c : A) :
    idealExtensionOperator I hI σ (a + c) =
      idealExtensionOperator I hI σ a + idealExtensionOperator I hI σ c := by
  apply idealRepresentation_operator_ext I hI σ
  intro b x
  change idealExtensionOperator I hI σ (a + c) (σ.ρ b x) =
    idealExtensionOperator I hI σ a (σ.ρ b x) +
      idealExtensionOperator I hI σ c (σ.ρ b x)
  rw [idealExtensionOperator_apply_generator, idealExtensionOperator_apply_generator,
    idealExtensionOperator_apply_generator]
  have hadd : idealLeftMultiplication I hI (a + c) b =
      idealLeftMultiplication I hI a b + idealLeftMultiplication I hI c b :=
    Subtype.ext (add_mul _ _ _)
  rw [hadd, map_add]
  rfl

/-- For a representation of a closed ideal, [the extended operator
of a complex scalar multiple of an ambient algebra element is that scalar times the
element's extended operator](goal). -/
theorem idealExtensionOperator_smul (r : ℂ) (a : A) :
    idealExtensionOperator I hI σ (r • a) = r • idealExtensionOperator I hI σ a := by
  apply idealRepresentation_operator_ext I hI σ
  intro b x
  change idealExtensionOperator I hI σ (r • a) (σ.ρ b x) =
    r • idealExtensionOperator I hI σ a (σ.ρ b x)
  rw [idealExtensionOperator_apply_generator, idealExtensionOperator_apply_generator]
  have hsmul : idealLeftMultiplication I hI (r • a) b =
      r • idealLeftMultiplication I hI a b :=
    Subtype.ext (smul_mul_assoc r a (b : A))
  rw [hsmul, map_smul]
  rfl

/-- For a representation of a closed ideal, [the extended operator
of a product of two ambient algebra elements is the product of their extended
operators, in the same order](goal). -/
theorem idealExtensionOperator_mul (a c : A) :
    idealExtensionOperator I hI σ (a * c) =
      idealExtensionOperator I hI σ a * idealExtensionOperator I hI σ c := by
  apply idealRepresentation_operator_ext I hI σ
  intro b x
  change idealExtensionOperator I hI σ (a * c) (σ.ρ b x) =
    idealExtensionOperator I hI σ a
      (idealExtensionOperator I hI σ c (σ.ρ b x))
  rw [idealExtensionOperator_apply_generator, idealExtensionOperator_apply_generator,
    idealExtensionOperator_apply_generator]
  congr 2
  exact Subtype.ext (mul_assoc a c (b : A))

/-- For a representation of a closed ideal, [the extended operator
of an ideal element equals its original represented operator](goal). -/
theorem idealExtensionOperator_on_ideal (b : idealSubalgebra I hI) :
    idealExtensionOperator I hI σ (b : A) = σ.ρ b := by
  apply idealRepresentation_operator_ext I hI σ
  intro c x
  rw [idealExtensionOperator_apply_generator]
  change σ.ρ (b * c) x = σ.ρ b (σ.ρ c x)
  rw [map_mul, mul_apply_eq_comp]

/-- For a representation of a closed ideal, if [a vector is
orthogonal to every vector obtained by applying a represented ideal element to any
vector](hyp:hx), then [that vector is zero](goal). -/
theorem idealRepresentation_vector_eq_zero_of_inner (x : σ.H)
    (hx : ∀ b y, inner ℂ x (σ.ρ b y) = 0) : x = 0 := by
  have hf : (innerSL ℂ x : σ.H →L[ℂ] ℂ) = 0 :=
    continuousLinearMap_eq_zero_of_dense_operator_ranges
      (fun b : idealSubalgebra I hI ↦ σ.ρ b)
      σ.nondegenerate_operatorRanges (innerSL ℂ x) hx
  exact inner_self_eq_zero.mp
    (congrArg (fun f : σ.H →L[ℂ] ℂ ↦ f x) hf)

/-- For a representation of a closed ideal, [the inner product of
the extended operator applied to an ideal-generated vector with another ideal-generated
vector equals the inner product of the first vector with the extension of the adjoint
algebra element applied to the second](goal). -/
theorem idealExtensionOperator_inner_generators (a : A)
    (b c : idealSubalgebra I hI) (x y : σ.H) :
    inner ℂ (idealExtensionOperator I hI σ a (σ.ρ b x)) (σ.ρ c y) =
      inner ℂ (σ.ρ b x) (idealExtensionOperator I hI σ (star a) (σ.ρ c y)) := by
  rw [idealExtensionOperator_apply_generator, idealExtensionOperator_apply_generator]
  have hprod : star (idealLeftMultiplication I hI a b) * c =
      star b * idealLeftMultiplication I hI (star a) c := by
    apply Subtype.ext
    change star (a * (b : A)) * (c : A) = star (b : A) * (star a * (c : A))
    simp only [star_mul, mul_assoc]
  calc
    inner ℂ (σ.ρ (idealLeftMultiplication I hI a b) x) (σ.ρ c y) =
        inner ℂ x (σ.ρ (star (idealLeftMultiplication I hI a b) * c) y) := by
      rw [map_mul, mul_apply_eq_comp, map_star, ContinuousLinearMap.star_eq_adjoint]
      exact (σ.ρ (idealLeftMultiplication I hI a b)).adjoint_inner_right
        x (σ.ρ c y) |>.symm
    _ = inner ℂ x (σ.ρ (star b * idealLeftMultiplication I hI (star a) c) y) := by
      rw [hprod]
    _ = inner ℂ (σ.ρ b x) (σ.ρ (idealLeftMultiplication I hI (star a) c) y) := by
      rw [map_mul, mul_apply_eq_comp, map_star, ContinuousLinearMap.star_eq_adjoint]
      exact (σ.ρ b).adjoint_inner_right x _

/-- For a representation of a closed ideal, [the extended operator
of the adjoint of an ambient algebra element is the adjoint of its extended operator](goal). -/
theorem idealExtensionOperator_star (a : A) :
    idealExtensionOperator I hI σ (star a) = star (idealExtensionOperator I hI σ a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply idealRepresentation_operator_ext I hI σ
  intro b x
  apply sub_eq_zero.mp
  apply idealRepresentation_vector_eq_zero_of_inner I hI σ
  intro c y
  rw [inner_sub_left, idealExtensionOperator_inner_generators, star_star,
    (idealExtensionOperator I hI σ a).adjoint_inner_left, sub_self]

/-- For [an ideal of the ambient algebra](hyp:I), [a proof that the ideal is
closed](hyp:hI), and [a nondegenerate irreducible Hilbert-space representation of
that ideal](hyp:σ), [the extended complex-linear, multiplication- and
adjoint-preserving action of the ambient algebra](goal) assigns to each ambient element
its extension operator on the original Hilbert space. -/
noncomputable def idealExtensionStarAlgHom :
    A →⋆ₙₐ[ℂ] (σ.H →L[ℂ] σ.H) where
  toFun := idealExtensionOperator I hI σ
  map_zero' := idealExtensionOperator_zero I hI σ
  map_add' := idealExtensionOperator_add I hI σ
  map_smul' := idealExtensionOperator_smul I hI σ
  map_mul' := idealExtensionOperator_mul I hI σ
  map_star' := idealExtensionOperator_star I hI σ

/-- For a representation of a closed ideal, [the extended ambient
action on each ideal element equals its original represented operator](goal). -/
theorem idealExtensionStarAlgHom_on_ideal (b : idealSubalgebra I hI) :
    idealExtensionStarAlgHom I hI σ (b : A) = σ.ρ b :=
  idealExtensionOperator_on_ideal I hI σ b

/-- For a representation of a closed ideal, [the closed linear
span of the ranges of all operators in the extended ambient action is the entire
Hilbert space](goal). -/
theorem idealExtensionStarAlgHom_nondegenerate :
    (⨆ a : A, (idealExtensionStarAlgHom I hI σ a).range).topologicalClosure = ⊤ := by
  have hs : (⨆ b : idealSubalgebra I hI, (σ.ρ b).range) ≤
      ⨆ a : A, (idealExtensionStarAlgHom I hI σ a).range := by
    apply iSup_le
    intro b
    rw [← idealExtensionStarAlgHom_on_ideal I hI σ b]
    exact le_iSup (fun a : A ↦ (idealExtensionStarAlgHom I hI σ a).range) (b : A)
  have hcl := Submodule.topologicalClosure_mono hs
  rw [σ.nondegenerate_operatorRanges] at hcl
  exact top_unique hcl

/-- For a representation of a closed ideal and [a closed linear
subspace of its Hilbert space](hyp:hV), [the subspace is preserved by every operator
of the extended ambient action if and only if it is preserved by every operator of
the original ideal representation](goal). -/
theorem idealExtension_invariant_iff (V : Submodule ℂ σ.H)
    (hV : IsClosed (V : Set σ.H)) :
    ((∀ a : A, ∀ x, x ∈ V → idealExtensionStarAlgHom I hI σ a x ∈ V) ↔
      ∀ b : idealSubalgebra I hI, ∀ x, x ∈ V → σ.ρ b x ∈ V) := by
  constructor
  · intro h b x hx
    have hh := h (b : A) x hx
    rw [idealExtensionStarAlgHom_on_ideal] at hh
    exact hh
  · intro h a x hx
    let : PartialOrder (idealSubalgebra I hI) :=
      CStarAlgebra.spectralOrder (idealSubalgebra I hI)
    let : StarOrderedRing (idealSubalgebra I hI) :=
      CStarAlgebra.spectralOrderedRing (idealSubalgebra I hI)
    apply hV.mem_of_tendsto (idealExtensionOperator_strong I hI σ a x)
    exact Filter.Eventually.of_forall (fun e ↦
      h (idealLeftMultiplication I hI a e) x hx)

/-- For [an ideal of the ambient algebra](hyp:I), [a proof that the ideal is
closed](hyp:hI), and [a nondegenerate irreducible Hilbert-space representation of
that ideal](hyp:σ), [the extended representation of the ambient algebra](goal) is the
nondegenerate irreducible representation on the same Hilbert space whose action is
given by the extension operators. -/
noncomputable def idealExtensionRepresentation : HilbertRepresentation.{u, v} A where
  H := σ.H
  ρ := idealExtensionStarAlgHom I hI σ
  nontrivial := σ.nontrivial
  nondegenerate := by
    rw [← operatorRange_iSup_eq_span_range]
    exact idealExtensionStarAlgHom_nondegenerate I hI σ
  irreducible := by
    intro V hV hInv
    exact σ.irreducible V hV
      ((idealExtension_invariant_iff I hI σ V hV).mp hInv)

/-- For a representation of a closed ideal, [the extended
representation assigns to each ideal element exactly its original represented
operator](goal). -/
theorem idealExtensionRepresentation_on_ideal (b : idealSubalgebra I hI) :
    (idealExtensionRepresentation I hI σ).ρ (b : A) = σ.ρ b :=
  idealExtensionOperator_on_ideal I hI σ b

/-- For a representation of a closed ideal, [the extended ambient
representation has no proper nonzero closed invariant linear subspace if and only if
the original ideal representation has no such subspace](goal). -/
-- keep: This bridge transports irreducibility between an ideal and its ambient algebra.
theorem idealExtensionRepresentation_irreducible_iff :
    (∀ V : Submodule ℂ σ.H, IsClosed (V : Set σ.H) →
      (∀ a : A, ∀ x, x ∈ V →
        (idealExtensionRepresentation I hI σ).ρ a x ∈ V) → V = ⊥ ∨ V = ⊤) ↔
    (∀ V : Submodule ℂ σ.H, IsClosed (V : Set σ.H) →
      (∀ b : idealSubalgebra I hI, ∀ x, x ∈ V → σ.ρ b x ∈ V) → V = ⊥ ∨ V = ⊤) := by
  constructor
  · intro h V hV hInv
    exact (h V hV ((idealExtension_invariant_iff I hI σ V hV).mpr hInv))
  · intro h V hV hInv
    exact h V hV ((idealExtension_invariant_iff I hI σ V hV).mp hInv)

/-- For two representations of a closed ideal, [their extensions
to the ambient algebra are unitarily equivalent if and only if the original ideal
representations are unitarily equivalent](goal). -/
theorem idealExtensionRepresentation_unitaryEquivalent_iff
    (τ : HilbertRepresentation.{u, v} (idealSubalgebra I hI)) :
    (idealExtensionRepresentation I hI σ).UnitaryEquivalent
      (idealExtensionRepresentation I hI τ) ↔ σ.UnitaryEquivalent τ := by
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨U, ?_⟩
    intro b x
    have h := hU (b : A) x
    change U (idealExtensionOperator I hI σ (b : A) x) =
      idealExtensionOperator I hI τ (b : A) (U x) at h
    rw [idealExtensionOperator_on_ideal, idealExtensionOperator_on_ideal] at h
    exact h
  · rintro ⟨U, hU⟩
    refine ⟨U, ?_⟩
    intro a x
    change U (idealExtensionOperator I hI σ a x) =
      idealExtensionOperator I hI τ a (U x)
    let : PartialOrder (idealSubalgebra I hI) :=
      CStarAlgebra.spectralOrder (idealSubalgebra I hI)
    let : StarOrderedRing (idealSubalgebra I hI) :=
      CStarAlgebra.spectralOrderedRing (idealSubalgebra I hI)
    have h1 := (U.continuous.tendsto (idealExtensionOperator I hI σ a x)).comp
      (idealExtensionOperator_strong I hI σ a x)
    change Tendsto (fun e ↦ U (idealExtensionNet I hI σ a e x))
      (CStarAlgebra.approximateUnit (idealSubalgebra I hI))
      (𝓝 (U (idealExtensionOperator I hI σ a x))) at h1
    have hnet : (fun e ↦ U (idealExtensionNet I hI σ a e x)) =
        fun e ↦ idealExtensionNet I hI τ a e (U x) := by
      funext e
      exact hU (idealLeftMultiplication I hI a e) x
    rw [hnet] at h1
    exact tendsto_nhds_unique h1 (idealExtensionOperator_strong I hI τ a (U x))

/-- For a representation of a closed ideal, if [a complex-linear,
multiplication- and adjoint-preserving ambient action on the same Hilbert space agrees
with the original representation on every ideal element](hyp:hφ), then [the constructed
extended action equals that ambient action](goal). -/
theorem idealExtensionStarAlgHom_unique
    (φ : A →⋆ₙₐ[ℂ] (σ.H →L[ℂ] σ.H))
    (hφ : ∀ b : idealSubalgebra I hI, φ (b : A) = σ.ρ b) :
    idealExtensionStarAlgHom I hI σ = φ := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply idealRepresentation_operator_ext I hI σ
  intro b x
  change idealExtensionOperator I hI σ a (σ.ρ b x) = φ a (σ.ρ b x)
  rw [idealExtensionOperator_apply_generator,
    ← hφ (idealLeftMultiplication I hI a b)]
  change φ (a * (b : A)) x = φ a (σ.ρ b x)
  rw [map_mul, mul_apply_eq_comp, hφ b]

/-- For a representation of a closed ideal, [the ideal elements
annihilated by the extended representation are exactly those annihilated by the
original representation](goal). -/
theorem idealExtensionRepresentation_kernel_preimage :
    {b : idealSubalgebra I hI |
      (b : A) ∈ (idealExtensionRepresentation I hI σ).kernel} = σ.kernel := by
  ext b
  change idealExtensionOperator I hI σ (b : A) = 0 ↔ σ.ρ b = 0
  rw [idealExtensionOperator_on_ideal]

/-- For a representation of a closed ideal, [the Hilbert space
of the extended representation has the same extended dimension as the original
Hilbert space](goal). -/
-- keep: This dimension transport is needed for ideal-spectrum correspondence.
theorem idealExtensionRepresentation_hilbertDimension :
    hilbertDimension (idealExtensionRepresentation I hI σ).H =
      hilbertDimension σ.H := rfl

/-- For a representation of a closed ideal, [at each ideal element,
the dimension of the closure of the extended operator's range equals the dimension
of the closure of the original represented operator's range](goal). -/
theorem idealExtensionRepresentation_closedRangeDimension
    (b : idealSubalgebra I hI) :
    (idealExtensionRepresentation I hI σ).closedRangeDimension (b : A) =
      σ.closedRangeDimension b := by
  change hilbertDimension
      (LinearMap.range (idealExtensionOperator I hI σ (b : A)).toLinearMap).topologicalClosure =
    hilbertDimension (LinearMap.range (σ.ρ b).toLinearMap).topologicalClosure
  rw [idealExtensionOperator_on_ideal]

end Papers.LiminaryCharacterization20261113.Helpers
