module
public import Papers.LiminaryCharacterization20261113.Helpers.IdealRepresentationExtension
public import Papers.LiminaryCharacterization20261113.Helpers.ClosedIdealQuotient

/-!
# Pullback and factorization of Hilbert representations

This module constructs representation pullback along a surjective star homomorphism and
factorization through the actual quotient by a closed two-sided ideal. The Hilbert carrier
is retained, and all representation laws are proved from the actual maps.
-/

@[expose] public section

open Set Filter Topology
open scoped CStarAlgebra

universe u v w

namespace Papers.LiminaryCharacterization20261113.Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {B : Type w} [NonUnitalCStarAlgebra B]

/-- Given [a star-algebra homomorphism from the source algebra to the target algebra](hyp:q)
that [is surjective](hyp:hq) and [a nondegenerate irreducible Hilbert-space representation
of the target algebra](hyp:π), the [pulled-back representation](goal) acts on the same
Hilbert space by applying the homomorphism before the original representation. -/
noncomputable def pullbackRepresentation (q : A →⋆ₙₐ[ℂ] B)
    (hq : Function.Surjective q) (π : HilbertRepresentation.{w, v} B) :
    HilbertRepresentation.{u, v} A where
  H := π.H
  ρ := π.ρ.comp q
  nontrivial := π.nontrivial
  nondegenerate := by
    rw [← operatorRange_iSup_eq_span_range]
    change (⨆ a : A, LinearMap.range (π.ρ (q a)).toLinearMap).topologicalClosure = ⊤
    rw [hq.iSup_comp (fun b : B ↦ LinearMap.range (π.ρ b).toLinearMap)]
    exact π.nondegenerate_operatorRanges
  irreducible := by
    intro V hV hInv
    apply π.irreducible V hV
    intro b x hx
    obtain ⟨a, rfl⟩ := hq b
    exact hInv a x hx

/-- If [the algebra homomorphism is surjective](hyp:hq), [the pulled-back representation
at any source element is the original representation at that element's image](goal). -/
theorem pullbackRepresentation_apply (q : A →⋆ₙₐ[ℂ] B)
    (hq : Function.Surjective q) (π : HilbertRepresentation.{w, v} B) (a : A) :
    (pullbackRepresentation q hq π).ρ a = π.ρ (q a) := rfl

/-- If [the algebra homomorphism is surjective](hyp:hq), [the kernel of the pulled-back
representation is the inverse image of the original representation's kernel](goal). -/
-- keep: This kernel preimage identity is used by quotient representation factorization.
theorem pullbackRepresentation_kernel (q : A →⋆ₙₐ[ℂ] B)
    (hq : Function.Surjective q) (π : HilbertRepresentation.{w, v} B) :
    (pullbackRepresentation q hq π).kernel = q ⁻¹' π.kernel := rfl

/-- If [the algebra homomorphism is surjective](hyp:hq), [a linear subspace is invariant
under the pulled-back representation if and only if it is invariant under the original
representation](goal). -/
theorem pullbackRepresentation_invariant_iff (q : A →⋆ₙₐ[ℂ] B)
    (hq : Function.Surjective q) (π : HilbertRepresentation.{w, v} B)
    (V : Submodule ℂ π.H) :
    ((∀ a : A, ∀ x, x ∈ V → (pullbackRepresentation q hq π).ρ a x ∈ V) ↔
      ∀ b : B, ∀ x, x ∈ V → π.ρ b x ∈ V) := by
  constructor
  · intro h b x hx
    obtain ⟨a, rfl⟩ := hq b
    exact h a x hx
  · intro h a x hx
    exact h (q a) x hx

/-- If [the algebra homomorphism is surjective](hyp:hq), [every closed invariant linear
subspace is either zero or the whole Hilbert space for the pulled-back representation
if and only if the same holds for the original representation](goal). -/
-- keep: This equivalence transports irreducibility across a surjective pullback.
theorem pullbackRepresentation_irreducible_iff (q : A →⋆ₙₐ[ℂ] B)
    (hq : Function.Surjective q) (π : HilbertRepresentation.{w, v} B) :
    (∀ V : Submodule ℂ π.H, IsClosed (V : Set π.H) →
      (∀ a : A, ∀ x, x ∈ V → (pullbackRepresentation q hq π).ρ a x ∈ V) →
        V = ⊥ ∨ V = ⊤) ↔
    (∀ V : Submodule ℂ π.H, IsClosed (V : Set π.H) →
      (∀ b : B, ∀ x, x ∈ V → π.ρ b x ∈ V) → V = ⊥ ∨ V = ⊤) := by
  constructor
  · intro h V hV hInv
    exact h V hV ((pullbackRepresentation_invariant_iff q hq π V).mpr hInv)
  · intro h V hV hInv
    exact h V hV ((pullbackRepresentation_invariant_iff q hq π V).mp hInv)

/-- If [the algebra homomorphism is surjective](hyp:hq), [two pulled-back representations
are unitarily equivalent if and only if the original representations are unitarily
equivalent](goal). -/
theorem pullbackRepresentation_unitaryEquivalent_iff (q : A →⋆ₙₐ[ℂ] B)
    (hq : Function.Surjective q) (π τ : HilbertRepresentation.{w, v} B) :
    (pullbackRepresentation q hq π).UnitaryEquivalent
      (pullbackRepresentation q hq τ) ↔ π.UnitaryEquivalent τ := by
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨U, ?_⟩
    intro b x
    obtain ⟨a, rfl⟩ := hq b
    exact hU a x
  · rintro ⟨U, hU⟩
    exact ⟨U, fun a x ↦ hU (q a) x⟩

/-- If [the algebra homomorphism is surjective](hyp:hq), [the pulled-back representation
has the same Hilbert-space dimension as the original representation](goal). -/
theorem pullbackRepresentation_hilbertDimension (q : A →⋆ₙₐ[ℂ] B)
    (hq : Function.Surjective q) (π : HilbertRepresentation.{w, v} B) :
    hilbertDimension (pullbackRepresentation q hq π).H = hilbertDimension π.H := rfl

/-- If [the algebra homomorphism is surjective](hyp:hq), [the dimension of the closure
of the pulled-back operator's range at a source element equals that of the original
operator at its image](goal). -/
theorem pullbackRepresentation_closedRangeDimension (q : A →⋆ₙₐ[ℂ] B)
    (hq : Function.Surjective q) (π : HilbertRepresentation.{w, v} B) (a : A) :
    (pullbackRepresentation q hq π).closedRangeDimension a = π.closedRangeDimension (q a) := rfl

variable (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))

/-- If the two-sided ideal is closed, [the canonical projection onto the
quotient by that ideal is surjective](goal). -/
theorem closedIdealQuotientMap_surjective :
    Function.Surjective (closedIdealQuotientMap I hI) := by
  intro x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (closedIdealSubmodule I hI) x
  exact ⟨a, rfl⟩

/-- If the two-sided ideal is closed, [an element has zero image under the
canonical quotient map if and only if it belongs to that ideal](goal). -/
theorem closedIdealQuotientMap_eq_zero_iff (a : A) :
    closedIdealQuotientMap I hI a = 0 ↔ a ∈ I := by
  change (Submodule.Quotient.mk a : ClosedIdealQuotient I hI) = 0 ↔ a ∈ I
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

/-- For [a two-sided ideal](hyp:I) that [is closed](hyp:hI) and [a Hilbert-space
representation](hyp:π) whose [kernel contains the ideal](hyp:hker), the [induced linear
map on the quotient](goal) is obtained by [viewing the original operator action as a
complex-linear map](step:1) and [descending that map to equivalence classes modulo the
ideal](step:2). -/
noncomputable def quotientFactorLinearMap (π : HilbertRepresentation.{u, v} A)
    (hker : (I : Set A) ⊆ π.kernel) :
    ClosedIdealQuotient I hI →ₗ[ℂ] (π.H →L[ℂ] π.H) :=
  let f : A →ₗ[ℂ] (π.H →L[ℂ] π.H) := {
    toFun := π.ρ
    map_add' := map_add π.ρ
    map_smul' := map_smul π.ρ }
  (closedIdealSubmodule I hI).liftQ f (by
    intro a ha
    change a ∈ I at ha
    change π.ρ a = 0
    exact hker ha)

/-- For [a two-sided ideal](hyp:I) that [is closed](hyp:hI) and [a Hilbert-space
representation](hyp:π) whose [kernel contains the ideal](hyp:hker), the [induced
star-algebra homomorphism on the quotient](goal) sends each equivalence class to the
operator assigned to any representative by the original representation. -/
noncomputable def quotientFactorStarAlgHom (π : HilbertRepresentation.{u, v} A)
    (hker : (I : Set A) ⊆ π.kernel) :
    ClosedIdealQuotient I hI →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) where
  toFun := quotientFactorLinearMap I hI π hker
  map_zero' := by simp [quotientFactorLinearMap]
  map_add' := by
    intro x y
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b => simp [quotientFactorLinearMap]
  map_smul' := by
    intro r x
    induction x using Quotient.inductionOn with
    | h a => simp [quotientFactorLinearMap]
  map_mul' := by
    intro x y
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        change quotientFactorLinearMap I hI π hker (Submodule.Quotient.mk (a * b)) =
          quotientFactorLinearMap I hI π hker (Submodule.Quotient.mk a) *
            quotientFactorLinearMap I hI π hker (Submodule.Quotient.mk b)
        simp [quotientFactorLinearMap, Submodule.liftQ_apply, map_mul]
  map_star' := by
    intro x
    induction x using Quotient.inductionOn with
    | h a =>
      change quotientFactorLinearMap I hI π hker (Submodule.Quotient.mk (star a)) =
        star (quotientFactorLinearMap I hI π hker (Submodule.Quotient.mk a))
      simp [quotientFactorLinearMap, Submodule.liftQ_apply, map_star]

/-- If the two-sided ideal is closed and [is contained in the representation's
kernel](hyp:hker), [the induced homomorphism evaluated at an element's quotient class
equals the operator assigned to that element by the original representation](goal). -/
theorem quotientFactorStarAlgHom_mk (π : HilbertRepresentation.{u, v} A)
    (hker : (I : Set A) ⊆ π.kernel) (a : A) :
    quotientFactorStarAlgHom I hI π hker (Submodule.Quotient.mk a) = π.ρ a := by
  simp [quotientFactorStarAlgHom, quotientFactorLinearMap, Submodule.liftQ_apply]

/-- If the two-sided ideal is closed and [is contained in the representation's
kernel](hyp:hker), [composing the induced quotient homomorphism with the canonical
quotient map recovers the original operator action](goal). -/
-- keep: This composition identity keeps quotient factorization compatible with the quotient map.
theorem quotientFactorStarAlgHom_comp_map (π : HilbertRepresentation.{u, v} A)
    (hker : (I : Set A) ⊆ π.kernel) :
    (quotientFactorStarAlgHom I hI π hker).comp
      (closedIdealQuotientMap I hI) = π.ρ := by
  apply NonUnitalStarAlgHom.ext
  intro a
  change quotientFactorStarAlgHom I hI π hker (Submodule.Quotient.mk a) = π.ρ a
  exact quotientFactorStarAlgHom_mk I hI π hker a

/-- For [a two-sided ideal](hyp:I) that [is closed](hyp:hI) and [a nondegenerate
irreducible Hilbert-space representation](hyp:π) whose [kernel contains the ideal](hyp:hker),
the [quotient representation](goal) acts on the original Hilbert space and assigns to
each quotient class the operator of any representative. -/
noncomputable def quotientFactorRepresentation (π : HilbertRepresentation.{u, v} A)
    (hker : (I : Set A) ⊆ π.kernel) :
    HilbertRepresentation.{u, v} (ClosedIdealQuotient I hI) where
  H := π.H
  ρ := quotientFactorStarAlgHom I hI π hker
  nontrivial := π.nontrivial
  nondegenerate := by
    rw [← operatorRange_iSup_eq_span_range]
    have hsup :
        (⨆ a : A, LinearMap.range
          ((quotientFactorStarAlgHom I hI π hker (closedIdealQuotientMap I hI a)).toLinearMap)) =
        (⨆ a : A, LinearMap.range (π.ρ a).toLinearMap) := by
      apply iSup_congr
      intro a
      change LinearMap.range
          ((quotientFactorStarAlgHom I hI π hker (Submodule.Quotient.mk a)).toLinearMap) = _
      rw [quotientFactorStarAlgHom_mk]
    rw [← (closedIdealQuotientMap_surjective I hI).iSup_comp
      (fun b : ClosedIdealQuotient I hI =>
        LinearMap.range ((quotientFactorStarAlgHom I hI π hker) b).toLinearMap)]
    rw [hsup]
    exact π.nondegenerate_operatorRanges
  irreducible := by
    intro V hV hInv
    apply π.irreducible V hV
    intro a x hx
    have hh := hInv (closedIdealQuotientMap I hI a) x hx
    change (quotientFactorStarAlgHom I hI π hker (Submodule.Quotient.mk a)) x ∈ V at hh
    rw [quotientFactorStarAlgHom_mk I hI π hker] at hh
    exact hh

/-- If the two-sided ideal is closed and [is contained in the representation's
kernel](hyp:hker), [the quotient representation at an element's image under the canonical
projection equals the original representation at that element](goal). -/
theorem quotientFactorRepresentation_apply (π : HilbertRepresentation.{u, v} A)
    (hker : (I : Set A) ⊆ π.kernel) (a : A) :
    (quotientFactorRepresentation I hI π hker).ρ (closedIdealQuotientMap I hI a) = π.ρ a :=
    by
      change quotientFactorStarAlgHom I hI π hker (Submodule.Quotient.mk a) = π.ρ a
      exact quotientFactorStarAlgHom_mk I hI π hker a

/-- If the two-sided ideal is closed and [is contained in the representation's
kernel](hyp:hker), [the inverse image of the quotient representation's kernel under the
canonical projection is the original representation's kernel](goal). -/
-- keep: This kernel formula tracks representations factored through a quotient.
theorem quotientFactorRepresentation_kernel_preimage (π : HilbertRepresentation.{u, v} A)
    (hker : (I : Set A) ⊆ π.kernel) :
    closedIdealQuotientMap I hI ⁻¹'
      (quotientFactorRepresentation I hI π hker).kernel = π.kernel := by
  ext a
  change (quotientFactorRepresentation I hI π hker).ρ (closedIdealQuotientMap I hI a) = 0 ↔
    π.ρ a = 0
  rw [quotientFactorRepresentation_apply I hI π hker]
  exact Iff.rfl

/-- If the two-sided ideal is closed and [is contained in the representation's
kernel](hyp:hker), [the quotient representation has the same Hilbert-space dimension
as the original representation](goal). -/
-- keep: This carrier-dimension identity supports quotient representation transport.
theorem quotientFactorRepresentation_hilbertDimension (π : HilbertRepresentation.{u, v} A)
    (hker : (I : Set A) ⊆ π.kernel) :
    hilbertDimension (quotientFactorRepresentation I hI π hker).H =
      hilbertDimension π.H := rfl

/-- If the two-sided ideal is closed and [is contained in the representation's
kernel](hyp:hker), [the dimension of the closure of the quotient operator's range at an
element's quotient class equals the dimension of the closure of the original operator's
range at that element](goal). -/
-- keep: This lemma identifies the closed-range dimension after quotient factorization.
theorem quotientFactorRepresentation_closedRangeDimension
    (π : HilbertRepresentation.{u, v} A) (hker : (I : Set A) ⊆ π.kernel) (a : A) :
    (quotientFactorRepresentation I hI π hker).closedRangeDimension
      (closedIdealQuotientMap I hI a) = π.closedRangeDimension a := by
  change hilbertDimension
      (LinearMap.range ((quotientFactorRepresentation I hI π hker).ρ
        (closedIdealQuotientMap I hI a)).toLinearMap).topologicalClosure =
    hilbertDimension (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure
  rw [quotientFactorRepresentation_apply I hI π hker]
  rfl

/-- If the two-sided ideal is closed, [the kernel of any quotient
representation pulled back along the canonical projection contains that ideal](goal). -/
theorem pullbackRepresentation_quotient_annihilates
    (π : HilbertRepresentation.{u, v} (ClosedIdealQuotient I hI)) :
    (I : Set A) ⊆
      (pullbackRepresentation (closedIdealQuotientMap I hI)
        (closedIdealQuotientMap_surjective I hI) π).kernel := by
  intro a ha
  change π.ρ (closedIdealQuotientMap I hI a) = 0
  rw [(closedIdealQuotientMap_eq_zero_iff I hI a).2 ha, map_zero]

/-- If the two-sided ideal is closed, [pulling a quotient representation back
along the canonical projection and then factoring it through the quotient gives a
representation unitarily equivalent to the original quotient representation](goal). -/
-- keep: This inverse law identifies quotient factorization up to unitary equivalence.
theorem quotientFactor_pullback_unitaryEquivalent
    (π : HilbertRepresentation.{u, v} (ClosedIdealQuotient I hI)) :
    (quotientFactorRepresentation I hI
      (pullbackRepresentation (closedIdealQuotientMap I hI)
        (closedIdealQuotientMap_surjective I hI) π)
      (pullbackRepresentation_quotient_annihilates I hI π)).UnitaryEquivalent π := by
  refine ⟨LinearIsometryEquiv.refl ℂ π.H, ?_⟩
  intro b x
  obtain ⟨a, rfl⟩ := closedIdealQuotientMap_surjective I hI b
  change (quotientFactorRepresentation I hI
      (pullbackRepresentation (closedIdealQuotientMap I hI)
        (closedIdealQuotientMap_surjective I hI) π)
      (pullbackRepresentation_quotient_annihilates I hI π)).ρ
        (closedIdealQuotientMap I hI a) x = π.ρ (closedIdealQuotientMap I hI a) x
  rw [quotientFactorRepresentation_apply I hI]
  rw [pullbackRepresentation_apply]
  rfl

/-- If the two-sided ideal is closed and [is contained in the representation's
kernel](hyp:hker), [factoring the representation through the quotient and then pulling
it back along the canonical projection gives a representation unitarily equivalent to
the original representation](goal). -/
theorem pullback_quotientFactor_unitaryEquivalent
    (π : HilbertRepresentation.{u, v} A) (hker : (I : Set A) ⊆ π.kernel) :
    (pullbackRepresentation (closedIdealQuotientMap I hI)
      (closedIdealQuotientMap_surjective I hI)
      (quotientFactorRepresentation I hI π hker)).UnitaryEquivalent π := by
  refine ⟨LinearIsometryEquiv.refl ℂ π.H, ?_⟩
  intro a x
  change (quotientFactorRepresentation I hI π hker).ρ
      (closedIdealQuotientMap I hI a) x = π.ρ a x
  rw [quotientFactorRepresentation_apply I hI π hker]
  rfl

end Papers.LiminaryCharacterization20261113.Helpers
