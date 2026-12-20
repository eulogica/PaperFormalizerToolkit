module

public import Papers.LiminaryCharacterization20261113.Helpers.UnitizationComponents

/-! # The quotient character in the spectrum of a unitized direct sum -/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Filter Helpers
open scoped Topology ENNReal ComplexOrder CStarAlgebra

/-- [An irreducible nondegenerate Hilbert-space representation of a unital C*-algebra
maps the algebra's unit to the identity operator](goal). -/
-- @node: representation_map_one
lemma representation_map_one {A : Type*} [CStarAlgebra A]
    (π : HilbertRepresentation A) : π.ρ 1 = 1 := by
  let W := (π.ρ 1 - 1).ker
  have hW : (⊤ : Submodule ℂ π.H) ≤ W := by
    rw [← π.nondegenerate]
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨a, x⟩, rfl⟩
      change (π.ρ 1 - 1) (π.ρ a x) = 0
      simp only [sub_apply, one_apply_eq_self, sub_eq_zero]
      change (π.ρ 1 * π.ρ a) x = π.ρ a x
      rw [← map_mul, one_mul]
    · exact (π.ρ 1 - 1).isClosed_ker
  ext x
  have hx := hW (Submodule.mem_top (x := x))
  simpa [W, LinearMap.mem_ker, sub_eq_zero] using hx

/-- [In the representation associated with a complex-valued character, applying an
algebra element to a vector multiplies that vector by the character's value at that
element](goal). -/
-- @node: characterRepresentation_scalar_action
lemma characterRepresentation_scalar_action {A : Type} [CStarAlgebra A]
    (χ : A →⋆ₐ[ℂ] ℂ) (a : A) (x : (characterRepresentation χ).H) :
    (characterRepresentation χ).ρ a x = χ a • x := by
  obtain ⟨U, hU⟩ : ∃ U : (characterRepresentation χ).H ≃ₗᵢ[ℂ] ℂ,
      ∀ (a : A) (x : (characterRepresentation χ).H), U ((characterRepresentation χ).ρ a x) =
        χ a * U x := Classical.choose_spec (characterRepresentation_exists χ)
  apply U.injective
  simpa only [map_smul, smul_eq_mul] using hU a x

/-- If [an irreducible representation acts on every vector by scalar multiplication
by a given character's value at each algebra element](hyp:hπ), then [it is unitarily
equivalent to the representation associated with that character](goal). -/
-- @node: representation_equivalent_character_of_scalar
lemma representation_equivalent_character_of_scalar {A : Type} [CStarAlgebra A]
    (π : HilbertRepresentation.{0, 0} A) (χ : A →⋆ₐ[ℂ] ℂ)
    (hπ : ∀ (a : A) (x : π.H), π.ρ a x = χ a • x) :
    π.UnitaryEquivalent (characterRepresentation χ) := by
  have : Nontrivial π.H := π.nontrivial
  obtain ⟨x, hx⟩ := exists_norm_eq π.H (show (0 : ℝ) ≤ 1 by norm_num)
  have hx0 : x ≠ 0 := by intro h; simpa [h] using hx
  let W : Submodule ℂ π.H := ℂ ∙ x
  have hW : W = ⊤ := by
    rcases π.irreducible W (Submodule.closed_of_finiteDimensional W)
        (fun a y hy ↦ by rw [hπ]; exact W.smul_mem _ hy) with hbot | htop
    · exact False.elim (hx0 (by
        have hm : x ∈ W := Submodule.mem_span_singleton_self x
        simpa [hbot] using hm))
    · exact htop
  let L : ℂ →ₗᵢ[ℂ] π.H :=
    { LinearMap.toSpanSingleton ℂ π.H x with
      norm_map' := by intro c; change ‖c • x‖ = ‖c‖; rw [norm_smul, hx, mul_one] }
  have hL : Function.Surjective L := by
    intro y
    have hy : y ∈ W := hW ▸ Submodule.mem_top
    exact Submodule.mem_span_singleton.mp hy
  let V := LinearIsometryEquiv.ofSurjective L hL
  obtain ⟨U, hU⟩ : ∃ U : (characterRepresentation χ).H ≃ₗᵢ[ℂ] ℂ,
      ∀ (a : A) (x : (characterRepresentation χ).H), U ((characterRepresentation χ).ρ a x) =
        χ a * U x := Classical.choose_spec (characterRepresentation_exists χ)
  refine ⟨V.symm.trans U.symm, ?_⟩
  intro a y
  change U.symm (V.symm (π.ρ a y)) = (characterRepresentation χ).ρ a (U.symm (V.symm y))
  rw [hπ, map_smul, map_smul, characterRepresentation_scalar_action]

/-- If [a representation of a unitized C*-algebra sends every element of the original
algebra to zero](hyp:hπ), then [each element of the unitization acts on every vector
by multiplication by its scalar component](goal). -/
-- @node: unitization_representation_scalar_of_kills_ideal
lemma unitization_representation_scalar_of_kills_ideal {A : Type} [NonUnitalCStarAlgebra A]
    (π : HilbertRepresentation (Unitization ℂ A))
    (hπ : ∀ x : A, π.ρ (Unitization.inr x) = 0)
    (z : Unitization ℂ A) (x : π.H) : π.ρ z x = z.fst • x := by
  have hz : z = z.fst • 1 + Unitization.inr z.snd := by
    simpa only [← Algebra.algebraMap_eq_smul_one, Unitization.algebraMap_eq_inl] using
      (Unitization.inl_fst_add_inr_snd_eq z).symm
  rw [hz, map_add, map_smul, hπ, representation_map_one]
  simp

/-- If [an irreducible representation of a unitized C*-algebra sends every element of
the original algebra to zero](hyp:hπ), then [it is unitarily equivalent to the
representation associated with the scalar quotient character](goal). -/
-- @node: unitization_representation_equivalent_character_of_kills_ideal
lemma unitization_representation_equivalent_character_of_kills_ideal
    {A : Type} [NonUnitalCStarAlgebra A]
    (π : HilbertRepresentation.{0, 0} (Unitization ℂ A))
    (hπ : ∀ x : A, π.ρ (Unitization.inr x) = 0) :
    π.UnitaryEquivalent (characterRepresentation (scalarQuotientCharacter A)) := by
  apply representation_equivalent_character_of_scalar π (scalarQuotientCharacter A)
  exact unitization_representation_scalar_of_kills_ideal π hπ

/-- [The representation associated with the scalar quotient character of a unitization
sends every element of the original C*-algebra to the zero operator](goal). -/
-- @node: scalarQuotientCharacter_representation_kills_ideal
lemma scalarQuotientCharacter_representation_kills_ideal
    {A : Type} [NonUnitalCStarAlgebra A] (x : A) :
    (characterRepresentation (scalarQuotientCharacter A)).ρ (Unitization.inr x) = 0 := by
  ext y
  rw [characterRepresentation_scalar_action]
  change (0 : ℂ) • y = 0
  exact zero_smul _ _

/-- [An irreducible representation of a summand, pulled back to the unitization of the
direct sum through its coordinate map, sends the element supported at that summand
with value equal to its unit to the identity operator](goal). -/
-- @node: unitizationComponent_representation_unit
lemma unitizationComponent_representation_unit (D : ℕ → BundledUnitalCStar) (n : ℕ)
    (π : HilbertRepresentation.{0, 0} (D n).1) :
    (pullbackRepresentation (unitizationCoordinate D n).toNonUnitalStarAlgHom
      (unitizationCoordinate_surjective D n) π).ρ
        (Unitization.inr (c0SumSingle D n 1)) = 1 := by
  change π.ρ (unitizationCoordinate D n (Unitization.inr (c0SumSingle D n 1))) = 1
  have hc : unitizationCoordinate D n (Unitization.inr (c0SumSingle D n 1)) = 1 := by
    simpa only [unitizationCoordinate_apply, Unitization.fst_inr, Unitization.snd_inr,
      map_zero, zero_add] using c0SumSingle_apply_self D n 1
  rw [hc, representation_map_one]

/-- [Every spectrum point obtained from a summand of the direct sum differs from the
point represented by the scalar quotient character of the unitization](goal). -/
-- @node: unitizationSpectrumComponent_ne_character
lemma unitizationSpectrumComponent_ne_character (D : ℕ → BundledUnitalCStar) (n : ℕ)
    (t : Spectrum (D n).1) :
    unitizationSpectrumComponent D n t ≠ Quotient.mk _
      (characterRepresentation (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1)))) := by
  refine Quotient.inductionOn t ?_
  intro π h
  have : Nontrivial π.H := π.nontrivial
  have hk := HilbertRepresentation.kernel_eq_of_unitaryEquivalent (Quotient.exact h)
  have hz : Unitization.inr (c0SumSingle D n 1) ∈
      (characterRepresentation (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1)))).kernel :=
    scalarQuotientCharacter_representation_kills_ideal _
  rw [← hk] at hz
  change (pullbackRepresentation (unitizationCoordinate D n).toNonUnitalStarAlgHom
    (unitizationCoordinate_surjective D n) π).ρ _ = 0 at hz
  rw [unitizationComponent_representation_unit] at hz
  obtain ⟨x, hx⟩ := exists_ne (0 : π.H)
  apply hx
  have heval := congrArg (fun T : π.H →L[ℂ] π.H ↦ T x) hz
  change x = 0 at heval
  exact heval

/-- If [spectrum points from summands indexed by n and m have the same image in the
spectrum of the unitized direct sum](hyp:h), then [n and m are equal](goal). -/
-- @node: unitizationSpectrumComponent_index_eq
lemma unitizationSpectrumComponent_index_eq (D : ℕ → BundledUnitalCStar) {n m : ℕ}
    (s : Spectrum (D n).1) (t : Spectrum (D m).1)
    (h : unitizationSpectrumComponent D n s = unitizationSpectrumComponent D m t) : n = m := by
  refine Quotient.inductionOn₂ s t ?_ h
  intro π σ heq
  by_contra hnm
  have : Nontrivial π.H := π.nontrivial
  have hk := HilbertRepresentation.kernel_eq_of_unitaryEquivalent (Quotient.exact heq)
  have hc : unitizationCoordinate D m (Unitization.inr (c0SumSingle D n 1)) = 0 := by
    simpa only [unitizationCoordinate_apply, Unitization.fst_inr, Unitization.snd_inr,
      map_zero, zero_add] using c0SumSingle_apply_ne D n 1 (Ne.symm hnm)
  have hz : Unitization.inr (c0SumSingle D n 1) ∈
      (pullbackRepresentation (unitizationCoordinate D m).toNonUnitalStarAlgHom
        (unitizationCoordinate_surjective D m) σ).kernel := by
    change σ.ρ (unitizationCoordinate D m (Unitization.inr (c0SumSingle D n 1))) = 0
    rw [hc, map_zero]
  rw [← hk] at hz
  change (pullbackRepresentation (unitizationCoordinate D n).toNonUnitalStarAlgHom
    (unitizationCoordinate_surjective D n) π).ρ _ = 0 at hz
  rw [unitizationComponent_representation_unit] at hz
  obtain ⟨x, hx⟩ := exists_ne (0 : π.H)
  apply hx
  have heval := congrArg (fun T : π.H →L[ℂ] π.H ↦ T x) hz
  change x = 0 at heval
  exact heval

/-- [Every point in the spectrum of the unitized direct sum is either the scalar
quotient character's point or the image of a spectrum point of some summand](goal). -/
-- @node: unitization_spectrum_character_or_component
lemma unitization_spectrum_character_or_component (D : ℕ → BundledUnitalCStar)
    (t : Spectrum (Unitization ℂ (c0Sum (fun n ↦ (D n).1)))) :
    t = Quotient.mk _
      (characterRepresentation (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1)))) ∨
    ∃ (n : ℕ) (s : Spectrum (D n).1), unitizationSpectrumComponent D n s = t := by
  refine Quotient.inductionOn t ?_
  intro π
  by_cases hπ : ∀ x : c0Sum (fun n ↦ (D n).1), π.ρ (Unitization.inr x) = 0
  · exact Or.inl (Quotient.sound
      (unitization_representation_equivalent_character_of_kills_ideal π hπ))
  · exact Or.inr (unitization_spectrum_mem_component_of_not_kills_ideal D π hπ)

/-- For [a sequence D of unital C*-algebras](hyp:D), the [spectrum parametrization](goal)
maps the disjoint union of their spectra with one extra point into the spectrum of
their unitized direct sum, sending the extra point to the scalar quotient character
and each summand point to the representation class obtained through its coordinate map. -/
-- @node: unitizationSpectrumParam
noncomputable def unitizationSpectrumParam (D : ℕ → BundledUnitalCStar) :
    OnePoint (Σ n, Spectrum (D n).1) → Spectrum (Unitization ℂ (c0Sum (fun n ↦ (D n).1))) :=
  OnePoint.rec (Quotient.mk _
    (characterRepresentation (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1)))))
    (fun t ↦ unitizationSpectrumComponent D t.1 t.2)

/-- [Every point in the spectrum of the unitized direct sum is reached by the
parametrization from the disjoint union of the summand spectra with one extra point](goal). -/
-- @node: unitizationSpectrumParam_surjective
lemma unitizationSpectrumParam_surjective (D : ℕ → BundledUnitalCStar) :
    Function.Surjective (unitizationSpectrumParam D) := by
  intro t
  rcases unitization_spectrum_character_or_component D t with h | ⟨n, s, hs⟩
  · exact ⟨OnePoint.infty, h.symm⟩
  · exact ⟨↑(⟨n, s⟩ : Σ n, Spectrum (D n).1), hs⟩

/-- [Two points in the disjoint union of the summand spectra with one extra point are
equal whenever their images under the unitized-spectrum parametrization are equal](goal). -/
-- @node: unitizationSpectrumParam_injective
lemma unitizationSpectrumParam_injective (D : ℕ → BundledUnitalCStar) :
    Function.Injective (unitizationSpectrumParam D) := by
  intro s t
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact fun _ ↦ rfl
    | coe t =>
      exact fun h ↦ False.elim (unitizationSpectrumComponent_ne_character D t.1 t.2 h.symm)
  | coe s =>
    induction t using OnePoint.rec with
    | infty =>
      exact fun h ↦ False.elim (unitizationSpectrumComponent_ne_character D s.1 s.2 h)
    | coe t =>
      obtain ⟨n, s⟩ := s
      obtain ⟨m, t⟩ := t
      intro h
      have hnm := unitizationSpectrumComponent_index_eq D s t h
      subst m
      have hst := unitizationSpectrumComponent_injective D n h
      change s = t at hst
      subst t
      rfl

/-- For [a sequence D of unital C*-algebras](hyp:D), the [spectrum bijection](goal)
identifies the disjoint union of their spectra with one extra point with the spectrum
of their unitized direct sum, taking the extra point to the scalar quotient character
and each summand point to its coordinate-induced representation class. -/
-- @node: unitizationSpectrumEquiv
noncomputable def unitizationSpectrumEquiv (D : ℕ → BundledUnitalCStar) :
    OnePoint (Σ n, Spectrum (D n).1) ≃ Spectrum (Unitization ℂ (c0Sum (fun n ↦ (D n).1))) :=
  Equiv.ofBijective (unitizationSpectrumParam D)
    ⟨unitizationSpectrumParam_injective D, unitizationSpectrumParam_surjective D⟩

end Papers.LiminaryCharacterization20261113
