module

public import Papers.LiminaryCharacterization20261113.Helpers.RealizationCore

/-! # Irreducible summand representations and their spectrum inclusions -/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Filter Helpers
open scoped Topology ENNReal ComplexOrder CStarAlgebra

/-- For [a sequence of unital complex C*-algebras](hyp:D) and [a component index](hyp:n),
the [inclusion of that component into the c₀ direct sum](goal) places an element in that
coordinate and zero elsewhere, preserving addition, multiplication, complex scaling, and adjoints. -/
-- @node: c0SumSingleHom
noncomputable def c0SumSingleHom (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    (D n).1 →⋆ₙₐ[ℂ] c0Sum (fun n ↦ (D n).1) where
  toFun := c0SumSingle D n
  map_zero' := c0SumSingle_zero D n
  map_add' a b := by
    apply Subtype.ext
    exact lp.single_add (E := fun n ↦ (D n).1) ∞ n a b
  map_smul' z a := by
    apply Subtype.ext
    exact lp.single_smul (E := fun n ↦ (D n).1) ∞ n z a
  map_mul' a b := by
    apply Subtype.ext
    apply lp.ext
    funext m
    by_cases hm : m = n
    · subst m
      simp [c0SumSingle, lp.infty_coeFn_mul]
    · simp [c0SumSingle, lp.infty_coeFn_mul, Pi.single_eq_of_ne hm]
  map_star' a := by
    apply Subtype.ext
    apply lp.ext
    funext m
    by_cases hm : m = n
    · subst m
      simp [c0SumSingle]
    · simp [c0SumSingle, Pi.single_eq_of_ne hm]

/-- For [a sequence of unital complex C*-algebras](hyp:D), [an irreducible nondegenerate
representation of its unitized c₀ direct sum](hyp:π), and [a component index](hyp:n)
[whose component unit has nonzero action](hyp:hn), the [representation of the selected
component](goal) restricts the original action to that component on the same Hilbert space. -/
-- @node: unitizationSummandRepresentation
noncomputable def unitizationSummandRepresentation (D : ℕ → BundledUnitalCStar)
    (π : HilbertRepresentation.{0, 0} (Unitization ℂ (c0Sum (fun n ↦ (D n).1)))) (n : ℕ)
    (hn : π.ρ (Unitization.inr (c0SumSingle D n 1)) ≠ 0) :
    HilbertRepresentation.{0, 0} (D n).1 where
  H := π.H
  ρ := (π.ρ.comp (Unitization.inrNonUnitalStarAlgHom ℂ _)).comp (c0SumSingleHom D n)
  nontrivial := π.nontrivial
  nondegenerate := by
    have hspan :
        Submodule.span ℂ (Set.range fun p :
          Unitization ℂ (c0Sum (fun n ↦ (D n).1)) × π.H ↦ π.ρ p.1 p.2) ≤
        Submodule.span ℂ (Set.range fun p : (D n).1 × π.H ↦
          π.ρ (Unitization.inr (c0SumSingle D n p.1)) p.2) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨z, x⟩, rfl⟩
      change π.ρ z x ∈ _
      rw [unitization_representation_factors_coordinate D π n hn z]
      exact Submodule.subset_span ⟨(unitizationCoordinate D n z, x), rfl⟩
    exact top_unique (π.nondegenerate.ge.trans (Submodule.topologicalClosure_mono hspan))
  irreducible := by
    intro W hW hInv
    apply π.irreducible W hW
    intro z x hx
    rw [unitization_representation_factors_coordinate D π n hn z]
    exact hInv (unitizationCoordinate D n z) x hx

/-- If [the selected component unit acts nontrivially in the original representation](hyp:hn),
[the restricted representation sends each component element to the operator obtained by
including that element in the unitized c₀ direct sum and applying the original representation](goal). -/
-- @node: unitizationSummandRepresentation_apply
lemma unitizationSummandRepresentation_apply (D : ℕ → BundledUnitalCStar)
    (π : HilbertRepresentation.{0, 0} (Unitization ℂ (c0Sum (fun n ↦ (D n).1)))) (n : ℕ)
    (hn : π.ρ (Unitization.inr (c0SumSingle D n 1)) ≠ 0) (a : (D n).1) :
    (unitizationSummandRepresentation D π n hn).ρ a =
      π.ρ (Unitization.inr (c0SumSingle D n a)) := rfl

/-- If [the selected component unit acts nontrivially in the original representation](hyp:hn),
[pulling the restricted component representation back along coordinate evaluation gives a
representation unitarily equivalent to the original one](goal). -/
-- @node: unitizationSummandRepresentation_pullback
lemma unitizationSummandRepresentation_pullback (D : ℕ → BundledUnitalCStar)
    (π : HilbertRepresentation.{0, 0} (Unitization ℂ (c0Sum (fun n ↦ (D n).1)))) (n : ℕ)
    (hn : π.ρ (Unitization.inr (c0SumSingle D n 1)) ≠ 0) :
    (pullbackRepresentation (unitizationCoordinate D n).toNonUnitalStarAlgHom
      (unitizationCoordinate_surjective D n)
      (unitizationSummandRepresentation D π n hn)).UnitaryEquivalent π := by
  refine ⟨LinearIsometryEquiv.refl ℂ π.H, ?_⟩
  intro z x
  change π.ρ (Unitization.inr (c0SumSingle D n (unitizationCoordinate D n z))) x = π.ρ z x
  rw [← unitization_representation_factors_coordinate D π n hn z]

/-- If [the selected component unit acts nontrivially in the original representation](hyp:hn),
[the restricted component representation has the same Hilbert space dimension as the
original representation](goal). -/
-- @node: unitizationSummandRepresentation_dimension
lemma unitizationSummandRepresentation_dimension (D : ℕ → BundledUnitalCStar)
    (π : HilbertRepresentation.{0, 0} (Unitization ℂ (c0Sum (fun n ↦ (D n).1)))) (n : ℕ)
    (hn : π.ρ (Unitization.inr (c0SumSingle D n 1)) ≠ 0) :
    hilbertDimension (unitizationSummandRepresentation D π n hn).H =
      hilbertDimension π.H := rfl

/-- [Every irreducible nondegenerate representation of the unitized c₀ direct sum either
annihilates the entire c₀ ideal or is unitarily equivalent to the coordinate pullback of an
irreducible nondegenerate representation of some component with the same Hilbert space
dimension](goal). -/
-- @node: unitization_representation_ideal_or_summand_pullback
lemma unitization_representation_ideal_or_summand_pullback (D : ℕ → BundledUnitalCStar)
    (π : HilbertRepresentation.{0, 0} (Unitization ℂ (c0Sum (fun n ↦ (D n).1)))) :
    (∀ x : c0Sum (fun n ↦ (D n).1), π.ρ (Unitization.inr x) = 0) ∨
      ∃ (n : ℕ) (σ : HilbertRepresentation.{0, 0} (D n).1),
        (pullbackRepresentation (unitizationCoordinate D n).toNonUnitalStarAlgHom
          (unitizationCoordinate_surjective D n) σ).UnitaryEquivalent π ∧
        hilbertDimension σ.H = hilbertDimension π.H := by
  rcases unitization_representation_ideal_or_unique_summand D π with hkill | ⟨n, hn, _⟩
  · exact Or.inl hkill
  · exact Or.inr ⟨n, unitizationSummandRepresentation D π n hn,
      unitizationSummandRepresentation_pullback D π n hn,
      unitizationSummandRepresentation_dimension D π n hn⟩

/-- For [a sequence of unital complex C*-algebras](hyp:D) and [a component index](hyp:n),
the [map from the component spectrum into the spectrum of the unitized c₀ direct sum](goal)
sends a unitary equivalence class of representations to its pullback along coordinate evaluation. -/
-- @node: unitizationSpectrumComponent
noncomputable def unitizationSpectrumComponent (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    Spectrum (D n).1 → Spectrum (Unitization ℂ (c0Sum (fun n ↦ (D n).1))) :=
  Quotient.map
    (pullbackRepresentation (unitizationCoordinate D n).toNonUnitalStarAlgHom
      (unitizationCoordinate_surjective D n))
    (fun _ _ h ↦ (pullbackRepresentation_unitaryEquivalent_iff
      (unitizationCoordinate D n).toNonUnitalStarAlgHom
      (unitizationCoordinate_surjective D n) _ _).mpr h)

/-- [Pullback along a fixed coordinate evaluation is injective on the component spectrum:
distinct unitary equivalence classes remain distinct in the spectrum of the unitized
c₀ direct sum](goal). -/
-- @node: unitizationSpectrumComponent_injective
lemma unitizationSpectrumComponent_injective (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    Function.Injective (unitizationSpectrumComponent D n) := by
  intro s t
  refine Quotient.inductionOn₂ s t ?_
  intro π σ h
  apply Quotient.sound
  exact (pullbackRepresentation_unitaryEquivalent_iff
    (unitizationCoordinate D n).toNonUnitalStarAlgHom
    (unitizationCoordinate_surjective D n) π σ).mp (Quotient.exact h)

/-- [Including a point of a component spectrum in the spectrum of the unitized c₀ direct sum
preserves its dimension weight](goal). -/
-- @node: unitizationSpectrumComponent_dimension
lemma unitizationSpectrumComponent_dimension (D : ℕ → BundledUnitalCStar) (n : ℕ)
    (t : Spectrum (D n).1) :
    dimensionWeight _ (unitizationSpectrumComponent D n t) = dimensionWeight (D n).1 t := by
  refine Quotient.inductionOn t ?_
  intro π
  exact pullbackRepresentation_hilbertDimension
    (unitizationCoordinate D n).toNonUnitalStarAlgHom
    (unitizationCoordinate_surjective D n) π

/-- If [an irreducible nondegenerate representation of the unitized c₀ direct sum does not
annihilate the c₀ ideal](hyp:hπ), [its unitary equivalence class is the image of a point in
the spectrum of some component under coordinate pullback](goal). -/
-- @node: unitization_spectrum_mem_component_of_not_kills_ideal
lemma unitization_spectrum_mem_component_of_not_kills_ideal (D : ℕ → BundledUnitalCStar)
    (π : HilbertRepresentation.{0, 0} (Unitization ℂ (c0Sum (fun n ↦ (D n).1))))
    (hπ : ¬ ∀ x : c0Sum (fun n ↦ (D n).1), π.ρ (Unitization.inr x) = 0) :
    ∃ (n : ℕ) (t : Spectrum (D n).1), unitizationSpectrumComponent D n t = Quotient.mk _ π := by
  obtain ⟨n, σ, hσ, _⟩ :=
    (unitization_representation_ideal_or_summand_pullback D π).resolve_left hπ
  exact ⟨n, Quotient.mk _ σ, Quotient.sound hσ⟩

end Papers.LiminaryCharacterization20261113
