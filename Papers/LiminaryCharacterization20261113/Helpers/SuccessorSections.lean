module

public import Papers.LiminaryCharacterization20261113.Helpers.Realization
public import Papers.LiminaryCharacterization20261113.Helpers.SuccessorSeparable

/-! # Full represented ranks on the tail of a unitization section

A nonzero scalar part makes late coordinate operators invertible. Thus a section
at the quotient character has the original dimension weight on all late components.
-/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Filter Helpers

/-- If [an algebra element is invertible](hyp:ha), then [its operator in any nondegenerate
Hilbert space representation is surjective](goal). -/
-- @node: representation_surjective_of_isUnit
lemma representation_surjective_of_isUnit {A : Type} [CStarAlgebra A]
    (π : HilbertRepresentation.{0, 0} A) {a : A} (ha : IsUnit a) :
    Function.Surjective (π.ρ a) := by
  obtain ⟨u, rfl⟩ := ha
  intro x
  refine ⟨π.ρ (↑(u⁻¹) : A) x, ?_⟩
  change (π.ρ (↑u : A) * π.ρ (↑(u⁻¹) : A)) x = x
  rw [← map_mul, Units.mul_inv, representation_map_one]
  rfl

/-- If [an algebra element is invertible](hyp:ha), then [its element weight at any spectrum
point equals the dimension of the corresponding representation](goal). -/
-- @node: elementWeight_eq_dimensionWeight_of_isUnit
lemma elementWeight_eq_dimensionWeight_of_isUnit {A : Type} [CStarAlgebra A]
    {a : A} (ha : IsUnit a) (t : Spectrum A) :
    elementWeight a t = dimensionWeight A t := by
  refine Quotient.inductionOn t ?_
  intro π
  change hilbertDimension ((LinearMap.range (π.ρ a).toLinearMap).topologicalClosure) =
    hilbertDimension π.H
  have ht : (⊤ : Submodule ℂ π.H).topologicalClosure = ⊤ :=
    top_unique (Submodule.le_topologicalClosure _)
  rw [LinearMap.range_eq_top_of_surjective _ (representation_surjective_of_isUnit π ha), ht]
  exact hilbertDimension_eq_of_equiv (Submodule.topEquiv : (⊤ : Submodule ℂ π.H) ≃ₗ[ℂ] π.H)

/-- [The element weight of a unitization element at a spectrum point from a component equals
the element weight of its coordinate in that component at the original point](goal). -/
-- @node: unitizationSpectrumComponent_elementWeight
lemma unitizationSpectrumComponent_elementWeight (D : ℕ → BundledUnitalCStar) (n : ℕ)
    (z : Unitization ℂ (c0Sum (fun n ↦ (D n).1))) (t : Spectrum (D n).1) :
    elementWeight z (unitizationSpectrumComponent D n t) =
      elementWeight (unitizationCoordinate D n z) t := by
  refine Quotient.inductionOn t ?_
  intro π
  rfl

/-- If [every component algebra is nonzero](hyp:hD) and [a unitization element has nonzero
scalar part](hyp:hz), then [outside finitely many components, its element weight at every
component spectrum point equals the dimension weight there](goal). -/
-- @node: unitization_elementWeight_eventually_full
lemma unitization_elementWeight_eventually_full (D : ℕ → BundledUnitalCStar)
    (hD : ∀ n, Nontrivial (D n).1)
    (z : Unitization ℂ (c0Sum (fun n ↦ (D n).1))) (hz : z.fst ≠ 0) :
    ∀ᶠ n in cofinite, ∀ t : Spectrum (D n).1,
      elementWeight z (unitizationSpectrumComponent D n t) =
        dimensionWeight _ (unitizationSpectrumComponent D n t) := by
  filter_upwards [unitizationCoordinate_eventually_isUnit D hD z hz] with n hn t
  rw [unitizationSpectrumComponent_elementWeight, unitizationSpectrumComponent_dimension]
  exact elementWeight_eq_dimensionWeight_of_isUnit hn t

/-- If [a unitization element is a local section at the scalar quotient character on a set
of spectrum points](hyp:hs), then [its scalar part is nonzero](goal). -/
-- @node: unitization_section_scalar_ne_zero
lemma unitization_section_scalar_ne_zero (D : ℕ → BundledUnitalCStar)
    {U : Set (Spectrum (Unitization ℂ (c0Sum (fun n ↦ (D n).1))))}
    {z : Unitization ℂ (c0Sum (fun n ↦ (D n).1))}
    (hs : LocalSection _ (Quotient.mk _ (characterRepresentation
      (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1))))) U z) : z.fst ≠ 0 := by
  intro hz
  have hzero : elementWeight z (Quotient.mk _ (characterRepresentation
      (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1))))) = 0 := by
    apply (elementWeight_eq_zero_iff_mem_algebraKernel _ _).mpr
    change (characterRepresentation (scalarQuotientCharacter _)).ρ z = 0
    ext x
    rw [characterRepresentation_scalar_action]
    change z.fst • x = 0
    rw [hz, zero_smul]
  have hpos := (hs.finiteSupport _ hs.neighborhood.2).1
  rw [hzero] at hpos
  exact lt_irrefl _ hpos

/-- If [every component algebra is nonzero](hyp:hD) and [a unitization element is a local
section at the scalar quotient character](hyp:hs), then [outside finitely many components,
its element weight at every component spectrum point equals the dimension weight there](goal). -/
-- @node: unitization_section_eventually_full
lemma unitization_section_eventually_full (D : ℕ → BundledUnitalCStar)
    (hD : ∀ n, Nontrivial (D n).1)
    {U : Set (Spectrum (Unitization ℂ (c0Sum (fun n ↦ (D n).1))))}
    {z : Unitization ℂ (c0Sum (fun n ↦ (D n).1))}
    (hs : LocalSection _ (Quotient.mk _ (characterRepresentation
      (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1))))) U z) :
    ∀ᶠ n in cofinite, ∀ t : Spectrum (D n).1,
      elementWeight z (unitizationSpectrumComponent D n t) =
        dimensionWeight _ (unitizationSpectrumComponent D n t) :=
  unitization_elementWeight_eventually_full D hD z (unitization_section_scalar_ne_zero D hs)


/-- If [a character takes a nonzero value on an algebra element](hyp:ha), then [the element
weight at the character's representation equals its dimension weight](goal). -/
-- @node: elementWeight_character_eq_dimension_of_ne_zero
lemma elementWeight_character_eq_dimension_of_ne_zero {A : Type} [CStarAlgebra A]
    (χ : A →⋆ₐ[ℂ] ℂ) {a : A} (ha : χ a ≠ 0) :
    elementWeight a (Quotient.mk _ (characterRepresentation χ)) =
      dimensionWeight A (Quotient.mk _ (characterRepresentation χ)) := by
  let π := characterRepresentation χ
  have hsurj : Function.Surjective (π.ρ a) := by
    intro x
    refine ⟨(χ a)⁻¹ • x, ?_⟩
    rw [characterRepresentation_scalar_action, smul_smul, mul_inv_cancel₀ ha, one_smul]
  change hilbertDimension ((LinearMap.range (π.ρ a).toLinearMap).topologicalClosure) =
    hilbertDimension π.H
  have ht : (⊤ : Submodule ℂ π.H).topologicalClosure = ⊤ :=
    top_unique (Submodule.le_topologicalClosure _)
  rw [LinearMap.range_eq_top_of_surjective _ hsurj, ht]
  exact hilbertDimension_eq_of_equiv (Submodule.topEquiv : (⊤ : Submodule ℂ π.H) ≃ₗ[ℂ] π.H)

/-- If [every component algebra is nonzero](hyp:hD) and [a unitization element is a local
section on a set containing the scalar quotient character](hyp:hs), then [there is an open
neighborhood of that character inside the set on which the element weight equals the
dimension weight at every point](goal). -/
-- @node: unitization_section_full_neighborhood
lemma unitization_section_full_neighborhood (D : ℕ → BundledUnitalCStar)
    (hD : ∀ n, Nontrivial (D n).1)
    {U : Set (Spectrum (Unitization ℂ (c0Sum (fun n ↦ (D n).1))))}
    {z : Unitization ℂ (c0Sum (fun n ↦ (D n).1))}
    (hs : LocalSection _ (Quotient.mk _ (characterRepresentation
      (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1))))) U z) :
    ∃ V : Set (Spectrum (Unitization ℂ (c0Sum (fun n ↦ (D n).1)))),
      IsOpen V ∧ V ⊆ U ∧
      Quotient.mk _ (characterRepresentation
        (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1)))) ∈ V ∧
      ∀ t ∈ V, elementWeight z t = dimensionWeight _ t := by
  classical
  let s : Set ℕ := {n | ¬ ∀ t : Spectrum (D n).1,
    elementWeight z (unitizationSpectrumComponent D n t) =
      dimensionWeight _ (unitizationSpectrumComponent D n t)}
  have hfin : s.Finite := eventually_cofinite.mp (unitization_section_eventually_full D hD hs)
  let W := ⋂ n ∈ s, (Set.range (unitizationSpectrumComponent D n))ᶜ
  have hW : IsOpen W := hfin.isOpen_biInter fun n _ ↦
    (unitizationSpectrumComponent_isClopen_range D n).isClosed.isOpen_compl
  have hinfty : Quotient.mk _ (characterRepresentation
      (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1)))) ∈ W := by
    refine Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mpr fun _ ↦ ?_
    rintro ⟨t, ht⟩
    exact unitizationSpectrumComponent_ne_character D n t ht
  refine ⟨U ∩ W, hs.neighborhood.1.inter hW, inter_subset_left,
    ⟨hs.neighborhood.2, hinfty⟩, ?_⟩
  intro t ht
  rcases unitization_spectrum_character_or_component D t with h | ⟨n, y, hy⟩
  · subst t
    exact elementWeight_character_eq_dimension_of_ne_zero _
      (unitization_section_scalar_ne_zero D hs)
  · have hn : n ∉ s := by
      intro hn
      exact (Set.mem_iInter.mp (Set.mem_iInter.mp ht.2 n) hn) ⟨y, hy⟩
    exact hy ▸ (not_not.mp hn) y

/-- Suppose [an algebra element is a local section at a spectrum point on a set](hyp:hs),
[another set is open](hyp:hV), [the point belongs to that open set](hyp:ht), and [the element
weight equals the dimension weight throughout that open set](hyp:hfull). Then [the point's
Pedersen rank is at most the section rank on the original set](goal). -/
-- @node: pointPedersenRank_le_sectionRank_of_full_neighborhood
lemma pointPedersenRank_le_sectionRank_of_full_neighborhood
    {A : Type} [NonUnitalCStarAlgebra A] {t : Spectrum A}
    {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a)
    {V : Set (Spectrum A)} (hV : IsOpen V) (ht : t ∈ V)
    (hfull : ∀ s ∈ V, elementWeight a s = dimensionWeight A s) :
    pointPedersenRank t ≤ sectionRank U a := by
  have hU : IsOpen U := hs.neighborhood.1
  have htU : t ∈ U := hs.neighborhood.2
  have hpos : ∀ s : U, 0 < elementWeight a s.1 :=
    fun s ↦ (hs.finiteSupport s.1 s.2).1
  have heq : (fun s : V ↦ elementWeight a s.1) =
      (fun s : V ↦ dimensionWeight A s.1) := funext fun s ↦ hfull s.1 s.2
  have hrank : pointRank (elementWeight a) t = pointPedersenRank t := by
    rw [← pointRank_open_restriction (elementWeight a) V hV ⟨t, ht⟩,
      heq, pointRank_open_restriction (dimensionWeight A) V hV ⟨t, ht⟩]
    rfl
  rw [← hrank, ← pointRank_open_restriction (elementWeight a) U hU ⟨t, htU⟩]
  change pointRank (fun s : U ↦ elementWeight a s.1) _ ≤
    spaceRank (fun s : U ↦ elementWeight a s.1)
  rw [spaceRank_eq_iSup_of_positive (fun s : U ↦ elementWeight a s.1) hpos]
  exact Ordinal.le_iSup (fun s : U ↦ pointRank (fun y : U ↦ elementWeight a y.1) s)
    ⟨t, htU⟩

/-- If [every component algebra is nonzero](hyp:hD) and [the unitization of their c₀ sum is
of type I](hyp:hA), then [the Pedersen rank at its scalar quotient character is at most
the Fell rank at that character](goal). -/
-- @node: unitization_pointPedersenRank_le_pointFellRank
lemma unitization_pointPedersenRank_le_pointFellRank (D : ℕ → BundledUnitalCStar)
    (hD : ∀ n, Nontrivial (D n).1)
    (hA : IsTypeI (Unitization ℂ (c0Sum (fun n ↦ (D n).1)))) :
    (pointPedersenRank (Quotient.mk _ (characterRepresentation
      (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1))))): WithTop Ordinal) ≤
      pointFellRank hA (Quotient.mk _ (characterRepresentation
        (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1))))) := by
  refine le_iInf fun U ↦ le_iInf fun a ↦ le_iInf fun hs ↦ ?_
  obtain ⟨V, hV, _, ht, hfull⟩ := unitization_section_full_neighborhood D hD hs
  exact WithTop.coe_le_coe.mpr
    (pointPedersenRank_le_sectionRank_of_full_neighborhood hs hV ht hfull)


/-- If [the recursive choices are nondecreasing, lie below each positive countable stage,
and have successor heights cofinal in that stage](hyp:hβ), [the stage ordinal is positive](hyp:hpos),
[that ordinal is countable](hyp:hα), and [the realization algebra at that stage is of
type I](hyp:hA), then [the Pedersen rank at its distinguished point is at most the Fell rank
at that point](goal). -/
-- @node: realization_pointPedersenRank_le_pointFellRank
lemma realization_pointPedersenRank_le_pointFellRank
    (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)
    {α : Ordinal.{1}} (hpos : 0 < α) (hα : α < omegaOne)
    (hA : IsTypeI (realizationAlgebra β hβ α).1) :
    (pointPedersenRank (distinguishedPoint hβ α) : WithTop Ordinal) ≤
      pointFellRank hA (distinguishedPoint hβ α) := by
  have hD (n : ℕ) :
      Nontrivial (matrixUnitalAlgebra (realizationAlgebra β hβ (β α n)) 2).1 := by
    have : Nontrivial (realizationAlgebra β hβ (β α n)).1 :=
      realizationAlgebra_nontrivial β hβ (β α n)
    change Nontrivial (CStarMatrix (Fin 2) (Fin 2) (realizationAlgebra β hβ (β α n)).1)
    infer_instance
  let P : PointedUnitalCStar → Prop := fun p ↦
    ∀ hA : IsTypeI p.1.1,
      (pointPedersenRank (Quotient.mk _ (characterRepresentation p.2)) : WithTop Ordinal) ≤
        pointFellRank hA (Quotient.mk _ (characterRepresentation p.2))
  revert hA
  change P (pointedRealization β hβ α)
  rw [pointedRealization_positive β hβ hpos hα]
  intro hA
  exact unitization_pointPedersenRank_le_pointFellRank _ hD hA

end Papers.LiminaryCharacterization20261113



