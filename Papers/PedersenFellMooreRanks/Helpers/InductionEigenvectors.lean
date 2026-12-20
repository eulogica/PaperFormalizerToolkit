module
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupModels
public import Papers.PedersenFellMooreRanks.Helpers.CommonEigencharacters

/-!
# Actual character eigenvectors in little-group induction

The vector supported on the identity H-coset has the prescribed B-character and is nonzero
when the inducing carrier is nonzero. Unitary equivalence preserves liesOver, so this property
passes correctly to the selected representative of an irreducible class.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open Set
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)

/-- For [a finite group](hyp:F), [a subgroup](hyp:H), [its unitary representation](hyp:σ), and
[a vector in its representation space](hyp:v), the [identity-coset vector](goal) is formed by
[assigning the inverse subgroup operator applied to the vector on the subgroup and zero
elsewhere](step:1), then [regarding this function as a covariant vector](step:2). -/
noncomputable def littleGroupCosetVector (H : Subgroup F) (σ : GroupUnitaryRepresentation H)
    (v : σ.H) : inducedCovariantSpace F H σ := by
  classical
  let f : lp (fun _ : F ↦ σ.H) 2 :=
    ⟨fun a ↦ if ha : a ∈ H then σ.op (⟨a, ha⟩ : H)⁻¹ v else 0, Memℓp.all _⟩
  refine ⟨f, (mem_inducedCovariantSpace_iff F H σ f).mpr ?_⟩
  intro a h
  by_cases ha : a ∈ H
  · have hah : a * h.1 ∈ H := H.mul_mem ha h.2
    change (if _ : a * h.1 ∈ H then _ else _) = σ.op h⁻¹ (if _ : a ∈ H then _ else _)
    simp only [dif_pos hah, dif_pos ha]
    have heq : (⟨a * h.1, hah⟩ : H)⁻¹ = h⁻¹ * (⟨a, ha⟩ : H)⁻¹ := by
      apply Subtype.ext
      exact mul_inv_rev _ _
    exact (congrArg (fun k : H ↦ σ.op k v) heq).trans
      (congrArg (fun T : σ.H →L[ℂ] σ.H ↦ T v) (σ.map_mul _ _))
  · have hah : a * h.1 ∉ H := by
      intro hah
      exact ha (by simpa [mul_assoc] using H.mul_mem hah (H.inv_mem h.2))
    change (if _ : a * h.1 ∈ H then _ else _) = σ.op h⁻¹ (if _ : a ∈ H then _ else _)
    simp only [dif_neg hah, dif_neg ha, map_zero]

/-- [The identity-coset vector at a group element equals its inverse representation operator
applied to the original vector if the element belongs to the subgroup, and zero otherwise](goal). -/
lemma littleGroupCosetVector_apply (H : Subgroup F) (σ : GroupUnitaryRepresentation H)
    (v : σ.H) (a : F) :
    (littleGroupCosetVector F H σ v).1 a =
      @dite σ.H (a ∈ H) (Classical.propDecidable _)
        (fun ha ↦ σ.op (⟨a, ha⟩ : H)⁻¹ v) (fun _ ↦ 0) := rfl

/-- [The identity-coset vector evaluated at the identity equals the original vector](goal). -/
lemma littleGroupCosetVector_at_one (H : Subgroup F) (σ : GroupUnitaryRepresentation H)
    (v : σ.H) : (littleGroupCosetVector F H σ v).1 1 = v := by
  rw [littleGroupCosetVector_apply, dif_pos H.one_mem]
  have h1 : (⟨(1 : F), H.one_mem⟩ : H)⁻¹ = 1 := by ext; simp
  rw [h1, σ.map_one]
  rfl

/-- If [the inducing representation space is nontrivial](hyp:hσ) and [the subgroup fixes the
character](hyp:hH), [the induced representation has a nonzero vector on which every element
of the abelian group acts by multiplication by its character value](goal). -/
lemma littleGroupInduction_has_eigenvector (x : SemidirectCharacters B F φ)
    (H : Subgroup F) (σ : GroupUnitaryRepresentation H) (hσ : Nontrivial σ.H)
    (hH : H ≤ semidirectStabilizer B F φ x) :
    ∃ ξ : (littleGroupInduction B F φ x H σ hH).H, ξ ≠ 0 ∧
      ∀ b : B, (littleGroupInduction B F φ x H σ hH).op (SemidirectProduct.inl b) ξ =
        (x b : ℂ) • ξ := by
  let := hσ
  obtain ⟨v, hv⟩ := exists_ne (0 : σ.H)
  let ξ := littleGroupCosetVector F H σ v
  refine ⟨ξ, ?_, ?_⟩
  · intro hzero
    have hval := congrArg (fun ξ : inducedCovariantSpace F H σ ↦ ξ.1 1) hzero
    exact hv ((littleGroupCosetVector_at_one F H σ v).symm.trans hval)
  · intro b
    apply Subtype.ext
    apply lp.ext
    funext a
    have hR := (Classical.choose_spec (littleGroupAction_exists B F φ x H σ hH)).2.2
      (SemidirectProduct.inl b) ξ a
    change (Classical.choose (littleGroupAction_exists B F φ x H σ hH)
      (SemidirectProduct.inl b) ξ).1 a = (x b : ℂ) • ξ.1 a
    rw [hR]
    change (x (φ.1 a⁻¹ b) : ℂ) • ξ.1 ((1 : F)⁻¹ * a) = (x b : ℂ) • ξ.1 a
    simp only [inv_one, one_mul]
    by_cases ha : a ∈ H
    · have hfix := hH ha
      have hval := congrArg (fun χ : SemidirectCharacters B F φ ↦ χ b) hfix
      have hx := Classical.choose_spec (dualAction_exists B F φ) a x b
      change (dualAction B F φ a x) b = x b at hval
      have hx' : (dualAction B F φ a x) b = x (φ.1 a⁻¹ b) := hx
      exact congrArg (fun c : Circle ↦ (c : ℂ) • ξ.1 a) (hx'.symm.trans hval)
    · have hξzero : ξ.1 a = 0 := by
        change (littleGroupCosetVector F H σ v).1 a = 0
        rw [littleGroupCosetVector_apply, dif_neg ha]
      rw [hξzero, smul_zero, smul_zero]

omit [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [DiscreteTopology F] [Finite F] in
/-- If [two irreducible representations are unitarily equivalent](hyp:h) and [the first has
a nonzero vector transforming according to a given abelian-group character](hyp:hx),
[the second has such a vector for the same character](goal). -/
lemma liesOver_of_unitaryEquivalent
    (π ρ : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (h : GroupRepresentationUnitaryEquivalent (SemidirectGroup B F φ) π.1 ρ.1)
    (x : SemidirectCharacters B F φ) (hx : liesOver B F φ π x) : liesOver B F φ ρ x := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨ξ, hξ, hχ⟩ := hx
  refine ⟨U ξ, ?_, ?_⟩
  · intro hz
    exact hξ (U.injective (hz.trans (map_zero U).symm))
  · intro b
    exact (hU (SemidirectProduct.inl b) ξ).symm.trans
      ((congrArg U (hχ b)).trans (map_smul U (x b : ℂ) ξ))

omit [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [DiscreteTopology F] [Finite F] in
/-- [The unitary-equivalence class of an irreducible representation lies over a character
exactly when the representation itself has a nonzero vector transforming according to
that character under the abelian group](goal). -/
lemma classLiesOver_mk_iff
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (x : SemidirectCharacters B F φ) :
    classLiesOver B F φ (Quotient.mk _ π) x ↔ liesOver B F φ π x := by
  have h : GroupRepresentationUnitaryEquivalent (SemidirectGroup B F φ)
      (Quotient.out (Quotient.mk (irreducibleGroupRepresentationSetoid _) π)).1 π.1 :=
    @Quotient.exact _ (irreducibleGroupRepresentationSetoid (SemidirectGroup B F φ)) _ _
      (Quotient.out_eq (Quotient.mk _ π))
  exact ⟨fun hx ↦ liesOver_of_unitaryEquivalent B F φ _ π h x hx,
    fun hx ↦ liesOver_of_unitaryEquivalent B F φ π _
      (groupRepresentationUnitaryEquivalent_symm _ h) x hx⟩

end Papers.PedersenFellMooreRanks
