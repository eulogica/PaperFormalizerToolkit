module
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectOrbitTopology
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Full character weight decomposition of finite dimensional unitary representations

The arbitrary representation clauses include the zero Hilbert space. Nontriviality
is used only when extracting an eigenvector in a nonzero orthogonal complement.
-/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
universe u
namespace Papers.PedersenFellMooreRanks.CharacterWeightDecomposition
open Set
open scoped InnerProductSpace

section Abelian
variable {B : Type u} [CommGroup B] [TopologicalSpace B]

/-- For [a unitary representation of an abelian group](hyp:π) and [a continuous
circle-valued character of that group](hyp:χ), the [character weight space](goal)
is the complex vector subspace of vectors on which every group element acts by
multiplication by its character value. -/
def characterWeightSpace (π : GroupUnitaryRepresentation B) (χ : PontryaginDual B) :
    Submodule ℂ π.H where
  carrier := {v | ∀ b, π.op b v = (χ b : ℂ) • v}
  zero_mem' := by simp
  add_mem' := by intro v w hv hw b; rw [map_add, hv b, hw b, smul_add]
  smul_mem' := by intro c v hv b; rw [map_smul, hv b, smul_comm]

/-- In [a unitary representation of an abelian group](hyp:π), for [a group
element](hyp:b), [the adjoint of its operator equals the operator of its inverse](goal). -/
lemma operator_star (π : GroupUnitaryRepresentation B) (b : B) :
    star (π.op b) = π.op b⁻¹ := by
  calc
    star (π.op b) = star (π.op b) * 1 := by simp
    _ = star (π.op b) * (π.op b * π.op b⁻¹) := by
      rw [← π.map_mul, mul_inv_cancel, π.map_one]
    _ = (star (π.op b) * π.op b) * π.op b⁻¹ := by rw [mul_assoc]
    _ = π.op b⁻¹ := by rw [(π.isUnitary b).1, one_mul]

-- @node: helper:character-weight-spaces-orthogonal
/-- For [a unitary representation of an abelian group](hyp:π), [the character
weight spaces form an orthogonal family: vectors belonging to distinct characters
have zero inner product](goal). -/
lemma weightSpaces_orthogonal (π : GroupUnitaryRepresentation B) :
    OrthogonalFamily ℂ (fun χ : PontryaginDual B ↦ characterWeightSpace π χ)
      (fun χ ↦ (characterWeightSpace π χ).subtypeₗᵢ) := by
  apply OrthogonalFamily.of_pairwise
  intro χ ψ hχψ v hv w hw
  obtain ⟨b, hb⟩ : ∃ b, (χ b : ℂ) ≠ (ψ b : ℂ) := by
    by_contra h
    apply hχψ
    ext b
    exact not_exists_not.mp h b
  have hinner : (ψ b : ℂ) * inner ℂ v w = (χ b : ℂ) * inner ℂ v w := by
    calc
      _ = inner ℂ v (π.op b w) := by rw [hw b, inner_smul_right]
      _ = inner ℂ (star (π.op b) v) w := by
        rw [ContinuousLinearMap.star_eq_adjoint]
        exact (ContinuousLinearMap.adjoint_inner_left (π.op b) w v).symm
      _ = _ := by
        rw [operator_star, hv b⁻¹, inner_smul_left, map_inv,
          Circle.coe_inv_eq_conj, Complex.conj_conj]
  exact inner_eq_zero_symm.mp ((mul_eq_mul_right_iff.mp hinner).resolve_left (Ne.symm hb))

variable [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B]

-- @node: helper:character-weight-spaces-span
/-- For [a finite-dimensional unitary representation of a locally compact Hausdorff
abelian group](hyp:π), [the character weight spaces together span the entire
representation space](goal). -/
lemma weightSpaces_iSup_eq_top (π : GroupUnitaryRepresentation B)
    [FiniteDimensional ℂ π.H] : (⨆ χ, characterWeightSpace π χ) = ⊤ := by
  classical
  let W := ⨆ χ, characterWeightSpace π χ
  have hW : ∀ b : B, ∀ v, v ∈ W → π.op b v ∈ W := by
    intro b v hv
    refine Submodule.iSup_induction (fun χ ↦ characterWeightSpace π χ)
      (motive := fun v ↦ π.op b v ∈ W) hv (fun χ v hv ↦ ?_) ?_ (fun v w ihv ihw ↦ ?_)
    ·
      rw [hv b]
      exact W.smul_mem _ ((le_iSup (fun χ ↦ characterWeightSpace π χ) χ) hv)
    · simp
    · simpa only [map_add] using W.add_mem ihv ihw
  have hWi : ∀ b : B, ∀ v, v ∈ Wᗮ → π.op b v ∈ Wᗮ := by
    intro b v hv
    apply (Submodule.mem_orthogonal _ _).2
    intro w hw
    rw [← ContinuousLinearMap.adjoint_inner_left (π.op b) v w,
      ← ContinuousLinearMap.star_eq_adjoint, operator_star]
    exact hv _ (hW b⁻¹ w hw)
  apply Submodule.orthogonal_eq_bot_iff.mp
  by_contra hne
  let : Nontrivial Wᗮ := Submodule.nontrivial_iff_ne_bot.mpr hne
  let πW : GroupUnitaryRepresentation B :=
    restrictUnitary
      (invariantSubspaceRepresentation π ⊤ Wᗮ (fun b v hv ↦ hWi b.1 v hv))
      (Subgroup.topEquiv.symm.toMonoidHom)
      (continuous_id.subtype_mk (fun _ ↦ Subgroup.mem_top _))
  let : FiniteDimensional ℂ πW.H := inferInstanceAs (FiniteDimensional ℂ Wᗮ)
  let : Nontrivial πW.H := inferInstanceAs (Nontrivial Wᗮ)
  obtain ⟨χ, v, hv, hχ⟩ := abelianUnitary_exists_eigencharacter πW
  let v' : Wᗮ := v
  have hvχ : v'.1 ∈ characterWeightSpace π χ := by
    intro b
    exact congrArg (fun v : πW.H ↦ (show Wᗮ from v).1) (hχ b)
  have hvW : v'.1 ∈ W := (le_iSup (fun χ ↦ characterWeightSpace π χ) χ) hvχ
  have hz : v'.1 = 0 := by
    have hm : v'.1 ∈ W ⊓ Wᗮ := ⟨hvW, v'.2⟩
    simpa only [W.inf_orthogonal_eq_bot, Submodule.mem_bot] using hm
  exact hv (Subtype.ext hz)

-- @node: helper:character-weight-spaces-internal-direct-sum
/-- For [a finite-dimensional unitary representation of a locally compact Hausdorff
abelian group](hyp:π), [the representation space is the internal direct sum of its
character weight spaces: every vector has a unique finite decomposition into
vectors from distinct weight spaces](goal). -/
lemma weightSpaces_isInternal (π : GroupUnitaryRepresentation B)
    [FiniteDimensional ℂ π.H] : DirectSum.IsInternal (characterWeightSpace π) := by
  classical
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (weightSpaces_orthogonal π).independent (weightSpaces_iSup_eq_top π)

end Abelian
section Semidirect
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)

omit [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B]
  [SecondCountableTopology B] [DiscreteTopology F] [Finite F] in
/-- For an abelian topological group, a topological group acting on it,
a continuous action by automorphisms, and [a unitary representation of the
resulting semidirect product](hyp:π), [the weight spaces for distinct characters
of the abelian subgroup are mutually orthogonal](goal). -/
lemma semidirect_weightSpaces_orthogonal
    (π : GroupUnitaryRepresentation (SemidirectGroup B F φ)) :
    OrthogonalFamily ℂ (fun χ ↦ semidirectCharacterWeightSpace B F φ π χ)
      (fun χ ↦ (semidirectCharacterWeightSpace B F φ π χ).subtypeₗᵢ) := by
  let i : B →* SemidirectGroup B F φ := SemidirectProduct.inl
  have hi : Continuous i := by
    rw [continuous_induced_rng (f := fun g : SemidirectGroup B F φ ↦ (g.left, g.right))]
    exact continuous_id.prodMk continuous_const
  exact weightSpaces_orthogonal (restrictUnitary π i hi)

-- @node: helper:semidirect-character-weight-decomposition
omit [SecondCountableTopology B] [DiscreteTopology F] [Finite F] in
/-- For a locally compact Hausdorff abelian group, a topological group
with a continuous action on the abelian group by automorphisms, and
[a finite-dimensional unitary representation of their semidirect product](hyp:π),
[the representation space is the internal direct sum of the character weight
spaces of the abelian subgroup](goal). -/
lemma semidirect_weightSpaces_isInternal
    (π : GroupUnitaryRepresentation (SemidirectGroup B F φ))
    [FiniteDimensional ℂ π.H] :
    DirectSum.IsInternal (semidirectCharacterWeightSpace B F φ π) := by
  let i : B →* SemidirectGroup B F φ := SemidirectProduct.inl
  have hi : Continuous i := by
    rw [continuous_induced_rng (f := fun g : SemidirectGroup B F φ ↦ (g.left, g.right))]
    exact continuous_id.prodMk continuous_const
  let πB := restrictUnitary π i hi
  let : FiniteDimensional ℂ πB.H := inferInstanceAs (FiniteDimensional ℂ π.H)
  exact weightSpaces_isInternal πB

-- @node: helper:semidirect-character-weight-transport-equivalence
/-- Given [a second-countable locally compact Hausdorff abelian group](hyp:B),
[a finite discrete group](hyp:F), [a continuous action by automorphisms](hyp:φ),
[a unitary representation of their semidirect product](hyp:π), [a character of
the abelian group](hyp:χ), and [an element of the finite group](hyp:f), the
[linear equivalence from the character's weight space to the translated character's
weight space](goal) applies the representing operator of that group element;
its inverse applies the operator of the inverse element. -/
def semidirect_weightSpaceEquiv
    (π : GroupUnitaryRepresentation (SemidirectGroup B F φ))
    (χ : SemidirectCharacters B F φ) (f : F) :
    semidirectCharacterWeightSpace B F φ π χ ≃ₗ[ℂ]
      semidirectCharacterWeightSpace B F φ π (f • χ) where
  toFun v := ⟨π.op (SemidirectProduct.inr f) v,
    semidirect_weight_translate B F φ π χ v v.2 f⟩
  invFun v := ⟨π.op (SemidirectProduct.inr f⁻¹) v, by
    change ∀ b, π.op (SemidirectProduct.inl b) (π.op (SemidirectProduct.inr f⁻¹) v) =
      (χ b : ℂ) • π.op (SemidirectProduct.inr f⁻¹) v
    simpa only [inv_smul_smul] using
      semidirect_weight_translate B F φ π (f • χ) v v.2 f⁻¹⟩
  left_inv v := by
    apply Subtype.ext
    have hprod : (SemidirectProduct.inr f⁻¹ : SemidirectGroup B F φ) *
        SemidirectProduct.inr f = 1 := by simp
    exact (congrArg (fun T : π.H →L[ℂ] π.H ↦ T v)
      (π.map_mul (SemidirectProduct.inr f⁻¹) (SemidirectProduct.inr f))).symm.trans
        (congrArg (fun g : SemidirectGroup B F φ ↦ π.op g v) hprod |>.trans
          (congrArg (fun T : π.H →L[ℂ] π.H ↦ T v) π.map_one))
  right_inv v := by
    apply Subtype.ext
    have hprod : (SemidirectProduct.inr f : SemidirectGroup B F φ) *
        SemidirectProduct.inr f⁻¹ = 1 := by simp
    exact (congrArg (fun T : π.H →L[ℂ] π.H ↦ T v)
      (π.map_mul (SemidirectProduct.inr f) (SemidirectProduct.inr f⁻¹))).symm.trans
        (congrArg (fun g : SemidirectGroup B F φ ↦ π.op g v) hprod |>.trans
          (congrArg (fun T : π.H →L[ℂ] π.H ↦ T v) π.map_one))
  map_add' v w := by apply Subtype.ext; exact map_add _ _ _
  map_smul' c v := by apply Subtype.ext; exact map_smul _ _ _

-- @node: helper:semidirect-character-weight-orbit-dimension
/-- For a second-countable locally compact Hausdorff abelian group,
a finite discrete group, a continuous action by automorphisms,
[a unitary representation of their semidirect product](hyp:π), [a character](hyp:χ),
and [an element of the finite group](hyp:f), [the weight spaces of the character
and its translate have equal complex dimensions as measured by finite rank](goal). -/
lemma semidirect_weightSpace_finrank_orbit
    (π : GroupUnitaryRepresentation (SemidirectGroup B F φ))
    (χ : SemidirectCharacters B F φ) (f : F) :
    Module.finrank ℂ (semidirectCharacterWeightSpace B F φ π χ) =
      Module.finrank ℂ (semidirectCharacterWeightSpace B F φ π (f • χ)) :=
  (semidirect_weightSpaceEquiv B F φ π χ f).finrank_eq

omit [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B]
  [SecondCountableTopology B] [DiscreteTopology F] [Finite F] in
/-- For an abelian topological group, a topological group,
a continuous action by automorphisms, [an irreducible unitary representation
of their semidirect product](hyp:π), and [a character of the abelian group](hyp:χ),
[the character's weight space is nonzero if and only if the representation lies
over that character, meaning that a nonzero vector transforms according to it](goal). -/
lemma weightSpace_ne_bot_iff_liesOver
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (χ : SemidirectCharacters B F φ) :
    semidirectCharacterWeightSpace B F φ π.1 χ ≠ ⊥ ↔ liesOver B F φ π χ := by
  constructor
  · intro h
    obtain ⟨v, hv, hne⟩ := (semidirectCharacterWeightSpace B F φ π.1 χ).ne_bot_iff.mp h
    exact ⟨v, hne, hv⟩
  · exact semidirectCharacterWeightSpace_ne_bot B F φ π χ

-- @node: helper:semidirect-character-weights-exact-orbit
/-- For a second-countable locally compact Hausdorff abelian group,
a finite discrete group, a continuous action by automorphisms,
and [a finite-dimensional irreducible unitary representation of their semidirect
product](hyp:π), choose [a character of the abelian group](hyp:χ) such that
[the representation lies over it](hyp:hχ). For [any other character](hyp:ψ),
[the representation lies over that character if and only if it belongs to the
finite group's orbit of the chosen character](goal). -/
lemma semidirect_liesOver_iff_orbit_of_finiteDimensional
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    [FiniteDimensional ℂ π.1.H] (χ : SemidirectCharacters B F φ)
    (hχ : liesOver B F φ π χ) (ψ : SemidirectCharacters B F φ) :
    liesOver B F φ π ψ ↔ ∃ f : F, ψ = f • χ := by
  constructor
  · intro hψ
    by_contra hno
    obtain ⟨v, hv, hvχ⟩ := hχ
    obtain ⟨w, hw, hwψ⟩ := hψ
    have hspan : Submodule.span ℂ (Set.range (fun f : F ↦
        π.1.op (SemidirectProduct.inr f) v)) = ⊤ :=
      semidirect_irreducible_span_eigenvector φ.1 π.1.toAlgebraicRepresentation
        (toAlgebraicRepresentation_isIrreducible π.1 π.2) v hv (fun b ↦ (χ b : ℂ)) hvχ
    have hzero (f : F) : inner ℂ w (π.1.op (SemidirectProduct.inr f) v) = 0 := by
      have hne : ψ ≠ f • χ := fun he ↦ hno ⟨f, he⟩
      exact ((semidirect_weightSpaces_orthogonal B F φ π.1).isOrtho hne).inner_eq
        hwψ (semidirect_weight_translate B F φ π.1 χ v hvχ f)
    have hzero' (z : π.1.H) (hz : z ∈ Submodule.span ℂ
        (Set.range (fun f : F ↦ π.1.op (SemidirectProduct.inr f) v))) :
        inner ℂ w z = 0 := by
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨f, rfl⟩ := hz; exact hzero f
      | zero => simp
      | add z t hz ht ihz iht => simp only [inner_add_right, ihz, iht, add_zero]
      | smul c z hz ih => simp only [inner_smul_right, ih, mul_zero]
    exact hw (inner_self_eq_zero.mp (hzero' w (by rw [hspan]; trivial)))
  · rintro ⟨f, rfl⟩
    exact semidirect_liesOver_orbit B F φ π χ hχ f

-- @node: helper:semidirect-character-weights-one-orbit
/-- For a second-countable locally compact Hausdorff abelian group,
a finite discrete group, a continuous action by automorphisms,
and [a finite-dimensional irreducible unitary representation of their semidirect
product](hyp:π), [there is a character whose orbit under the finite group consists
exactly of all characters with nonzero weight spaces](goal). -/
lemma semidirect_nonzero_weightSpaces_exactly_one_orbit
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    [FiniteDimensional ℂ π.1.H] :
    ∃ χ : SemidirectCharacters B F φ, ∀ ψ,
      semidirectCharacterWeightSpace B F φ π.1 ψ ≠ ⊥ ↔ ∃ f : F, ψ = f • χ := by
  obtain ⟨χ, hχ⟩ := semidirect_irreducible_liesOver_of_finiteDimensional B F φ π
  exact ⟨χ, fun ψ ↦ (weightSpace_ne_bot_iff_liesOver B F φ π ψ).trans
    (semidirect_liesOver_iff_orbit_of_finiteDimensional B F φ π χ hχ ψ)⟩

-- @node: helper:semidirect-irreducible-lies-over-exact-orbit
/-- For a second-countable locally compact Hausdorff abelian group,
a finite discrete group, a continuous action by automorphisms,
and [an irreducible unitary representation of their semidirect product](hyp:π),
choose [a character of the abelian group](hyp:χ) such that [the representation lies
over it](hyp:hχ). For [another character](hyp:ψ), [the representation lies over it
if and only if it is a translate of the chosen character by the finite group](goal). -/
lemma semidirect_liesOver_iff_orbit
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (χ : SemidirectCharacters B F φ) (hχ : liesOver B F φ π χ)
    (ψ : SemidirectCharacters B F φ) :
    liesOver B F φ π ψ ↔ ∃ f : F, ψ = f • χ := by
  let : FiniteDimensional ℂ π.1.H := semidirectGroup_moore B F φ π
  exact semidirect_liesOver_iff_orbit_of_finiteDimensional B F φ π χ hχ ψ

-- @node: helper:semidirect-irreducible-nonzero-weights-one-orbit
/-- For a second-countable locally compact Hausdorff abelian group,
a finite discrete group, a continuous action by automorphisms,
and [an irreducible unitary representation of their semidirect product](hyp:π),
[there is a character whose orbit under the finite group consists exactly of
the characters with nonzero weight spaces](goal). -/
lemma semidirect_irreducible_nonzero_weights_exactly_one_orbit
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ)) :
    ∃ χ : SemidirectCharacters B F φ, ∀ ψ,
      semidirectCharacterWeightSpace B F φ π.1 ψ ≠ ⊥ ↔ ∃ f : F, ψ = f • χ := by
  let : FiniteDimensional ℂ π.1.H := semidirectGroup_moore B F φ π
  exact semidirect_nonzero_weightSpaces_exactly_one_orbit B F φ π

end Semidirect
end Papers.PedersenFellMooreRanks.CharacterWeightDecomposition
