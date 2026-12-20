module
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupMultiplicity
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryRepresentationTools
/-!
# Irreducibility of actual full-stabilizer induction

Finite-dimensional unitary irreducibility is equivalent to a one-dimensional endomorphism
space. The converse uses orthogonal projections onto invariant subspaces. Applying the
proved little-group Hom equivalence and complex Schur theory gives irreducibility of the
paper's actual covariant-function induction from an irreducible full-stabilizer module.
No classification or exhaustion statement is assumed.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
open scoped InnerProductSpace
open Set
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- For [a finite-dimensional unitary group representation](hyp:π), if [the complex
vector space of continuous linear maps commuting with every group action has dimension
one](hyp:hEnd), then [the representation is irreducible](goal). -/
lemma unitary_irreducible_of_finrank_end_eq_one (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H]
    (hEnd : Module.finrank ℂ (intertwinerSpace π π) = 1) : π.IsIrreducible := by
  classical
  have hnon : Nontrivial π.H := by
    by_contra h
    let : Subsingleton π.H := not_nontrivial_iff_subsingleton.mp h
    have hz : Module.finrank ℂ (intertwinerSpace π π) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  let : Nontrivial π.H := hnon
  let : FiniteDimensional ℂ (intertwinerSpace π π) := intertwinerSpace_finiteDimensional π π
  obtain ⟨η, hη⟩ := exists_ne (0 : π.H)
  let idEnd : intertwinerSpace π π := ⟨1,
    (Classical.choose_spec (intertwinerSpace_exists π π) 1).mpr (fun _ _ ↦ rfl)⟩
  have hid : idEnd ≠ 0 := by
    intro h
    exact hη (congrArg (fun T : intertwinerSpace π π ↦ T.1 η) h)
  refine ⟨hnon, ?_⟩
  intro E hclosed hInv
  let : CompleteSpace E := hclosed.completeSpace_coe
  let P : π.H →L[ℂ] π.H := E.starProjection
  have hComm (g : G) (ξ : π.H) : π.op g (P ξ) = P (π.op g ξ) := by
    let L : π.H →ₗᵢ[ℂ] π.H := {
      toLinearMap := (π.op g).toLinearMap
      norm_map' := ContinuousLinearMap.norm_map_of_mem_unitary (π.isUnitary g) }
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hInv g (P ξ) (E.starProjection_apply_mem ξ))
    intro z hz
    have hginv : π.op g (π.op g⁻¹ z) = z := by
      change (π.op g * π.op g⁻¹) z = z
      rw [← π.map_mul, mul_inv_cancel, π.map_one]
      rfl
    calc
      inner ℂ (π.op g ξ - π.op g (P ξ)) z =
          inner ℂ (L (ξ-P ξ)) (L (π.op g⁻¹ z)) := by
        change inner ℂ (π.op g ξ - π.op g (P ξ)) z =
          inner ℂ (π.op g (ξ-P ξ)) (π.op g (π.op g⁻¹ z))
        rw [map_sub, hginv]
      _ = inner ℂ (ξ-P ξ) (π.op g⁻¹ z) := L.inner_map_map _ _
      _ = 0 := E.starProjection_inner_eq_zero ξ (π.op g⁻¹ z) (hInv g⁻¹ z hz)
  let pEnd : intertwinerSpace π π := ⟨P,
    (Classical.choose_spec (intertwinerSpace_exists π π) P).mpr (fun g ξ ↦ (hComm g ξ).symm)⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' idEnd hid).mp hEnd pEnd
  have hPscalar : P = c • (1 : π.H →L[ℂ] π.H) :=
    (congrArg (fun T : intertwinerSpace π π ↦ T.1) hc).symm
  by_cases hE : E = ⊥
  · exact Or.inl hE
  · right
    obtain ⟨ξ, hξE, hξne⟩ := E.ne_bot_iff.mp hE
    have hcx : c • ξ = ξ := by
      calc
        c • ξ = (c • (1 : π.H →L[ℂ] π.H)) ξ := rfl
        _ = P ξ := congrArg (fun T : π.H →L[ℂ] π.H ↦ T ξ) hPscalar.symm
        _ = ξ := E.starProjection_eq_self_iff.mpr hξE
    have hz : (c-1) • ξ = 0 := by rw [sub_smul, one_smul, hcx, sub_self]
    have hc1 : c = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hξne)
    have hPone : E.starProjection = 1 := hPscalar.trans (by rw [hc1, one_smul])
    apply top_le_iff.mp
    intro z _
    apply E.starProjection_eq_self_iff.mp
    rw [hPone]
    rfl



/-- For [a finite-dimensional unitary group representation](hyp:π), if [the representation
is irreducible](hyp:hπ), then [the complex vector space of continuous linear maps commuting
with every group action has dimension one](goal). -/
lemma unitary_irreducible_finrank_end_eq_one (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] (hπ : π.IsIrreducible) :
    Module.finrank ℂ (intertwinerSpace π π) = 1 := by
  let : (unitaryToCont π).toRepresentation.IsIrreducible :=
    toAlgebraicRepresentation_isIrreducible π hπ
  exact (intertwinerSpaceAlgebraicEquiv π π).finrank_eq.trans
    (Representation.IsIrreducible.finrank_intertwiningMap_self
      (unitaryToCont π).toRepresentation)

variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F) (x : SemidirectCharacters B F φ)

/-- For [an irreducible unitary representation of the full character stabilizer](hyp:ρ),
[the representation induced to the semidirect product using that character is
irreducible](goal). -/
lemma littleGroupInduction_irreducible
    (ρ : GroupIrreducibleRepresentation (semidirectStabilizer B F φ x)) :
    (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) ρ.1 le_rfl).IsIrreducible := by
  classical
  let K := semidirectStabilizer B F φ x
  let π := littleGroupInduction B F φ x K ρ.1 le_rfl
  let : FiniteDimensional ℂ ρ.1.H := finiteGroupUnitary_finiteDimensional ρ.1 ρ.2
  let : FiniteDimensional ℂ π.H := inducedCovariantSpace_finiteDimensional F K ρ.1
  let e : intertwinerSpace π π ≃ₗ[ℂ] intertwinerSpace ρ.1 ρ.1 :=
    (intertwinerSpaceAlgebraicEquiv π π).trans
      ((littleGroupUnitaryAlgebraicHomEquiv B F φ x K ρ.1 le_rfl ρ.1).trans
        (intertwinerSpaceAlgebraicEquiv ρ.1 ρ.1).symm)
  exact unitary_irreducible_of_finrank_end_eq_one π
    (e.finrank_eq.trans (unitary_irreducible_finrank_end_eq_one ρ.1 ρ.2))


variable (H : Subgroup F) (hH : H ≤ semidirectStabilizer B F φ x)

-- keep: Preserve the verified public littleGroupAlgebraicExtension_isIrreducible interface in LittleGroupIrreducibility from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- If the subgroup fixes the character, then for [an irreducible unitary
representation of that subgroup](hyp:σ), [extending by the character to the subgroup's
preimage in the semidirect product gives an irreducible algebraic representation](goal). -/
lemma littleGroupAlgebraicExtension_isIrreducible (σ : GroupIrreducibleRepresentation H) :
    (littleGroupAlgebraicExtension B F φ x H σ.1 hH).IsIrreducible := by
  let : FiniteDimensional ℂ σ.1.H := finiteGroupUnitary_finiteDimensional σ.1 σ.2
  let : Nontrivial σ.1.H := σ.2.1
  refine { eq_bot_or_eq_top := fun W ↦ ?_ }
  have hInv : ∀ h : H, ∀ ξ : σ.1.H, ξ ∈ W.toSubmodule → σ.1.op h ξ ∈ W.toSubmodule := by
    intro h ξ hξ
    let p : littleGroupPreimage B F φ H := ⟨SemidirectProduct.inr h.1, h.2⟩
    have hw := W.apply_mem_toSubmodule p hξ
    change (x (1 : B) : ℂ) • σ.1.op h ξ ∈ W.toSubmodule at hw
    have hχ1 : (x (1 : B) : ℂ) = 1 := congrArg (fun z : Circle ↦ (z : ℂ))
      (map_one (show PontryaginDual B from x))
    simpa only [hχ1, one_smul] using hw
  rcases σ.2.2 W.toSubmodule W.toSubmodule.closed_of_finiteDimensional hInv with hbot | htop
  · left
    exact Subrepresentation.toSubmodule_injective
      (hbot.trans (Subrepresentation.toSubmodule_bot _).symm)
  · right
    exact Subrepresentation.toSubmodule_injective
      (htop.trans (Subrepresentation.toSubmodule_top _).symm)

end Papers.PedersenFellMooreRanks

