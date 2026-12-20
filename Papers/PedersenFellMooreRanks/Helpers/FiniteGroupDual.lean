module
public import Papers.PedersenFellMooreRanks.Helpers.UnitarySchur
public import Mathlib.RepresentationTheory.Character
/-! # Finiteness of the unitary dual of a finite group

Schur character orthogonality gives independent character functions indexed by unitary
classes. A finite-dimensional function space has only finitely many independent vectors.
Algebraic equivalence is converted to actual unitary equivalence by the proved Schur bridge.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- If [the first of two finite-dimensional unitary representations is irreducible](hyp:hπ)
and [the second is irreducible](hyp:hσ), and [a linear equivalence intertwines their underlying
algebraic representations](hyp:e), [the two representations are unitarily equivalent](goal). -/
lemma groupUnitaryEquivalent_of_algebraicEquiv
    (π σ : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ σ.H]
    (hπ : π.IsIrreducible) (hσ : σ.IsIrreducible)
    (e : (unitaryToCont π).toRepresentation.Equiv (unitaryToCont σ).toRepresentation) :
    GroupRepresentationUnitaryEquivalent G π σ := by
  let : Nontrivial π.H := hπ.1
  let T : π.H →L[ℂ] σ.H := e.toLinearEquiv.toLinearMap.toContinuousLinearMap
  have hT : T ≠ 0 := by
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : π.H)
    intro hz
    have he : e ξ = 0 := congrArg (fun S : π.H →L[ℂ] σ.H ↦ S ξ) hz
    exact hξ (e.toLinearEquiv.injective (he.trans (map_zero e.toLinearEquiv).symm))
  apply groupUnitaryEquivalent_of_nonzero_intertwiner π σ hπ hσ T hT
  intro g ξ
  exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) ξ

/-- [A finite group has only finitely many unitary-equivalence classes of irreducible
unitary representations](goal). -/
lemma finiteGroup_unitaryDual_finite [Finite G] : Finite (UnitaryDual G) := by
  classical
  let : Fintype G := Fintype.ofFinite _
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  let (q : UnitaryDual G) : FiniteDimensional ℂ (Quotient.out q).1.H :=
    finiteGroupUnitary_finiteDimensional (Quotient.out q).1 (Quotient.out q).2
  let ρ (q : UnitaryDual G) := (unitaryToCont (Quotient.out q).1).toRepresentation
  let (q : UnitaryDual G) : (ρ q).IsIrreducible :=
    toAlgebraicRepresentation_isIrreducible (Quotient.out q).1 (Quotient.out q).2
  let χ (q : UnitaryDual G) : G → ℂ := (ρ q).character
  have hEqv (p q : UnitaryDual G) : Nonempty ((ρ p).Equiv (ρ q)) ↔ p = q := by
    constructor
    · rintro ⟨e⟩
      have h := groupUnitaryEquivalent_of_algebraicEquiv (Quotient.out p).1 (Quotient.out q).1
        (Quotient.out p).2 (Quotient.out q).2 e
      have hq : Quotient.mk (irreducibleGroupRepresentationSetoid G) (Quotient.out p) =
          Quotient.mk (irreducibleGroupRepresentationSetoid G) (Quotient.out q) := Quotient.sound h
      exact (Quotient.out_eq p).symm.trans (hq.trans (Quotient.out_eq q))
    · rintro rfl
      exact ⟨Representation.Equiv.refl _⟩
  let b (p : UnitaryDual G) : (G → ℂ) →ₗ[ℂ] ℂ :=
    (Nat.card G : ℂ)⁻¹ • ∑ g : G, (χ p g⁻¹) • LinearMap.proj g
  have hb (p q : UnitaryDual G) : b p (χ q) = if p = q then 1 else 0 := by
    simp only [b, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul]
    change (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ p g⁻¹ * χ q g = _
    calc
      _ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ q g * χ p g⁻¹ := by
        congr 1
        apply Finset.sum_congr rfl
        intro g _
        exact mul_comm _ _
      _ = _ := by simpa only [hEqv] using Representation.char_orthonormal (ρ q) (ρ p)
  have hli : LinearIndependent ℂ χ := by
    apply linearIndependent_iff'.mpr
    intro s a ha p hp
    have hval := congrArg (b p) ha
    simpa [map_sum, map_smul, hb, hp, eq_comm] using hval
  exact hli.finite

end Papers.PedersenFellMooreRanks


