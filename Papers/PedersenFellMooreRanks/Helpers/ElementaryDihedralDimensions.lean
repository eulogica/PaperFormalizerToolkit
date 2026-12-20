module

public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralMoore
public import Papers.PedersenFellMooreRanks.Helpers.ElementarySemidirectDimensions

/-!
# Irreducible dimensions for the infinite dihedral group

The explicit rotation/reflection split gives quotient order two. Combined with the proved
Moore property, the general finite-quotient bound shows that every irreducible has dimension
one or two. Identifying their equivalence classes and dual topology requires further proofs.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
open scoped IsMulCommutative
/-- [Every irreducible unitary representation of the infinite dihedral group has complex
dimension at most two](goal). -/
theorem infiniteDihedral_irreducible_finrank_le_two
    (π : GroupIrreducibleRepresentation infiniteDihedralGroup) :
    Module.finrank ℂ π.1.H ≤ 2 := by
  have : FiniteDimensional ℂ π.1.H := infiniteDihedral_isMoore π
  let H : Subgroup infiniteDihedralGroup := TauCeti.dihedralRotations 0
  let K : Subgroup infiniteDihedralGroup := Subgroup.zpowers (DihedralGroup.sr 0)
  have : H.Normal := TauCeti.dihedralRotations_normal 0
  have : IsCyclic H := TauCeti.isCyclic_dihedralRotations 0
  let : CommGroup H := inferInstance
  have hK : Nat.card K = 2 := by
    change Nat.card (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 0))) = 2
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have : Finite K := (Nat.card_ne_zero.mp (by omega : Nat.card K ≠ 0)).2
  let ψ : K →* MulAut H :=
    H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
  let e : SemidirectProduct H K ψ ≃* infiniteDihedralGroup :=
    SemidirectProduct.mulEquivSubgroup (TauCeti.isComplement'_dihedralRotations_zpowers_sr
      (0 : ZMod 0))
  have hi := toAlgebraicRepresentation_isIrreducible π.1 π.2
  have hc := representation_isIrreducible_comp_of_surjective
    π.1.toAlgebraicRepresentation hi e.toMonoidHom e.surjective
  have hd := abelianFiniteSemidirect_finrank_le ψ
    (π.1.toAlgebraicRepresentation.comp e.toMonoidHom) hc
  simpa only [hK] using hd

/-- [Every irreducible unitary representation of the infinite dihedral group has complex
dimension one or two](goal). -/
theorem infiniteDihedral_irreducible_finrank_one_or_two
    (π : GroupIrreducibleRepresentation infiniteDihedralGroup) :
    Module.finrank ℂ π.1.H = 1 ∨ Module.finrank ℂ π.1.H = 2 := by
  have : FiniteDimensional ℂ π.1.H := infiniteDihedral_isMoore π
  have : Nontrivial π.1.H := π.2.1
  have hpos := Module.finrank_pos (R := ℂ) (M := π.1.H)
  have hle := infiniteDihedral_irreducible_finrank_le_two π
  omega
end Papers.PedersenFellMooreRanks
