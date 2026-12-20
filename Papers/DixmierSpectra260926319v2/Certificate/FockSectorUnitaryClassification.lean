module

public import Papers.DixmierSpectra260926319v2.Certificate.FockSectorCompressionCode
public import Toolkit.Foundations.Operator.WordToeplitzInducedUnitary
public import Toolkit.Foundations.Operator.WordToeplitzAlgebraAt

/-!
# Unitary classification of the nonzero-vacuum model sector

Unitary intertwiners carry the joint adjoint kernel onto the corresponding
joint kernel. Induction from compression on a fixed Hilbert model recovers
the original irreducible representation up to unitary equivalence.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open CollapseS2FixedDimensionRepresentationSpace CollapseS2IrreducibleRepresentationGDelta
open scoped CStarAlgebra

universe u w

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H K : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]

variable (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 ℕ ℂ →L[ℂ] HilbertSumL2 ℕ ℂ))
  (hρ : Function.Injective ρ)

local notation "X₀" => wordToeplitzCorrespondence ρ hρ
local notation "D" => WordToeplitzAlgebraAt (I := ℕ) (A := A) H X₀
local notation:max "Vacuum[" s "]" =>
  (orthogonalIsometryVacuum (wordToeplitzRepresentationLetter ρ hρ s))

theorem fockSector_unitary_maps_vacuum
    (σ : RepOn D H) (τ : RepOn D K) (U : H ≃ₗᵢ[ℂ] K)
    (hU : ∀ a x, U (σ a x) = τ a (U x)) {x : H} (hx : x ∈ Vacuum[σ]) :
    U x ∈ Vacuum[τ] := by
  refine (mem_orthogonalIsometryVacuum _ _).2 ?_
  intro i
  let g : D := toeplitzCreationGenerator X₀ (wordToeplitzColumn i 1)
  have hi := hU (star g) x
  rw [map_star σ, map_star τ, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint] at hi
  change U ((wordToeplitzRepresentationLetter ρ hρ σ i).adjoint x) =
    (wordToeplitzRepresentationLetter ρ hρ τ i).adjoint (U x) at hi
  rw [← hi, (mem_orthogonalIsometryVacuum _ _).1 hx i, map_zero]

theorem fockSector_vacuum_ne_bot_iff_of_unitaryIntertwiner
    (σ : RepOn D H) (τ : RepOn D K) (U : H ≃ₗᵢ[ℂ] K)
    (hU : ∀ a x, U (σ a x) = τ a (U x)) :
    Vacuum[σ] ≠ ⊥ ↔ Vacuum[τ] ≠ ⊥ := by
  have hInv (a : D) (y : K) : U.symm (τ a y) = σ a (U.symm y) := by
    apply U.injective
    rw [U.apply_symm_apply, hU, U.apply_symm_apply]
  constructor
  · intro hσ hτ
    apply hσ
    apply le_antisymm _ bot_le
    intro x hx
    have hy := fockSector_unitary_maps_vacuum ρ hρ σ τ U hU hx
    rw [hτ, Submodule.mem_bot] at hy
    exact (Submodule.mem_bot ℂ).2 (U.injective (hy.trans (map_zero U).symm))
  · intro hτ hσ
    apply hτ
    apply le_antisymm _ bot_le
    intro y hy
    have hx := fockSector_unitary_maps_vacuum ρ hρ τ σ U.symm hInv hy
    rw [hσ, Submodule.mem_bot] at hx
    exact (Submodule.mem_bot ℂ).2 (U.symm.injective (hx.trans (map_zero U.symm).symm))

omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] in
theorem fockSector_induced_fixedCompression_unitary {ι : Type w}
    (σ : RepOn D H) (hσ : IsIrreducibleRep σ) (hV : Vacuum[σ] ≠ ⊥)
    (v : ℕ → H) (hv : DenseRange v) (rank : FockSectorResidualIndex ρ hρ v σ ≃ ι) :
    ∃ U : WordHilbertSum ℕ (GNSModel ι) ≃ₗᵢ[ℂ] H, ∀ (a : D) (z : WordHilbertSum ℕ (GNSModel ι)),
      U (wordToeplitzInduced ρ hρ (LinearIsometryEquiv.refl ℂ (GNSModel ι))
        (fockSectorFixedCompression ρ hρ v hv σ rank) a z) = σ a (U z) := by
  let R := (reindexGNSHilbertBasis (fockSectorResidualHilbertBasis ρ hρ v σ hv) rank).repr
  let P := fockSectorVacuumRepresentation ρ hρ σ
  let Q := fockSectorFixedCompression ρ hρ v hv σ rank
  let e := LinearIsometryEquiv.refl ℂ (GNSModel ι)
  have hR (a : A) (x : Vacuum[σ]) : R (P a x) = Q a (R x) :=
    transportRepresentation_intertwines R P a x
  obtain ⟨T, hT⟩ := (wordToeplitzInduced_unitaryEquiv_iff ρ hρ R e P Q).2 ⟨R, hR⟩
  obtain ⟨U, hU⟩ := fockSector_exists_unitary_intertwining_induced ρ hρ σ R hσ hV
  refine ⟨T.symm.trans U, ?_⟩
  intro a z
  have hInv : T.symm (wordToeplitzInduced ρ hρ e Q a z) =
      wordToeplitzInduced ρ hρ R P a (T.symm z) := by
    apply T.injective
    rw [T.apply_symm_apply, hT, T.apply_symm_apply]
  change U (T.symm (wordToeplitzInduced ρ hρ e Q a z)) = σ a (U (T.symm z))
  rw [hInv, hU]

#print axioms fockSector_vacuum_ne_bot_iff_of_unitaryIntertwiner
#print axioms fockSector_induced_fixedCompression_unitary

end Papers.DixmierSpectra260926319v2.Certificate