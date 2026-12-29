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

omit [Nontrivial H] [Nontrivial K] in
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
    have hx : U.symm y ∈ Vacuum[σ] := by
      refine (mem_orthogonalIsometryVacuum _ _).2 fun i ↦ ?_
      let g : D := toeplitzCreationGenerator X₀ (wordToeplitzColumn i 1)
      have hi := hInv (star g) y
      rw [map_star σ, map_star τ, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.star_eq_adjoint] at hi
      change U.symm ((wordToeplitzRepresentationLetter ρ hρ τ i).adjoint y) =
        (wordToeplitzRepresentationLetter ρ hρ σ i).adjoint (U.symm y) at hi
      rw [← hi, (mem_orthogonalIsometryVacuum _ _).1 hy i, map_zero]
    rw [hσ, Submodule.mem_bot] at hx
    exact (Submodule.mem_bot ℂ).2 (U.symm.injective (hx.trans (map_zero U.symm).symm))

omit [CompleteSpace H] [Nontrivial H] in
/-- Two unitaries which intertwine the same family of operators with two other families give a
unitary between the latter. -/
theorem exists_unitary_of_intertwiners {ι : Type*} {W W' : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    {f : ι → W →L[ℂ] W} {g : ι → W' →L[ℂ] W'} {s : ι → H →L[ℂ] H}
    (hT : ∃ T : W ≃ₗᵢ[ℂ] W', ∀ a z, T (f a z) = g a (T z))
    (hU : ∃ U : W ≃ₗᵢ[ℂ] H, ∀ a z, U (f a z) = s a (U z)) :
    ∃ V : W' ≃ₗᵢ[ℂ] H, ∀ a z, V (g a z) = s a (V z) := by
  obtain ⟨T, hT⟩ := hT
  obtain ⟨U, hU⟩ := hU
  refine ⟨T.symm.trans U, fun a z ↦ ?_⟩
  have hInv : T.symm (g a z) = f a (T.symm z) := by
    apply T.injective
    rw [T.apply_symm_apply, hT, T.apply_symm_apply]
  change U (T.symm (g a z)) = s a (U (T.symm z))
  rw [hInv, hU]

set_option maxHeartbeats 1600000 in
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
  exact exists_unitary_of_intertwiners
    ((wordToeplitzInduced_unitaryEquiv_iff ρ hρ R e P Q).2 ⟨R, hR⟩)
    (fockSector_exists_unitary_intertwining_induced ρ hρ σ R hσ hV)

#print axioms fockSector_vacuum_ne_bot_iff_of_unitaryIntertwiner
#print axioms fockSector_induced_fixedCompression_unitary

end Papers.DixmierSpectra260926319v2.Certificate
