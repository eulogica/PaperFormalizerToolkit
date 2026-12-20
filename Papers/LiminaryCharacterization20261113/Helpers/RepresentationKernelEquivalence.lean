module

public import Papers.LiminaryCharacterization20261113.Helpers.IdealSpectrumCorrespondence
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.CyclicIntertwiner
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.RankOneTransfer
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # Equal-kernel irreducible representations with compact containment -/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped CStarAlgebra

variable {A : Type u} [NonUnitalCStarAlgebra A]

-- @node: Helpers.HilbertRepresentation.toToolkitIrreducible
/-- For [an irreducible Hilbert-space representation π](hyp:π), the [corresponding
Toolkit irreducible representation](goal) uses [the same Hilbert space and continuous
algebra action](step:1). -/
def Helpers.HilbertRepresentation.toToolkitIrreducible (π : HilbertRepresentation.{u, u} A) :
    Toolkit.Tricks.Analysis.Normed.IrreducibleRepresentation A := by
  let σ : Toolkit.Tricks.Analysis.Normed.HilbertRepresentation A :=
    { H := π.H
      hom := π.ρ
      continuous_hom := map_continuous π.ρ }
  refine ⟨σ, π.exists_nonzero_action, ?_⟩
  intro V hV
  rcases π.irreducible V.toSubmodule V.isClosed hV with h | h
  · left
    exact SetLike.coe_injective (congrArg (fun W : Submodule ℂ π.H ↦ (W : Set π.H)) h)
  · right
    exact SetLike.coe_injective (congrArg (fun W : Submodule ℂ π.H ↦ (W : Set π.H)) h)

-- @node: Helpers.HilbertRepresentation.unitaryEquivalent_of_kernel_eq_of_compact
/-- If [the image of an irreducible representation π contains every compact operator
on its Hilbert space](hyp:hcompact) and [π and another irreducible representation σ
have the same kernel](hyp:hkernel), then [π and σ are unitarily equivalent](goal). -/
lemma Helpers.HilbertRepresentation.unitaryEquivalent_of_kernel_eq_of_compact
    (π σ : HilbertRepresentation.{u, u} A)
    (hcompact : ∀ T : π.H →L[ℂ] π.H, IsCompactOperator T → ∃ a : A, π.ρ a = T)
    (hkernel : π.kernel = σ.kernel) : π.UnitaryEquivalent σ := by
  classical
  have : Nontrivial π.H := π.nontrivial
  obtain ⟨z, hz⟩ := exists_ne (0 : π.H)
  let v : π.H := (‖z‖⁻¹ : ℂ) • z
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hz
  have hvne : v ≠ 0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
  have hfinite : IsCompactOperator (InnerProductSpace.rankOne ℂ v v) := by
    rw [InnerProductSpace.rankOne_def']
    exact ((isCompactOperator_id (E := ℂ)).continuous_comp
      (ContinuousLinearMap.toSpanSingleton ℂ v).continuous).comp_clm (innerSL ℂ v)
  obtain ⟨e, he⟩ := hcompact _ hfinite
  let π' := π.toToolkitIrreducible
  let σ' := σ.toToolkitIrreducible
  have hk : π'.val.kernel = σ'.val.kernel := by
    ext a
    rw [Toolkit.Tricks.Analysis.Normed.HilbertRepresentation.mem_kernel_iff,
      Toolkit.Tricks.Analysis.Normed.HilbertRepresentation.mem_kernel_iff]
    change (π.ρ a = 0) ↔ (σ.ρ a = 0)
    exact Set.ext_iff.mp hkernel a
  obtain ⟨w, hw, hinner⟩ :=
    π'.val.exists_unitVector_vectorFunctional_eq_of_rankOne σ'.val hk v hv e he
  exact π'.exists_unitaryIntertwiner_of_vectorFunctional_eq σ' v w
    hvne (norm_ne_zero_iff.mp (hw ▸ one_ne_zero)) hinner

end Papers.LiminaryCharacterization20261113
