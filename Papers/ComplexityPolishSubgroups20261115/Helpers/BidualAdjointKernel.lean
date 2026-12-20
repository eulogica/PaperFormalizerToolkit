module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualCompactMaps
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open CanonicalModels

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The literal range of the strong-dual pullback, with every dual functional
of the original target allowed. -/
noncomputable def strongTransposeRange (R : E →L[ℝ] F) : Submodule ℝ (StrongDual ℝ E) :=
  (strongTranspose R).range

theorem mem_strongTransposeRange_iff (R : E →L[ℝ] F) (φ : StrongDual ℝ E) :
    φ ∈ strongTransposeRange R ↔ ∃ ψ : StrongDual ℝ F, ∀ x : E, φ x = ψ (R x) := by
  change (∃ ψ : StrongDual ℝ F, strongTranspose R ψ = φ) ↔ _
  constructor
  · rintro ⟨ψ, rfl⟩
    exact ⟨ψ, fun _ ↦ rfl⟩
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ, DFunLike.ext _ _ fun x ↦ ?_⟩
    exact (hψ x).symm

/-- The kernel used in the closed-sum hypothesis of Lemma 12.6 is exactly
the already implemented annihilator of the actual transpose range. -/
theorem strongBidualAdjoint_ker_eq_MPerp (R : E →L[ℝ] F) :
    (strongBidualAdjoint R).ker = MPerp (strongTransposeRange R) := by
  ext z
  change strongBidualAdjoint R z = 0 ↔ z ∈ MPerp (strongTransposeRange R)
  rw [mem_MPerp_iff]
  constructor
  · intro hz φ
    obtain ⟨ψ, hψ⟩ := φ.property
    have he := congrArg (fun w : StrongBidual F ↦ w ψ) hz
    change z (strongTranspose R ψ) = 0 at he
    exact hψ ▸ he
  · intro hz
    apply DFunLike.ext
    intro ψ
    exact hz ⟨strongTranspose R ψ, ⟨ψ, rfl⟩⟩

end Papers.ComplexityPolishSubgroups20261115.BidualImages
