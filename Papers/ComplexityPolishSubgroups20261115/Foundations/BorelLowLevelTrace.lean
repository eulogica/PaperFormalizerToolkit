module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRelativization

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BorelHierarchy

open Set
open scoped Ordinal

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A bound on traces of ambient additive sets for intrinsic open sets along an inclusion. -/
def OpenHasTrace (f : X → Y) (r : Ordinal.{0}) : Prop :=
  ∀ U : Set X, IsOpen U → ∃ B : Set Y, IsSigma Y r B ∧ f ⁻¹' B = U

/-- Complementing an additive trace for an intrinsic open set gives a multiplicative
trace for its intrinsic closed complement, at the very same ambient rank. -/
theorem exists_isPi_preimage_of_isClosed {f : X → Y} {r : Ordinal.{0}}
    (hOpen : OpenHasTrace f r) {C : Set X} (hC : IsClosed C) :
    ∃ B : Set Y, IsPi Y r B ∧ f ⁻¹' B = C := by
  obtain ⟨B, hB, hEq⟩ := hOpen Cᶜ hC.isOpen_compl
  refine ⟨Bᶜ, ?_, ?_⟩
  · simpa only [IsPi, compl_compl] using hB
  · simpa only [Set.preimage_compl, compl_compl] using congrArg (fun D : Set X ↦ Dᶜ) hEq

/-- The low-level shift for a countable union of intrinsic closed sets. -/
theorem exists_isSigma_preimage_of_isSigma_two {f : X → Y} {r : Ordinal.{0}} (hr : 0 < r)
    (hOpen : OpenHasTrace f r) {B : Set X} (hB : IsSigma X 2 B) :
    ∃ A : Set Y, IsSigma Y (r + 1) A ∧ f ⁻¹' A = B := by
  classical
  obtain ⟨C, hC, hEq⟩ := isSigma_two_iff_exists_closed.mp hB
  choose D hD hTrace using fun n ↦ exists_isPi_preimage_of_isClosed hOpen (hC n)
  refine ⟨⋃ n, D n, IsSigma.lowerUnion (fun _ ↦ r) D (fun _ ↦ ⟨hr, lt_add_one _⟩) hD, ?_⟩
  rw [Set.preimage_iUnion, hEq]
  exact iUnion_congr hTrace

/-- The low-level shift for the relative Pi₃ bound of a first Solecki subgroup.
The metric on the intrinsic domain is used only to decompose Pi₃ as a countable intersection. -/
theorem exists_isPi_preimage_of_isPi_three [TopologicalSpace.PseudoMetrizableSpace X]
    {f : X → Y} {r : Ordinal.{0}} (hr : 0 < r) (hOpen : OpenHasTrace f r)
    {B : Set X} (hB : IsPi X ((2 : Ordinal.{0}) + 1) B) :
    ∃ A : Set Y, IsPi Y (r + 1 + 1) A ∧ f ⁻¹' A = B := by
  classical
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have hTwo : (0 : Ordinal.{0}) < 2 := by norm_num
  obtain ⟨C, hC, hEq⟩ := hB.exists_iInter_isSigma hTwo
  choose D hD hTrace using fun n ↦ exists_isSigma_preimage_of_isSigma_two hr hOpen (hC n)
  refine ⟨⋂ n, D n, ?_, ?_⟩
  · change IsSigma Y (r + 1 + 1) (⋂ n, D n)ᶜ
    rw [compl_iInter]
    exact IsSigma.lowerUnion (fun _ ↦ r + 1) (fun n ↦ (D n)ᶜ)
      (fun _ ↦ ⟨hr.trans (lt_add_one r), lt_add_one _⟩)
      (fun n ↦ by simpa only [compl_compl] using hD n)
  · rw [Set.preimage_iInter, hEq]
    exact iInter_congr hTrace

end Papers.ComplexityPolishSubgroups20261115.BorelHierarchy
