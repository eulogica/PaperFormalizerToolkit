module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.ClosedEmbeddingFractionalIndex
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactFractionalIndices
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BorelHierarchy

open Set Topology
open scoped Ordinal

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [T2Space X] [T2Space Y]

omit [PseudoMetricSpace Y] [T2Space X] [T2Space Y] in
/-- A countable compact cover supplies the second additive bound. -/
theorem isSigma_two_of_isSigmaCompact {U : Set X} [T2Space X] (hU : IsSigmaCompact U) :
    IsSigma X 2 U := by
  obtain ⟨K, hK, hCover⟩ := hU
  exact isSigma_two_iff_exists_closed.mpr ⟨K, fun n ↦ (hK n).isClosed, hCover.symm⟩

omit [T2Space X] in
/-- A continuous injection sends additive sets supported by a σ-compact
carrier to the same additive class above level one. -/
theorem IsSigma.image_of_isSigmaCompact_carrier {f : X → Y} (hf : Continuous f)
    (hi : Function.Injective f) {U A : Set X} (hU : IsSigmaCompact U) (hAU : A ⊆ U)
    {α : Ordinal.{0}} (hα : 1 < α) (hA : IsSigma X α A) : IsSigma Y α (f '' A) := by
  obtain ⟨K, hK, hCover⟩ := hU
  obtain ⟨F, r, hF, hUnion⟩ := hA.exists_iUnion_lowerPi hα
  let B (p : ℕ × ℕ) := f '' (K p.1 ∩ F p.2)
  have hB (p : ℕ × ℕ) : IsPi Y (r p.2) (B p) := by
    let : CompactSpace (K p.1) := isCompact_iff_compactSpace.mp (hK p.1)
    let g : K p.1 → Y := fun x ↦ f x.val
    have hg : IsClosedEmbedding g :=
      (hf.comp continuous_subtype_val).isClosedEmbedding (hi.comp Subtype.val_injective)
    have hImg : g '' (Subtype.val ⁻¹' F p.2) = B p := by
      ext y
      exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x.val, ⟨x.property, hx⟩, hy⟩,
        fun ⟨x, hx, hy⟩ ↦ ⟨⟨x, hx.1⟩, hx.2, hy⟩⟩
    rw [← hImg]
    exact ((hF p.2).2.2.preimage continuous_subtype_val).image_of_isClosedEmbedding hg
  have hImgCover : f '' A = ⋃ p, B p := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxU := hAU hx
      rw [← hCover] at hxU
      rw [hUnion] at hx
      obtain ⟨i, hi'⟩ := mem_iUnion.mp hxU
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨(i, j), x, ⟨hi', hj⟩, rfl⟩
    · intro hy
      obtain ⟨⟨i, j⟩, x, hx, rfl⟩ := mem_iUnion.mp hy
      exact ⟨x, hUnion ▸ mem_iUnion.mpr ⟨j, hx.2⟩, rfl⟩
  rw [hImgCover]
  exact IsSigma.iUnion_lowerPi (zero_lt_one.trans hα) B (fun p ↦ r p.2)
    (fun p ↦ ⟨(hF p.2).1, (hF p.2).2.1, hB p⟩)

/-- The complement of the carrier image is kept in the same additive
class at ranks strictly above two. -/
theorem IsPi.image_of_isSigmaCompact_carrier {f : X → Y} (hf : Continuous f)
    (hi : Function.Injective f) {U A : Set X} (hU : IsSigmaCompact U) (hAU : A ⊆ U)
    {α : Ordinal.{0}} (hα : 2 < α) (hA : IsPi X α A) : IsPi Y α (f '' A) := by
  have hTwo : (0 : Ordinal.{0}) < 2 := by norm_num
  have hBound : (1 : Ordinal.{0}) < α := (by norm_num : (1 : Ordinal.{0}) < 2).trans hα
  have hSource : IsSigma X α (U \ A) :=
    (isSigma_two_of_isSigmaCompact hU).mono hTwo hα.le |>.inter_of_pos (hTwo.trans hα) hA
  have hImg := hSource.image_of_isSigmaCompact_carrier hf hi hU sdiff_subset hBound
  have hCarrier := isSigma_two_of_isSigmaCompact (hU.image hf)
  have hEq : (f '' A)ᶜ = (f '' (U \ A)) ∪ (f '' U)ᶜ := by
    rw [Set.image_sdiff hi]
    ext y
    by_cases hy : y ∈ f '' A
    · have hyU := image_mono hAU hy
      simp [hy, hyU]
    · by_cases hyU : y ∈ f '' U <;> simp [hy, hyU]
  change IsSigma Y α (f '' A)ᶜ
  rw [hEq]
  have hLeft : IsPi Y α (f '' (U \ A))ᶜ := by
    simpa only [IsPi, compl_compl] using hImg
  have hRight : IsPi Y α (f '' U) := IsSigma.compl_at Y hCarrier hTwo hα
  simpa only [IsPi, compl_inter, compl_compl] using
    hLeft.inter_of_pos (hTwo.trans hα) hRight

/-- A difference at level at least two is also a difference of additive
sets. Intersect both additive terms with the compact carrier before using
the additive transfer, including at the second level. -/
theorem IsDifferencePi.image_of_isSigmaCompact_carrier {f : X → Y} (hf : Continuous f)
    (hi : Function.Injective f) {U A : Set X} (hU : IsSigmaCompact U) (hAU : A ⊆ U)
    {α : Ordinal.{0}} (hα : 1 < α) (hA : IsDifferencePi X α A) : IsDifferencePi Y α (f '' A) := by
  obtain ⟨B, C, hB, hC, hEq⟩ := hA
  let S := U ∩ Cᶜ
  let T := U ∩ Bᶜ
  have hα₂ : (2 : Ordinal.{0}) ≤ α := by
    simpa only [one_add_one_eq_two] using Order.add_one_le_of_lt hα
  have hPos := zero_lt_one.trans hα
  have hSigmaU := (isSigma_two_of_isSigmaCompact hU).mono (by norm_num) hα₂
  have hSigmaS : IsSigma X α S := IsSigma.inter_of_pos hPos hSigmaU hC
  have hSigmaT : IsSigma X α T := IsSigma.inter_of_pos hPos hSigmaU hB
  have hS := hSigmaS.image_of_isSigmaCompact_carrier hf hi hU inter_subset_left hα
  have hT := hSigmaT.image_of_isSigmaCompact_carrier hf hi hU inter_subset_left hα
  refine ⟨(f '' T)ᶜ, (f '' S)ᶜ, ?_, ?_, ?_⟩
  · simpa only [IsPi, compl_compl] using hT
  · simpa only [IsPi, compl_compl] using hS
  · have hST : S \ T = A := by
      ext x
      constructor
      · rintro ⟨⟨hxU, hxC⟩, hxT⟩
        rw [hEq]
        exact ⟨by by_contra hn; exact hxT ⟨hxU, hn⟩, hxC⟩
      · intro hx
        have hxU := hAU hx
        rw [hEq] at hx
        exact ⟨⟨hxU, hx.2⟩, fun hy ↦ hy.2 hx.1⟩
    rw [← hST, Set.image_sdiff hi]
    ext y
    simp only [mem_sdiff, mem_compl_iff, not_not, and_comm]

end Papers.ComplexityPolishSubgroups20261115.BorelHierarchy
