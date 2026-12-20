module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRelativeExtension
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRankExistence
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology
open scoped Ordinal

namespace BorelHierarchy

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

/-- A closed subspace preserves additive pointclasses above the open class. -/
theorem IsSigma.image_closedSubtype {α : Ordinal.{0}} {S : Set Y} {A : Set S}
    (hA : IsSigma S α A) (hα : 1 < α) (hS : IsClosed S) :
    IsSigma Y α (Subtype.val '' A) := by
  cases hA with
  | openSet _ => exact (lt_irrefl _ hα).elim
  | lowerUnion β A hβ hA =>
    rw [image_iUnion]
    exact IsSigma.lowerUnion β (fun n ↦ Subtype.val '' A n) hβ
      (fun n ↦ IsPi.image_closedSubtype (hA n) hS)

theorem IsDifferencePi.image_closedSubtype {α : Ordinal.{0}} {S : Set Y} {A : Set S}
    (hA : IsDifferencePi S α A) (hS : IsClosed S) :
    IsDifferencePi Y α (Subtype.val '' A) := by
  obtain ⟨B, C, hB, hC, rfl⟩ := hA
  refine ⟨Subtype.val '' B, Subtype.val '' C, hB.image_closedSubtype hS,
    hC.image_closedSubtype hS, ?_⟩
  exact Set.image_sdiff Subtype.val_injective B C

private theorem image_in_range {f : X → Y} (hf : IsClosedEmbedding f) (A : Set X) :
    Subtype.val '' (hf.isEmbedding.toHomeomorph.symm ⁻¹' A) = f '' A := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hf.isEmbedding.toHomeomorph.symm z, hz,
      congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply z)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hf.isEmbedding.toHomeomorph x, by simpa only [mem_preimage,
      Homeomorph.symm_apply_apply] using hx, rfl⟩

theorem IsPi.image_of_isClosedEmbedding {α : Ordinal.{0}} {A : Set X} {f : X → Y}
    (hA : IsPi X α A) (hf : IsClosedEmbedding f) : IsPi Y α (f '' A) := by
  rw [← image_in_range hf]
  exact (hA.preimage hf.isEmbedding.toHomeomorph.symm.continuous).image_closedSubtype
    hf.isClosed_range

theorem IsSigma.image_of_isClosedEmbedding {α : Ordinal.{0}} {A : Set X} {f : X → Y}
    (hA : IsSigma X α A) (hα : 1 < α) (hf : IsClosedEmbedding f) :
    IsSigma Y α (f '' A) := by
  rw [← image_in_range hf]
  exact (hA.preimage hf.isEmbedding.toHomeomorph.symm.continuous).image_closedSubtype
    hα hf.isClosed_range

theorem IsDifferencePi.image_of_isClosedEmbedding {α : Ordinal.{0}} {A : Set X} {f : X → Y}
    (hA : IsDifferencePi X α A) (hf : IsClosedEmbedding f) : IsDifferencePi Y α (f '' A) := by
  rw [← image_in_range hf]
  exact (hA.preimage hf.isEmbedding.toHomeomorph.symm.continuous).image_closedSubtype
    hf.isClosed_range

end BorelHierarchy

namespace FractionalOrdinal

open BorelHierarchy

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

/-- Every row in the fractional table is invariant under closed embeddings.
The additive rows start at level two, where the closed-image theorem applies. -/
theorem cumulative_image_of_isClosedEmbedding {A : Set X} {f : X → Y}
    (hf : IsClosedEmbedding f) (ξ : FractionalOrdinal) :
    Cumulative Y ξ (f '' A) ↔ Cumulative X ξ A := by
  have hPre : f ⁻¹' (f '' A) = A := hf.isEmbedding.injective.preimage_image A
  have hPi (a : Ordinal.{0}) : IsPi Y a (f '' A) ↔ IsPi X a A :=
    ⟨fun h ↦ hPre ▸ h.preimage hf.continuous, fun h ↦ h.image_of_isClosedEmbedding hf⟩
  have hD (a : Ordinal.{0}) : IsDifferencePi Y a (f '' A) ↔ IsDifferencePi X a A :=
    ⟨fun h ↦ hPre ▸ h.preimage hf.continuous, fun h ↦ h.image_of_isClosedEmbedding hf⟩
  have hSi : IsSigma Y (1 + (base ξ).val + 1) (f '' A) ↔
      IsSigma X (1 + (base ξ).val + 1) A :=
    ⟨fun h ↦ hPre ▸ h.preimage hf.continuous,
      fun h ↦ h.image_of_isClosedEmbedding (le_self_add.trans_lt (lt_add_one _)) hf⟩
  unfold Cumulative
  split_ifs <;> simp only [hPi, hD, hSi]

theorem borelIndex_image_of_isClosedEmbedding [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {A : Set X} {f : X → Y} (hf : IsClosedEmbedding f)
    (hA : MeasurableSet A) (hImage : MeasurableSet (f '' A)) :
    borelIndex Y (f '' A) hImage = borelIndex X A hA := by
  apply le_antisymm
  · apply borelIndex_le_of_cumulative
    exact (cumulative_image_of_isClosedEmbedding hf _).mpr (cumulative_borelIndex X A hA)
  · apply borelIndex_le_of_cumulative
    exact (cumulative_image_of_isClosedEmbedding hf _).mp (cumulative_borelIndex Y _ hImage)

end FractionalOrdinal

end Papers.ComplexityPolishSubgroups20261115
