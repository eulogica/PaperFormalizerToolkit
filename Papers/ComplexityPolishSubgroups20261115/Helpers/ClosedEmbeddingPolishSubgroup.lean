module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.ClosedEmbeddingFractionalIndex
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootCLI
public import Papers.ComplexityPolishSubgroups20261115.Foundations.Nonarchimedean
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRangeHomeomorph
public import Papers.ComplexityPolishSubgroups20261115.TTheoremPolishableComplexity

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.PolishSubgroup

open Set Topology SequenceGroups

variable {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [PolishSpace K]
  (H : PolishSubgroup G) (f : G →* K) (hf : IsClosedEmbedding f)

/-- The image of a Polish subgroup with its intrinsic topology carried
through the actual homomorphism. -/
noncomputable def closedEmbeddingImage : PolishSubgroup K := by
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let _ : PolishSpace H.subgroup := H.polish
  exact ofContinuousInjectiveHom (f.comp H.subgroup.subtype)
    (hf.continuous.comp H.continuous_inclusion)
    (hf.isEmbedding.injective.comp Subtype.val_injective)

theorem closedEmbeddingImage_carrier :
    ((H.closedEmbeddingImage f hf).subgroup : Set K) = f '' (H.subgroup : Set G) := by
  change range (f.comp H.subgroup.subtype) = f '' (H.subgroup : Set G)
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem closedEmbeddingImage_not_open (hH : ¬ IsOpen (H.subgroup : Set G)) :
    ¬ IsOpen ((H.closedEmbeddingImage f hf).subgroup : Set K) := by
  rw [closedEmbeddingImage_carrier]
  intro h
  apply hH
  simpa only [hf.isEmbedding.injective.preimage_image] using h.preimage hf.continuous

private theorem borelIndex_congr_set {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {A B : Set X} (h : A = B)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    FractionalOrdinal.borelIndex X A hA = FractionalOrdinal.borelIndex X B hB := by
  subst B
  rfl

theorem closedEmbeddingImage_cosetBorelIndex :
    CosetComplexity.cosetBorelIndex (H.closedEmbeddingImage f hf) =
      CosetComplexity.cosetBorelIndex H := by
  let _ : PseudoMetricSpace K := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace K := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let N := H.closedEmbeddingImage f hf
  have hImage : MeasurableSet (f '' (H.subgroup : Set G)) :=
    H.closedEmbeddingImage_carrier f hf ▸ N.borel_carrier
  change FractionalOrdinal.borelIndex K (N.subgroup : Set K) N.borel_carrier =
    FractionalOrdinal.borelIndex G (H.subgroup : Set G) H.borel_carrier
  exact (borelIndex_congr_set (H.closedEmbeddingImage_carrier f hf) N.borel_carrier hImage).trans
    (FractionalOrdinal.borelIndex_image_of_isClosedEmbedding hf H.borel_carrier hImage)

theorem closedEmbeddingImage_cli
    (hH : @HasCompatibleCompleteLeftInvariantMetric H.subgroup _ H.topology) :
    let N := H.closedEmbeddingImage f hf
    @HasCompatibleCompleteLeftInvariantMetric N.subgroup _ N.topology := by
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let _ : PolishSpace H.subgroup := H.polish
  exact ofContinuousInjectiveHom_hasCompatibleCompleteLeftInvariantMetric
    (f.comp H.subgroup.subtype) (hf.continuous.comp H.continuous_inclusion)
    (hf.isEmbedding.injective.comp Subtype.val_injective) hH

theorem closedEmbeddingImage_nonarch
    (hH : @NonarchimedeanGroup H.subgroup _ H.topology) :
    let N := H.closedEmbeddingImage f hf
    @NonarchimedeanGroup N.subgroup _ N.topology := by
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let _ : PolishSpace H.subgroup := H.polish
  let _ : NonarchimedeanGroup H.subgroup := hH
  let N := H.closedEmbeddingImage f hf
  let _ : TopologicalSpace N.subgroup := N.topology
  let i := f.comp H.subgroup.subtype
  have hi : Function.Injective i := hf.isEmbedding.injective.comp Subtype.val_injective
  let e : H.subgroup ≃* N.subgroup := MonoidHom.ofInjective hi
  let b : H.subgroup ≃ₜ N.subgroup :=
    rangeHomeomorph i (hf.continuous.comp H.continuous_inclusion) hi
  have hInd : IsInducing (e.symm : N.subgroup → H.subgroup) := b.symm.isInducing
  exact nonarchimedean_of_isInducing e.symm.toMonoidHom hInd

theorem closedEmbeddingImage_commutes (hH : ∀ x y : H.subgroup, x * y = y * x) :
    ∀ x y : (H.closedEmbeddingImage f hf).subgroup, x * y = y * x := by
  let i := f.comp H.subgroup.subtype
  have hi : Function.Injective i := hf.isEmbedding.injective.comp Subtype.val_injective
  let e : H.subgroup ≃* (H.closedEmbeddingImage f hf).subgroup := MonoidHom.ofInjective hi
  intro x y
  apply e.symm.injective
  simpa only [map_mul] using hH (e.symm x) (e.symm y)

end Papers.ComplexityPolishSubgroups20261115.PolishSubgroup
