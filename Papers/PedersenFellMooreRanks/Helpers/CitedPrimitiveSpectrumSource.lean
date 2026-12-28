module
public import Papers.PedersenFellMooreRanks.Helpers.AlgebraWeights
public import Papers.PedersenFellMooreRanks.Helpers.PrimitiveKernelTopology
public import Papers.PedersenFellMooreRanks.Helpers.WeightedSpaces

/-!
# The topology of the primitive spectrum and of the dual

The primitive spectrum of a separable C*-algebra is a Fell space, and so is the dual when the
algebra is of type I. The topological properties are proved for the spectrum of the liminary paper
and carried over along the kernel map, which is a surjection inducing the topology of its domain.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open Topology
open LiminaryCharacterization20261113 (Spectrum)

/-- [A surjection](hyp:hs) that [induces the topology of its domain](hyp:hf) [is an open quotient
map](goal). -/
lemma isOpenQuotientMap_of_isInducing {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsInducing f)
    (hs : Function.Surjective f) : IsOpenQuotientMap f :=
  ⟨hs, hf.continuous, hf.isOpenMap (by rw [hs.range_eq]; exact isOpen_univ)⟩

/-- Let [f be a surjection](hyp:hs) that [induces the topology of its domain](hyp:hf). If [its
target is a T0 space](hyp:h0), and its domain is [second countable](hyp:h2), [locally
compact](hyp:hl), and [has the Baire property on closed subspaces](hyp:hb), then [the target is a
Fell space](goal). -/
lemma fellSpace_of_isInducing {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsInducing f) (hs : Function.Surjective f)
    (h0 : T0Space Y) (h2 : SecondCountableTopology X) (hl : LocallyCompactSpace X)
    (hb : ∀ C : Set X, IsClosed C → BaireSpace C) : FellSpace Y where
  t0 := h0
  secondCountable :=
    (isOpenQuotientMap_of_isInducing hf hs).isQuotientMap.secondCountableTopology
      (isOpenQuotientMap_of_isInducing hf hs).isOpenMap
  locallyCompact := (isOpenQuotientMap_of_isInducing hf hs).locallyCompactSpace
  hereditarilyBaire C hC := by
    refine LiminaryCharacterization20261113.baireSpace_of_surjective_isInducing_domain
      (C.restrictPreimage f) (Set.restrictPreimage_surjective C hs)
      ((hf.comp .subtypeVal).codRestrict fun x ↦ x.2)
      (hb _ (hC.preimage hf.continuous))

/-- [The kernel map from the dual to the primitive spectrum induces the topology of the
dual](goal). -/
lemma primitiveKernel_isInducing (A : Type u) [NonUnitalCStarAlgebra A] :
    IsInducing (primitiveKernel A) := by
  have hc : IsCoinducing (primitiveKernel A) := ⟨rfl⟩
  refine isInducing_iff_nhds.mpr fun t ↦ le_antisymm (hc.continuous.tendsto t).le_comap ?_
  intro U hU
  obtain ⟨V, hVU, hV, htV⟩ := mem_nhds_iff.mp hU
  have hsat : primitiveKernel A ⁻¹' (primitiveKernel A '' V) = V := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro s ⟨r, hr, hrs⟩
    have h1 : algebraKernel r = algebraKernel s := by
      rw [← PrimitiveSpectrumBridge.kernel_carrier A r,
        ← PrimitiveSpectrumBridge.kernel_carrier A s,
        hrs]
    exact ((PrimitiveSpectrumBridge.inseparable_of_kernel_eq A h1).mem_open_iff hV).mp hr
  refine Filter.mem_comap.mpr ⟨primitiveKernel A '' V, IsOpen.mem_nhds ?_ ⟨t, htV, rfl⟩, ?_⟩
  · rw [← hc.isOpen_preimage, hsat]
    exact hV
  · rw [hsat]
    exact hVU

/-- For [a separable C*-algebra](hyp:hA), [the primitive spectrum is a Fell space, and so is the
dual if the algebra is of type I](goal).

Blackadar, *Operator Algebras* (Springer, 2006), DOI 10.1007/3-540-28517-2, II.6.5.4 (printed
p. 112), II.6.5.6–II.6.5.7 (p. 113), II.6.5.13–II.6.5.14 (p. 115), and IV.1.3.6 (p. 328). -/
-- @node: helper:separable-type-i-dual-fell-source
theorem separableCStarDualTopology_source (A : Type u) [NonUnitalCStarAlgebra A]
    (hA : TopologicalSpace.SeparableSpace A) :
    FellSpace (PrimitiveSpectrum A) ∧
      (IsTypeIAlgebra A → FellSpace (AlgebraDual.{u, u} A)) := by
  let e := (dualHomeomorphLiminary.{u, u} A).symm
  have h2 := LiminaryCharacterization20261113.spectrum_secondCountable_of_separable hA
  have hb := LiminaryCharacterization20261113.spectrum_fellHereditarilyBaire (A := A)
  have hl : LocallyCompactSpace (Spectrum A) :=
    LiminaryCharacterization20261113.spectrum_locallyCompact
  refine ⟨fellSpace_of_isInducing ((primitiveKernel_isInducing A).comp e.isInducing)
    ((PrimitiveSpectrumBridge.kernel_surjective A).comp e.surjective)
    (PrimitiveSpectrumBridge.primitive_t0 A) h2 hl hb, fun h ↦ ?_⟩
  have h0 : T0Space (Spectrum A) := LiminaryCharacterization20261113.spectrum_t0Space
    (isTypeI_iff_isTypeIAlgebra.mpr h)
  exact fellSpace_of_isInducing e.isInducing e.surjective e.symm.isEmbedding.t0Space h2 hl hb

end Papers.PedersenFellMooreRanks
