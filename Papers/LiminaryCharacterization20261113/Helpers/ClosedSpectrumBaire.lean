module

public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumLocalCompact
public import Papers.LiminaryCharacterization20261113.Helpers.IdealSpectrumCorrespondence
public import Papers.LiminaryCharacterization20261113.Helpers.CitedSources
public import Mathlib.Topology.Baire.Lemmas
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PrimitiveSpectrumBaire

/-! # Baire regularity of closed representation spectra

Blackadar II.6.5.14 states that the primitive spectrum of every C*-algebra is Baire; it is
proved in `Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PrimitiveSpectrumBaire`.
The paper's dual topology is the initial topology of the primitive-kernel map. A
surjective inducing map pulls Baire regularity back. Each closed dual subspace is the
actual quotient dual corresponding to the complementary ideal hull.
-/

@[expose] public section

universe u v w

namespace Papers.LiminaryCharacterization20261113

open Set Topology TopologicalSpace Helpers

/-- If a map between topological spaces [is surjective](hyp:hf), [induces the topology
on its domain from the topology on its target](hyp:hi), and [has a Baire target](hyp:hY),
[its domain is a Baire space](goal): every countable intersection of dense open sets is dense. -/
-- @node: baireSpace_of_surjective_isInducing
lemma baireSpace_of_surjective_isInducing {X : Type v} {Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (hf : Function.Surjective f) (hi : IsInducing f) (hY : BaireSpace Y) : BaireSpace X := by
  refine ⟨?_⟩
  intro U hU hUdense
  choose V hV hpre using fun n ↦ hi.isOpen_iff.mp (hU n)
  have hVdense (n : ℕ) : Dense (V n) := by
    apply dense_iff_inter_open.mpr
    intro W hW hWne
    have hpreOpen : IsOpen (f ⁻¹' W) := hi.continuous.isOpen_preimage W hW
    have hpreNe : (f ⁻¹' W).Nonempty := by
      rcases hWne with ⟨y, hy⟩
      obtain ⟨x, hfx⟩ := hf y
      refine ⟨x, ?_⟩
      change f x ∈ W
      rw [hfx]
      exact hy
    rcases (hUdense n).inter_open_nonempty (f ⁻¹' W) hpreOpen hpreNe with
      ⟨x, hxPreW, hxU⟩
    refine ⟨f x, hxPreW, ?_⟩
    change x ∈ f ⁻¹' V n
    rw [hpre n]
    exact hxU
  have hInter : Dense (⋂ n, V n) := hY.baire_property V hV hVdense
  have hpull : Dense (f ⁻¹' (⋂ n, V n)) := by
    apply dense_iff_inter_open.mpr
    intro W hW hWne
    obtain ⟨V', hV', hpre'⟩ := hi.isOpen_iff.mp hW
    rcases hWne with ⟨x, hxW⟩
    have hV'ne : V'.Nonempty := by
      refine ⟨f x, ?_⟩
      have hxPre : x ∈ f ⁻¹' V' := by rw [hpre']; exact hxW
      exact hxPre
    rcases hInter.inter_open_nonempty V' hV' hV'ne with ⟨y, hyV', hyInter⟩
    obtain ⟨x', hfx'⟩ := hf y
    refine ⟨x', ?_, ?_⟩
    · have hxPre : x' ∈ f ⁻¹' V' := by
        change f x' ∈ V'
        rw [hfx']
        exact hyV'
      rw [hpre'] at hxPre
      exact hxPre
    · change f x' ∈ ⋂ n, V n
      rw [hfx']
      exact hyInter
  have hEq : (⋂ n, U n) = f ⁻¹' (⋂ n, V n) := by
    ext x
    simp only [mem_iInter, mem_preimage]
    constructor
    · intro hx n
      have hx' : x ∈ f ⁻¹' V n := by rw [hpre n]; exact hx n
      exact hx'
    · intro hx n
      have hx' : x ∈ f ⁻¹' V n := by exact hx n
      rw [hpre n] at hx'
      exact hx'
  simpa only [hEq] using hpull

/-- The [homeomorphism between primitive spectra formed using two sufficiently large
representation universes](goal) keeps every primitive ideal fixed and preserves the
Jacobson topology.

The equivalence keeps the underlying
kernel set fixed; universe adequacy, rather than a new spectral hypothesis, supplies
the representations in its two directions. -/
noncomputable def primitiveSpectrum_universe_homeomorph {A : Type u}
    [NonUnitalCStarAlgebra A] :
    Helpers.PrimitiveSpectrum.{u, max u v} A ≃ₜ
      Helpers.PrimitiveSpectrum.{u, max u w} A := by
  classical
  let e : Helpers.PrimitiveSpectrum.{u, max u v} A ≃
      Helpers.PrimitiveSpectrum.{u, max u w} A :=
    Equiv.subtypeEquivRight fun P ↦ by
      constructor
      · rintro ⟨t, ht⟩
        obtain ⟨σ, hσ⟩ :=
          HilbertRepresentation.exists_kernel_model.{u, max u v, w} (Quotient.out t)
        refine ⟨Quotient.mk _ σ, ?_⟩
        change σ.kernel = P
        exact hσ.trans ((congrArg algebraKernel (Quotient.out_eq t)).trans ht)
      · rintro ⟨t, ht⟩
        obtain ⟨σ, hσ⟩ :=
          HilbertRepresentation.exists_kernel_model.{u, max u w, v} (Quotient.out t)
        refine ⟨Quotient.mk _ σ, ?_⟩
        change σ.kernel = P
        exact hσ.trans ((congrArg algebraKernel (Quotient.out_eq t)).trans ht)
  refine { toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply continuous_generateFrom_iff.mpr
    rintro _ ⟨a, rfl⟩
    change IsOpen (primitiveKernelOpen (A := A) a)
    exact isOpen_generateFrom_of_mem ⟨a, rfl⟩
  · apply continuous_generateFrom_iff.mpr
    rintro _ ⟨a, rfl⟩
    change IsOpen (primitiveKernelOpen (A := A) a)
    exact isOpen_generateFrom_of_mem ⟨a, rfl⟩

/-- If [f is surjective](hyp:hf) and [induces the topology of its domain](hyp:hi) and [its domain
is a Baire space](hyp:hX), then [its target is a Baire space](goal). -/
-- @node: baireSpace_of_surjective_isInducing_domain
lemma baireSpace_of_surjective_isInducing_domain {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (hf : Function.Surjective f) (hi : IsInducing f) (hX : BaireSpace X) : BaireSpace Y := by
  refine ⟨fun U hU hUdense ↦ ?_⟩
  have hpre (n : ℕ) : Dense (f ⁻¹' U n) := by
    refine dense_iff_inter_open.mpr fun W hW hWne ↦ ?_
    obtain ⟨V, hV, rfl⟩ := hi.isOpen_iff.mp hW
    obtain ⟨x, hx⟩ := hWne
    obtain ⟨y, hyV, hyU⟩ := (hUdense n).inter_open_nonempty V hV ⟨f x, hx⟩
    obtain ⟨z, rfl⟩ := hf y
    exact ⟨z, hyV, hyU⟩
  have h := hX.baire_property (fun n ↦ f ⁻¹' U n) (fun n ↦ (hU n).preimage hi.continuous) hpre
  rw [← preimage_iInter] at h
  refine (hf.denseRange.dense_image hi.continuous h).mono ?_
  exact image_preimage_subset f _

/-- [The space of irreducible representation classes of every complex C*-algebra is a Baire
space](goal). -/
-- @node: spectrum_baireSpace
theorem spectrum_baireSpace {A : Type u} [NonUnitalCStarAlgebra A] : BaireSpace (Spectrum A) :=
  baireSpace_of_surjective_isInducing (spectrumToolkitKernel (A := A))
    spectrumToolkitKernel_surjective spectrumToolkitKernel_isInducing
    Toolkit.Tricks.Analysis.Normed.primitiveSpectrum_baireSpace

/-- [The primitive spectrum of every complex C*-algebra is a Baire space](goal): Blackadar,
*Operator Algebras*, II.6.5.14 (printed p. 115). -/
-- @node: blackadar_primitive_spectrum_baire
theorem blackadar_primitive_spectrum_baire {A : Type u} [NonUnitalCStarAlgebra A] :
    BaireSpace (Helpers.PrimitiveSpectrum.{u, u + 1} A) := by
  have hSmall : BaireSpace (Helpers.PrimitiveSpectrum.{u, u} A) :=
    baireSpace_of_surjective_isInducing_domain (primitiveKernelMap (A := A))
      (primitiveKernelMap_surjective (A := A)) (primitiveKernelMap_isInducing (A := A))
      spectrum_baireSpace
  exact (primitiveSpectrum_universe_homeomorph.{u, u + 1, u} (A := A)).symm.baireSpace

/-- [The primitive-spectrum Baire assertion holds](goal). -/
-- @node: primitiveSpectrumBaire
theorem primitiveSpectrumBaire : PrimitiveSpectrumBaire.{u} :=
  fun _ _ ↦ blackadar_primitive_spectrum_baire

/-- If [a subset of the representation spectrum is closed](hyp:hC),
[it is a Baire space with its subspace topology](goal).

For
I = idealOfSet C complement, the existing quotient-dual homeomorphism identifies C
with the dual of A/I, which is a Baire space. -/
-- @node: closed_spectrum_subspace_baire
lemma closed_spectrum_subspace_baire {A : Type u} [NonUnitalCStarAlgebra A]
    (C : Set (Spectrum A)) (hC : IsClosed C) : BaireSpace C := by
  classical
  let I : TwoSidedIdeal A := idealOfSet (Cᶜ)
  have hI : IsClosed (I : Set A) := idealOfSet_isClosed (Cᶜ)
  have hIopen : idealOpenSet I = Cᶜ :=
    idealOpenSet_idealOfSet_eq hC.isOpen_compl
  have hHull : dualIdealHull I = C := by
    have hComplement : dualIdealHull I = (idealOpenSet I)ᶜ := by
      ext t
      change (I : Set A) ⊆ algebraKernel t ↔ ¬ (¬ (I : Set A) ⊆ algebraKernel t)
      exact not_not.symm
    rw [hComplement, hIopen, compl_compl]
  let Q := ClosedIdealQuotient I hI
  have hQ : BaireSpace (Spectrum Q) := spectrum_baireSpace
  let e : Spectrum Q ≃ₜ dualIdealHull I := quotientDualHomeomorph I hI
  letI : BaireSpace (Spectrum Q) := hQ
  exact (e.trans (Homeomorph.setCongr hHull)).baireSpace

/-- For every complex C*-algebra, [every closed subset of its representation spectrum
is a Baire space with its subspace topology](goal). -/
-- @node: spectrum_fellHereditarilyBaire
lemma spectrum_fellHereditarilyBaire {A : Type u} [NonUnitalCStarAlgebra A] :
    FellHereditarilyBaire (Spectrum A) := by
  intro C hC
  exact closed_spectrum_subspace_baire C hC

/-- Given [a subset of the representation spectrum](hyp:C) and [the assumption that it
is closed](hyp:hC), the [quotient-spectrum homeomorphism](goal) identifies that subset,
with its subspace topology, with the spectrum of the algebra modulo the ideal associated
with the complementary open set. -/
noncomputable def spectrum_quotient_homeomorph_closed {A : Type u}
    [NonUnitalCStarAlgebra A] (C : Set (Spectrum A)) (hC : IsClosed C) :
    Spectrum (ClosedIdealQuotient (idealOfSet Cᶜ) (idealOfSet_isClosed Cᶜ)) ≃ₜ C := by
  classical
  have hHull : dualIdealHull (idealOfSet Cᶜ) = C := by
    have hComplement :
        dualIdealHull (idealOfSet Cᶜ) = (idealOpenSet (idealOfSet Cᶜ))ᶜ := by
      ext t
      change ((idealOfSet Cᶜ : TwoSidedIdeal A) : Set A) ⊆ algebraKernel t ↔
        ¬ (¬ ((idealOfSet Cᶜ : TwoSidedIdeal A) : Set A) ⊆ algebraKernel t)
      exact not_not.symm
    rw [hComplement, idealOpenSet_idealOfSet_eq hC.isOpen_compl, compl_compl]
  exact (quotientDualHomeomorph (idealOfSet Cᶜ) (idealOfSet_isClosed Cᶜ)).trans
    (Homeomorph.setCongr hHull)

end Papers.LiminaryCharacterization20261113
