module

public import Papers.LiminaryCharacterization20261113.Helpers.UnitizationCharacter

/-! # The topology of the summand spectra in the scalar unitization -/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Filter Helpers TopologicalSpace
open scoped Topology ENNReal ComplexOrder CStarAlgebra

set_option maxHeartbeats 1000000

/-- [For any element of a complex C*-algebra, the set of unitary equivalence classes of
irreducible nondegenerate representations that do not annihilate that element is open
in the spectrum](goal). -/
-- @node: spectrum_kernelOpen_isOpen
lemma spectrum_kernelOpen_isOpen {A : Type} [NonUnitalCStarAlgebra A] (a : A) :
    IsOpen (kernelOpen (A := A) a : Set (Spectrum A)) := by
  have h : IsOpen (primitiveKernelOpen (A := A) a) :=
    isOpen_generateFrom_of_mem ⟨a, rfl⟩
  exact h.preimage primitiveKernelMap_continuous

/-- If [the inverse image under a map between spectra of the nonvanishing set of each target
algebra element is the nonvanishing set of its assigned source algebra element](hyp:h),
[the map between spectra is continuous](goal). -/
-- @node: spectrumMap_continuous_of_kernelOpen
lemma spectrumMap_continuous_of_kernelOpen {A B : Type}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : Spectrum A → Spectrum B) (g : B → A)
    (h : ∀ b, f ⁻¹' kernelOpen b = kernelOpen (g b)) : Continuous f := by
  apply (primitiveKernelMap_isInducing (A := B)).continuous_iff.mpr
  change Continuous[_, generateFrom (Set.range (primitiveKernelOpen (A := B)))]
    (primitiveKernelMap ∘ f)
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨b, rfl⟩
  change IsOpen (f ⁻¹' kernelOpen b)
  rw [h]
  exact spectrum_kernelOpen_isOpen _

/-- If [an assignment from target algebra elements to source algebra elements is
surjective](hyp:hg) and [a map between their spectra pulls back each target nonvanishing set
to the nonvanishing set of the assigned source element](hyp:h), [the source spectrum has
exactly the topology induced by that map](goal). -/
-- @node: spectrumMap_isInducing_of_kernelOpen
lemma spectrumMap_isInducing_of_kernelOpen {A B : Type}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : Spectrum A → Spectrum B) (g : B → A) (hg : Function.Surjective g)
    (h : ∀ b, f ⁻¹' kernelOpen b = kernelOpen (g b)) : Topology.IsInducing f := by
  refine ⟨(spectrumMap_continuous_of_kernelOpen f g h).le_induced.antisymm ?_⟩
  change induced f _ ≤ induced (primitiveKernelMap (A := A))
    (generateFrom (Set.range (primitiveKernelOpen (A := A))))
  rw [induced_generateFrom_eq]
  apply le_generateFrom
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  change @IsOpen _ (induced f _) (kernelOpen a)
  obtain ⟨b, rfl⟩ := hg a
  exact ⟨kernelOpen b, spectrum_kernelOpen_isOpen b, h b⟩

/-- [The inverse image under a component spectrum inclusion of the nonvanishing set of a
unitized c₀ element is the nonvanishing set of that element's selected coordinate](goal). -/
-- @node: unitizationSpectrumComponent_preimage_kernelOpen
lemma unitizationSpectrumComponent_preimage_kernelOpen (D : ℕ → BundledUnitalCStar)
    (n : ℕ) (z : Unitization ℂ (c0Sum (fun n ↦ (D n).1))) :
    unitizationSpectrumComponent D n ⁻¹' kernelOpen z =
      kernelOpen (unitizationCoordinate D n z) := by
  ext t
  refine Quotient.inductionOn t ?_
  intro π
  rfl

/-- [The coordinate pullback map from a component spectrum into the spectrum of the
unitized c₀ direct sum is continuous](goal). -/
-- @node: unitizationSpectrumComponent_continuous
@[fun_prop] lemma unitizationSpectrumComponent_continuous (D : ℕ → BundledUnitalCStar)
    (n : ℕ) : Continuous (unitizationSpectrumComponent D n) := by
  exact spectrumMap_continuous_of_kernelOpen _ (unitizationCoordinate D n)
    (unitizationSpectrumComponent_preimage_kernelOpen D n)

/-- [Each component spectrum has exactly the topology induced by its coordinate pullback
map into the spectrum of the unitized c₀ direct sum](goal). -/
-- @node: unitizationSpectrumComponent_isInducing
lemma unitizationSpectrumComponent_isInducing (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    Topology.IsInducing (unitizationSpectrumComponent D n) := by
  exact spectrumMap_isInducing_of_kernelOpen _ (unitizationCoordinate D n)
    (unitizationCoordinate_surjective D n)
    (unitizationSpectrumComponent_preimage_kernelOpen D n)

/-- [The image of a component spectrum in the spectrum of the unitized c₀ direct sum is
exactly the set of representation classes that do not annihilate that component's unit](goal). -/
-- @node: unitizationSpectrumComponent_range
lemma unitizationSpectrumComponent_range (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    Set.range (unitizationSpectrumComponent D n) =
      kernelOpen (Unitization.inr (c0SumSingle D n 1)) := by
  ext t
  refine Quotient.inductionOn t ?_
  intro π
  change (∃ s, unitizationSpectrumComponent D n s = Quotient.mk _ π) ↔
    π.ρ (Unitization.inr (c0SumSingle D n 1)) ≠ 0
  constructor
  · rintro ⟨s, hs⟩
    revert hs
    refine Quotient.inductionOn s ?_
    intro σ hs hz
    have : Nontrivial σ.H := σ.nontrivial
    have hk := HilbertRepresentation.kernel_eq_of_unitaryEquivalent (Quotient.exact hs)
    have hmem : Unitization.inr (c0SumSingle D n 1) ∈ π.kernel := hz
    rw [← hk] at hmem
    change (pullbackRepresentation (unitizationCoordinate D n).toNonUnitalStarAlgHom
      (unitizationCoordinate_surjective D n) σ).ρ _ = 0 at hmem
    rw [unitizationComponent_representation_unit] at hmem
    obtain ⟨x, hx⟩ := exists_ne (0 : σ.H)
    apply hx
    exact congrArg (fun T : σ.H →L[ℂ] σ.H ↦ T x) hmem
  · intro hn
    refine ⟨Quotient.mk _ (unitizationSummandRepresentation D π n hn), ?_⟩
    exact Quotient.sound (unitizationSummandRepresentation_pullback D π n hn)

/-- [The image of each component spectrum is open in the spectrum of the unitized
c₀ direct sum](goal). -/
-- @node: unitizationSpectrumComponent_isOpen_range
lemma unitizationSpectrumComponent_isOpen_range (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    IsOpen (Set.range (unitizationSpectrumComponent D n)) := by
  rw [unitizationSpectrumComponent_range]
  exact spectrum_kernelOpen_isOpen _

/-- [The coordinate pullback map from each component spectrum into the spectrum of the
unitized c₀ direct sum is a homeomorphism onto an open subspace](goal). -/
-- @node: unitizationSpectrumComponent_isOpenEmbedding
lemma unitizationSpectrumComponent_isOpenEmbedding (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    Topology.IsOpenEmbedding (unitizationSpectrumComponent D n) :=
  ⟨⟨unitizationSpectrumComponent_isInducing D n,
      unitizationSpectrumComponent_injective D n⟩,
    unitizationSpectrumComponent_isOpen_range D n⟩

/-- [The complement of a component spectrum's image is exactly the set of representation
classes that do not annihilate the identity minus that component's unit](goal). -/
-- @node: unitizationSpectrumComponent_compl_range
lemma unitizationSpectrumComponent_compl_range (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    (Set.range (unitizationSpectrumComponent D n))ᶜ =
      kernelOpen (1 - Unitization.inr (c0SumSingle D n 1)) := by
  rw [unitizationSpectrumComponent_range]
  ext t
  refine Quotient.inductionOn t ?_
  intro π
  have : Nontrivial π.H := π.nontrivial
  have h10 : (1 : π.H →L[ℂ] π.H) ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : π.H)
    exact hx (congrArg (fun T : π.H →L[ℂ] π.H ↦ T x) h)
  change ¬ (π.ρ (Unitization.inr (c0SumSingle D n 1)) ≠ 0) ↔
    π.ρ (1 - Unitization.inr (c0SumSingle D n 1)) ≠ 0
  rw [map_sub, representation_map_one]
  rcases unitization_summand_unit_zero_or_one D π n with h | h <;> simp [h, h10]

/-- [The image of each component spectrum in the spectrum of the unitized c₀ direct sum
is both closed and open](goal). -/
-- @node: unitizationSpectrumComponent_isClopen_range
lemma unitizationSpectrumComponent_isClopen_range (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    IsClopen (Set.range (unitizationSpectrumComponent D n)) := by
  refine ⟨?_, unitizationSpectrumComponent_isOpen_range D n⟩
  rw [← isOpen_compl_iff, unitizationSpectrumComponent_compl_range]
  exact spectrum_kernelOpen_isOpen _

/-- [The canonical bijection from the one-point compactification of the disjoint union of
component spectra to the spectrum of the unitized c₀ direct sum sends open sets to open
sets](goal). -/
-- @node: unitizationSpectrumEquiv_isOpenMap
lemma unitizationSpectrumEquiv_isOpenMap (D : ℕ → BundledUnitalCStar) :
    IsOpenMap (unitizationSpectrumEquiv D) := by
  intro V hV
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y, hy, rfl⟩
  induction y using OnePoint.rec with
  | coe y =>
    let U : Set (Spectrum (D y.1).1) :=
      (fun t ↦ (↑(⟨y.1, t⟩ : Σ n, Spectrum (D n).1) :
        OnePoint (Σ n, Spectrum (D n).1))) ⁻¹' V
    have hU : IsOpen U := hV.preimage
      (OnePoint.continuous_coe.comp continuous_sigmaMk)
    have hopen := (unitizationSpectrumComponent_isOpenEmbedding D y.1).isOpenMap U hU
    apply Filter.mem_of_superset (hopen.mem_nhds ⟨y.2, hy, rfl⟩)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨↑(⟨y.1, t⟩ : Σ n, Spectrum (D n).1), ht, rfl⟩
  | infty =>
    let s : Set ℕ := {n | ¬ ∀ t : Spectrum (D n).1,
      (↑(⟨n, t⟩ : Σ n, Spectrum (D n).1) : OnePoint (Σ n, Spectrum (D n).1)) ∈ V}
    have hs : s.Finite :=
      Filter.eventually_cofinite.mp
        (onePoint_sigma_eventually_whole_components (hV.mem_nhds hy))
    let W := ⋂ n ∈ s, (Set.range (unitizationSpectrumComponent D n))ᶜ
    have hW : IsOpen W := hs.isOpen_biInter fun n _ ↦
      (unitizationSpectrumComponent_isClopen_range D n).isClosed.isOpen_compl
    have hmem : unitizationSpectrumEquiv D OnePoint.infty ∈ W := by
      simp only [W, mem_iInter, mem_compl_iff, mem_range]
      intro n _ ⟨t, ht⟩
      exact unitizationSpectrumComponent_ne_character D n t ht
    apply Filter.mem_of_superset (hW.mem_nhds hmem)
    intro t ht
    obtain ⟨y, rfl⟩ := (unitizationSpectrumEquiv D).surjective t
    induction y using OnePoint.rec with
    | infty => exact ⟨OnePoint.infty, hy, rfl⟩
    | coe y =>
      have hns : y.1 ∉ s := by
        intro hn
        exact (mem_iInter.mp (mem_iInter.mp ht y.1) hn) ⟨y.2, rfl⟩
      have hyV : (↑y : OnePoint (Σ n, Spectrum (D n).1)) ∈ V :=
        (not_not.mp hns) y.2
      exact ⟨↑y, hyV, rfl⟩

/-- [The inverse of the canonical spectrum bijection, from the spectrum of the unitized
c₀ direct sum to the one-point compactification of the disjoint union of component spectra,
is continuous](goal). -/
-- @node: unitizationSpectrumEquiv_symm_continuous
@[fun_prop] lemma unitizationSpectrumEquiv_symm_continuous (D : ℕ → BundledUnitalCStar) :
    Continuous (unitizationSpectrumEquiv D).symm :=
  (unitizationSpectrumEquiv D).continuous_symm_iff.mpr
    (unitizationSpectrumEquiv_isOpenMap D)

/-- If [an element of a unital complex C*-algebra is invertible](hyp:ha), [its image in any
irreducible nondegenerate representation is a nonzero operator](goal). -/
-- @node: representation_isUnit_ne_zero
lemma representation_isUnit_ne_zero {A : Type} [CStarAlgebra A]
    (π : HilbertRepresentation.{0, 0} A) {a : A} (ha : IsUnit a) : π.ρ a ≠ 0 := by
  have : Nontrivial π.H := π.nontrivial
  intro hz
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h := congrArg π.ρ hb
  rw [map_mul, hz, zero_mul, representation_map_one] at h
  obtain ⟨x, hx⟩ := exists_ne (0 : π.H)
  exact hx (congrArg (fun T : π.H →L[ℂ] π.H ↦ T x) h.symm)

/-- If [an element of a unital complex C*-algebra is invertible](hyp:ha), [every point of the
spectrum belongs to that element's nonvanishing open set](goal). -/
-- @node: spectrum_mem_kernelOpen_of_isUnit
lemma spectrum_mem_kernelOpen_of_isUnit {A : Type} [CStarAlgebra A]
    {a : A} (ha : IsUnit a) (t : Spectrum A) : t ∈ kernelOpen a := by
  refine Quotient.inductionOn t ?_
  intro π
  exact representation_isUnit_ne_zero π ha

/-- For a sequence of compact spaces, if [a subset of the one-point compactification of
their disjoint union has open intersection with the disjoint union](hyp:hV) and [whenever
it contains infinity it contains every point of all but finitely many components](hyp:hevent),
[the subset is open in the one-point compactification](goal). -/
-- @node: onePoint_sigma_isOpen_of_eventually_whole_components
lemma onePoint_sigma_isOpen_of_eventually_whole_components
    {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)] [∀ n, CompactSpace (Y n)]
    (V : Set (OnePoint (Σ n, Y n)))
    (hV : IsOpen ((↑) ⁻¹' V : Set (Σ n, Y n)))
    (hevent : OnePoint.infty ∈ V →
      ∀ᶠ n in cofinite, ∀ y : Y n, (↑(⟨n, y⟩ : Σ n, Y n) : OnePoint (Σ n, Y n)) ∈ V) :
    IsOpen V := by
  apply OnePoint.isOpen_def.mpr
  refine ⟨?_, hV⟩
  intro hInfty
  let s : Set ℕ := {n | ¬ ∀ y : Y n,
    (↑(⟨n, y⟩ : Σ n, Y n) : OnePoint (Σ n, Y n)) ∈ V}
  have hs : s.Finite := Filter.eventually_cofinite.mp (hevent hInfty)
  have hcompact : IsCompact (s.sigma (fun _ ↦ Set.univ : ∀ n, Set (Y n))) :=
    Set.isCompact_sigma hs fun _ _ ↦ isCompact_univ
  apply hcompact.of_isClosed_subset hV.isClosed_compl
  rintro ⟨n, y⟩ hy
  exact ⟨fun hn ↦ hy (hn y), Set.mem_univ _⟩

/-- If [each component algebra is nontrivial and preliminary and has compact Hausdorff
spectrum](hyp:hD), [the canonical bijection from the one-point compactification of the
disjoint union of component spectra to the spectrum of the unitized c₀ direct sum is
continuous](goal). -/
-- @node: unitizationSpectrumEquiv_continuous
@[fun_prop] lemma unitizationSpectrumEquiv_continuous (D : ℕ → BundledUnitalCStar)
    (hD : UnitizationSpectrumDomain D) : Continuous (unitizationSpectrumEquiv D) := by
  have : ∀ n, CompactSpace (Spectrum (D n).1) := fun n ↦ (hD n).2.2.1
  apply (primitiveKernelMap_isInducing
    (A := Unitization ℂ (c0Sum (fun n ↦ (D n).1)))).continuous_iff.mpr
  change Continuous[_, generateFrom (Set.range primitiveKernelOpen)]
    (primitiveKernelMap ∘ unitizationSpectrumEquiv D)
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨z, rfl⟩
  change IsOpen (unitizationSpectrumEquiv D ⁻¹' kernelOpen z)
  apply onePoint_sigma_isOpen_of_eventually_whole_components
  · apply isOpen_sigma_iff.mpr
    intro n
    change IsOpen (unitizationSpectrumComponent D n ⁻¹' kernelOpen z)
    exact (spectrum_kernelOpen_isOpen z).preimage
      (unitizationSpectrumComponent_continuous D n)
  · intro hInfty
    have hz : z.fst ≠ 0 := by
      intro hzero
      apply hInfty
      change (characterRepresentation (scalarQuotientCharacter _)).ρ z = 0
      ext x
      rw [characterRepresentation_scalar_action]
      change z.fst • x = 0
      rw [hzero, zero_smul]
    filter_upwards [unitizationCoordinate_eventually_isUnit D (fun n ↦ (hD n).1) z hz]
      with n hn
    intro t
    change unitizationSpectrumComponent D n t ∈ kernelOpen z
    change t ∈ unitizationSpectrumComponent D n ⁻¹' kernelOpen z
    rw [unitizationSpectrumComponent_preimage_kernelOpen]
    exact spectrum_mem_kernelOpen_of_isUnit hn t

end Papers.LiminaryCharacterization20261113
