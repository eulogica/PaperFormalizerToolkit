module

public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryIrreducibility
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedSeparation

/-! # Continuity of the hereditary representation correspondence

The kernel identity for compression pulls every kernel-open generator back to
the corresponding ambient kernel-open set, restricted to the local section.
-/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers TopologicalSpace

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- If [f preserves membership in primitive kernels for every section-algebra
element](hyp:hkernel), then [the inverse image under f of the set where b acts
nontrivially equals the restriction to U of the ambient set where b acts
nontrivially](goal). -/
-- @node: sectionHereditary_preimage_kernelOpen
lemma sectionHereditary_preimage_kernelOpen
    {U : Set (Spectrum A)} {a : A}
    (f : U → Spectrum (sectionHereditaryAlgebra U a))
    (hkernel : ∀ (s : U) (b : sectionHereditaryAlgebra U a),
      b ∈ algebraKernel (f s) ↔ (b : A) ∈ algebraKernel s.1)
    (b : sectionHereditaryAlgebra U a) :
    f ⁻¹' kernelOpen b = Subtype.val ⁻¹' kernelOpen (b : A) := by
  ext s
  exact not_congr (hkernel s b)

/-- If [f preserves membership in primitive kernels for every section-algebra
element](hyp:hkernel), then [f is continuous from U to the spectrum of the
hereditary section algebra](goal). -/
-- @node: sectionHereditary_continuous_of_kernel
@[fun_prop] lemma sectionHereditary_continuous_of_kernel
    {U : Set (Spectrum A)} {a : A}
    (f : U → Spectrum (sectionHereditaryAlgebra U a))
    (hkernel : ∀ (s : U) (b : sectionHereditaryAlgebra U a),
      b ∈ algebraKernel (f s) ↔ (b : A) ∈ algebraKernel s.1) : Continuous f := by
  apply (primitiveKernelMap_isInducing (A := sectionHereditaryAlgebra U a)).continuous_iff.mpr
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨b, rfl⟩
  rw [Set.preimage_comp, primitiveKernelMap_preimage_open,
    sectionHereditary_preimage_kernelOpen f hkernel]
  have hb : IsOpen (kernelOpen (b : A)) := by
    have hg : (generateFrom (Set.range (kernelOpen (A := A)))).IsOpen
        (kernelOpen (b : A)) := isOpen_generateFrom_of_mem ⟨(b : A), rfl⟩
    rw [← algebraDualTopology_eq_generateFrom.{u, u} A] at hg
    exact hg
  exact hb.preimage continuous_subtype_val

/-- If [a defines a local section on U around t](hyp:hs), [s belongs to U](hyp:hsU),
and [c acts nontrivially at s](hyp:hc), then [there is an element b of the hereditary
section algebra that acts nontrivially at s and whose set of nontrivial action is
contained in that of c](goal). -/
-- @node: sectionHereditary_kernelOpen_refinement
lemma sectionHereditary_kernelOpen_refinement
    {t : Spectrum A} {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a)
    {s : Spectrum A} (hsU : s ∈ U) {c : A} (hc : s ∈ kernelOpen c) :
    ∃ b : sectionHereditaryAlgebra U a,
      s ∈ kernelOpen (b : A) ∧ kernelOpen (b : A) ⊆ kernelOpen c := by
  have hsI := subset_idealOpenSet_idealOfSet hs.neighborhood.1 hsU
  have hsa := (hs.finiteSupport s hsU).1
  revert hsI hsa hc
  refine Quotient.inductionOn s ?_
  intro π hc hsI hsa
  have haπ : π.ρ a ≠ 0 := (π.closedRangeDimension_pos_iff_nonzero a).mp hsa
  obtain ⟨i, hi, hiπ⟩ := (ideal_not_annihilated_iff (idealOfSet U) π).mp hsI
  obtain ⟨e, he⟩ := representation_exists_nonzero_sandwich π hiπ hc
  obtain ⟨d, hd⟩ := representation_exists_nonzero_sandwich π haπ he
  obtain ⟨g, hg⟩ := representation_exists_nonzero_sandwich π hd haπ
  let b : A := a * (d * (i * e * c) * g) * a
  have hbI : b ∈ idealOfSet U := by
    apply (idealOfSet U).mul_mem_right
    apply (idealOfSet U).mul_mem_left
    apply (idealOfSet U).mul_mem_right
    apply (idealOfSet U).mul_mem_left
    exact (idealOfSet U).mul_mem_right _ _ ((idealOfSet U).mul_mem_right _ _ hi)
  have hbH : b ∈ hereditaryAlgebra a :=
    NonUnitalStarSubalgebra.le_topologicalClosure _
      (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨d * (i * e * c) * g, rfl⟩)
  refine ⟨⟨b, hbI, hbH⟩, ?_, ?_⟩
  · change π.ρ b ≠ 0
    simpa only [b, mul_assoc] using hg
  · intro q
    refine Quotient.inductionOn q ?_
    intro σ hb hc0
    change σ.ρ b ≠ 0 at hb
    change σ.ρ c = 0 at hc0
    apply hb
    simp only [b, map_mul, hc0, mul_zero, zero_mul]

/-- If [a defines a local section on U around t](hyp:hs), [f preserves membership
in primitive kernels for every section-algebra element](hyp:hkernel), and
[V is open in U](hyp:hV), then [there is an open subset W of the hereditary
section spectrum whose inverse image under f is exactly V](goal). -/
-- @node: sectionHereditary_open_lift
lemma sectionHereditary_open_lift
    {t : Spectrum A} {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a)
    (f : U → Spectrum (sectionHereditaryAlgebra U a))
    (hkernel : ∀ (s : U) (b : sectionHereditaryAlgebra U a),
      b ∈ algebraKernel (f s) ↔ (b : A) ∈ algebraKernel s.1)
    {V : Set U} (hV : IsOpen V) :
    ∃ W : Set (Spectrum (sectionHereditaryAlgebra U a)), IsOpen W ∧ f ⁻¹' W = V := by
  classical
  obtain ⟨O, hO, hpre⟩ := isOpen_induced_iff.mp hV
  let C := {b : sectionHereditaryAlgebra U a | kernelOpen (b : A) ⊆ O}
  refine ⟨⋃ b : C, kernelOpen b.1, isOpen_iUnion (fun b ↦ ?_), ?_⟩
  · have hb : IsOpen (primitiveKernelOpen (A := sectionHereditaryAlgebra U a) b.1) :=
      isOpen_generateFrom_of_mem ⟨b.1, rfl⟩
    exact hb.preimage primitiveKernelMap_continuous
  · ext s
    simp only [mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨b, hb⟩
      have hb' : s.1 ∈ kernelOpen (b.1 : A) := (not_congr (hkernel s b.1)).mp hb
      have hsO : s ∈ Subtype.val ⁻¹' O := b.2 hb'
      rwa [hpre] at hsO
    · intro hsV
      have hsO : s.1 ∈ O := by
        change s ∈ Subtype.val ⁻¹' O
        rwa [hpre]
      obtain ⟨c, hc, hcO⟩ := spectrum_open_kernelOpen_refinement hO hsO
      obtain ⟨b, hb, hbc⟩ := sectionHereditary_kernelOpen_refinement hs s.2 hc
      exact ⟨⟨b, hbc.trans hcO⟩, (not_congr (hkernel s b)).mpr hb⟩

/-- If [a defines a local section on U around t](hyp:hs) and [f preserves membership
in primitive kernels for every section-algebra element](hyp:hkernel), then
[the topology on U is exactly the topology induced by f from the hereditary
section spectrum](goal). -/
-- @node: sectionHereditary_isInducing_of_kernel
lemma sectionHereditary_isInducing_of_kernel
    {t : Spectrum A} {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a)
    (f : U → Spectrum (sectionHereditaryAlgebra U a))
    (hkernel : ∀ (s : U) (b : sectionHereditaryAlgebra U a),
      b ∈ algebraKernel (f s) ↔ (b : A) ∈ algebraKernel s.1) :
    Topology.IsInducing f := by
  constructor
  apply (sectionHereditary_continuous_of_kernel f hkernel).le_induced.antisymm
  intro V hV
  exact sectionHereditary_open_lift hs f hkernel hV

/-- If [a defines a local section on U around t](hyp:hs), [the element weight of a
satisfies the weight axioms](hyp:hw), and [f preserves membership in primitive
kernels for every section-algebra element](hyp:hkernel), then [f is injective](goal). -/
-- @node: sectionHereditary_injective_of_kernel
lemma sectionHereditary_injective_of_kernel
    {t : Spectrum A} {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a)
    (hw : IsWeight (elementWeight a))
    (f : U → Spectrum (sectionHereditaryAlgebra U a))
    (hkernel : ∀ (s : U) (b : sectionHereditaryAlgebra U a),
      b ∈ algebraKernel (f s) ↔ (b : A) ∈ algebraKernel s.1) :
    Function.Injective f := by
  have : T0Space U := t0Space_subset_of_weight (elementWeight a) hw.inequality U
    (fun s hsU ↦ (hs.finiteSupport s hsU).2.ne) (fun s hsU ↦ (hs.finiteSupport s hsU).1)
  exact (sectionHereditary_isInducing_of_kernel hs f hkernel).injective

end Papers.LiminaryCharacterization20261113
