module
public import Papers.LiminaryCharacterization20261113.Helpers.QuotientRepresentation

/-!
# Ideal and quotient representation spectra

The actual restriction, extension, quotient pullback, and quotient factor constructions
induce maps on unitary-equivalence classes.  This file identifies their ranges and develops
the corresponding topology from the kernel-open generators.
-/

@[expose] public section

open Set Topology TopologicalSpace
open scoped CStarAlgebra

universe u v

namespace Papers.LiminaryCharacterization20261113.Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- For [an ideal I](hyp:I) in [a C*-algebra A](hyp:A), the [dual open set associated
with I consists of the irreducible representation classes whose kernels do not contain I](goal). -/
def dualIdealOpen (I : TwoSidedIdeal A) : Set (AlgebraDual.{u, v} A) :=
  {t | ¬ (I : Set A) ⊆ algebraKernel t}

/-- For [an ideal I](hyp:I) in [a C*-algebra A](hyp:A), the [dual hull of I consists
of the irreducible representation classes whose kernels contain I](goal). -/
def dualIdealHull (I : TwoSidedIdeal A) : Set (AlgebraDual.{u, v} A) :=
  {t | (I : Set A) ⊆ algebraKernel t}

/-- For [an irreducible representation π](hyp:π), [the kernel of its unitary-equivalence
class equals the kernel of π](goal). -/
theorem algebraKernel_mk (π : HilbertRepresentation.{u, v} A) :
    algebraKernel (Quotient.mk _ π) = π.kernel := rfl

/-- For [an ideal I](hyp:I) and [an irreducible representation π](hyp:π), [I is contained
in the kernel of π if and only if every element of I acts as the zero operator under π](goal). -/
-- keep: This equivalence converts ideal annihilation into kernel containment.
theorem ideal_annihilated_iff (I : TwoSidedIdeal A)
    (π : HilbertRepresentation.{u, v} A) :
    (I : Set A) ⊆ π.kernel ↔ ∀ a ∈ I, π.ρ a = 0 := Iff.rfl

/-- For [an ideal I](hyp:I) and [an irreducible representation π](hyp:π), [I is not contained
in the kernel of π if and only if some element of I acts as a nonzero operator under π](goal). -/
theorem ideal_not_annihilated_iff (I : TwoSidedIdeal A)
    (π : HilbertRepresentation.{u, v} A) :
    ¬ (I : Set A) ⊆ π.kernel ↔ ∃ a ∈ I, π.ρ a ≠ 0 := by
  constructor
  · intro h
    by_contra h'
    apply h
    intro a ha
    by_contra hzero
    exact h' ⟨a, ha, hzero⟩
  · rintro ⟨a, ha, hne⟩ h
    exact hne (h ha)

/-- For [an irreducible representation π](hyp:π), [some element of the algebra acts as
a nonzero operator under π](goal). -/
theorem HilbertRepresentation.exists_nonzero_action {B : Type u}
    [NonUnitalCStarAlgebra B] (π : HilbertRepresentation.{u, v} B) :
    ∃ b : B, π.ρ b ≠ 0 := by
  classical
  by_contra h
  have hz : ∀ b : B, π.ρ b = 0 := by
    intro b
    by_contra hb
    exact h ⟨b, hb⟩
  have hs : (⨆ b : B, LinearMap.range (π.ρ b).toLinearMap) = ⊥ := by
    apply le_antisymm
    · apply iSup_le
      intro b
      simp [hz b]
    · exact bot_le
  have hcl : (⊥ : Submodule ℂ π.H).topologicalClosure = ⊤ := by
    simpa [hs] using π.nondegenerate_operatorRanges
  have htopbot : (⊤ : Submodule ℂ π.H) ≠ ⊥ := by
    let := π.nontrivial
    intro htop
    obtain ⟨x, hx⟩ := exists_ne (0 : π.H)
    have hxbot : x ∈ (⊥ : Submodule ℂ π.H) := by
      rw [← htop]
      exact Submodule.mem_top
    change x = 0 at hxbot
    exact hx hxbot
  have hbotTop : (⊥ : Submodule ℂ π.H) = ⊤ := by simpa using hcl
  exact htopbot hbotTop.symm

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI), [an irreducible representation σ
of I](hyp:σ), and [an ambient element a](hyp:a), [the extension of σ sends a to zero
if and only if σ sends every product ab, with b in I, to zero](goal). -/
theorem idealExtensionRepresentation_zero_iff (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A))
    (σ : HilbertRepresentation.{u, v} (idealSubalgebra I hI)) (a : A) :
    (idealExtensionRepresentation I hI σ).ρ a = 0 ↔
      ∀ b : idealSubalgebra I hI, σ.ρ (idealLeftMultiplication I hI a b) = 0 := by
  constructor
  · intro h b
    change idealExtensionOperator I hI σ a = 0 at h
    ext x
    have hx := congrArg (fun T : σ.H →L[ℂ] σ.H ↦ T (σ.ρ b x)) h
    rw [idealExtensionOperator_apply_generator] at hx
    exact hx
  · intro h
    change idealExtensionOperator I hI σ a = 0
    apply idealRepresentation_operator_ext I hI σ
    intro b x
    rw [idealExtensionOperator_apply_generator]
    exact congrArg (fun T : σ.H →L[ℂ] σ.H ↦ T x) (h b)

/-- For [an ideal I](hyp:I) in [a C*-algebra A](hyp:A) that [is closed](hyp:hI), the
[extension map on unitary duals sends each irreducible representation class of I to
the class of its extension to A on the same Hilbert space](goal). -/
noncomputable def idealExtensionDualMap (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) :
    AlgebraDual.{u, v} (idealSubalgebra I hI) → AlgebraDual.{u, v} A :=
  Quotient.map (idealExtensionRepresentation I hI) (by
    intro π τ h
    exact (idealExtensionRepresentation_unitaryEquivalent_iff I hI π τ).mpr h)

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI) and [an irreducible representation
σ of I](hyp:σ), [applying the dual extension map to the class of σ gives the class
of the extended representation](goal). -/
theorem idealExtensionDualMap_mk (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    (σ : HilbertRepresentation.{u, v} (idealSubalgebra I hI)) :
    idealExtensionDualMap I hI (Quotient.mk _ σ) =
      Quotient.mk _ (idealExtensionRepresentation I hI σ) := rfl

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI), [the extension map from the unitary
dual of I to the ambient unitary dual is injective](goal). -/
theorem idealExtensionDualMap_injective (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) :
    Function.Injective (idealExtensionDualMap.{u, v} I hI) := by
  intro t s
  refine Quotient.inductionOn₂ t s ?_
  intro π τ h
  apply Quotient.sound
  exact (idealExtensionRepresentation_unitaryEquivalent_iff I hI π τ).mp
    (Quotient.exact h)

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI), [a representation class t of I](hyp:t),
and [an ambient element a](hyp:a), [a belongs to the kernel of the extension of t if
and only if every product ab, with b in I, belongs to the kernel of t](goal). -/
theorem mem_algebraKernel_idealExtensionDualMap_iff (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A))
    (t : AlgebraDual.{u, v} (idealSubalgebra I hI)) (a : A) :
    a ∈ algebraKernel (idealExtensionDualMap I hI t) ↔
      ∀ b : idealSubalgebra I hI,
        idealLeftMultiplication I hI a b ∈ algebraKernel t := by
  refine Quotient.inductionOn t ?_
  intro σ
  change (idealExtensionRepresentation I hI σ).ρ a = 0 ↔
    ∀ b, σ.ρ (idealLeftMultiplication I hI a b) = 0
  exact idealExtensionRepresentation_zero_iff I hI σ a

/-- For [a C*-algebra A](hyp:A), [the topology on its unitary dual is generated by the
sets of representation classes in which a fixed algebra element acts nontrivially](goal). -/
theorem algebraDualTopology_eq_generateFrom (A : Type u) [NonUnitalCStarAlgebra A] :
    (inferInstance : TopologicalSpace (AlgebraDual.{u, v} A)) =
      generateFrom (Set.range (kernelOpen (A := A))) := by
  change TopologicalSpace.induced (primitiveKernelMap (A := A))
    (generateFrom (Set.range (primitiveKernelOpen (A := A)))) = _
  rw [induced_generateFrom_eq]
  congr 1
  ext U
  constructor
  · rintro ⟨V, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, primitiveKernelMap_preimage_open a⟩
  · rintro ⟨a, rfl⟩
    exact ⟨primitiveKernelOpen a, ⟨a, rfl⟩, primitiveKernelMap_preimage_open a⟩

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI) and [an element b of I](hyp:b),
[the inverse image under extension of the ambient classes where b acts nontrivially
is exactly the set of classes of I where b acts nontrivially](goal). -/
theorem idealExtensionDualMap_preimage_idealKernelOpen (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) (b : idealSubalgebra I hI) :
    idealExtensionDualMap I hI ⁻¹' kernelOpen (b : A) = kernelOpen b := by
  ext t
  refine Quotient.inductionOn t ?_
  intro σ
  change (idealExtensionRepresentation I hI σ).ρ (b : A) ≠ 0 ↔ σ.ρ b ≠ 0
  rw [idealExtensionRepresentation_on_ideal]
  rfl

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI) and [an ambient element a](hyp:a),
[the inverse image under extension of the classes where a acts nontrivially is the
union, over b in I, of the ideal representation classes where ab acts nontrivially](goal). -/
theorem idealExtensionDualMap_preimage_kernelOpen (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) (a : A) :
    idealExtensionDualMap.{u, v} I hI ⁻¹' kernelOpen a =
      ⋃ b : idealSubalgebra I hI, kernelOpen (idealLeftMultiplication I hI a b) := by
  classical
  ext t
  change a ∉ algebraKernel (idealExtensionDualMap I hI t) ↔ _
  rw [mem_algebraKernel_idealExtensionDualMap_iff]
  simp only [not_forall, mem_iUnion, kernelOpen, mem_ofPred_eq]

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI), [the extension map from the unitary
dual of I to the ambient unitary dual is continuous](goal). -/
theorem idealExtensionDualMap_continuous (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) :
    Continuous (idealExtensionDualMap.{u, v} I hI) := by
  apply (primitiveKernelMap_isInducing (A := A)).continuous_iff.mpr
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨a, rfl⟩
  rw [Set.preimage_comp, primitiveKernelMap_preimage_open,
    idealExtensionDualMap_preimage_kernelOpen]
  apply isOpen_iUnion
  intro b
  exact isOpen_induced (f := primitiveKernelMap (A := idealSubalgebra I hI))
    (isOpen_generateFrom_of_mem ⟨idealLeftMultiplication I hI a b, rfl⟩)

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI), [the topology on the unitary dual
of I equals the topology induced by its extension map into the ambient unitary dual](goal). -/
theorem idealExtensionDualMap_isInducing (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) : IsInducing (idealExtensionDualMap.{u, v} I hI) := by
  have hcomp : IsInducing (primitiveKernelMap (A := A) ∘ idealExtensionDualMap I hI) := by
    constructor
    refine (primitiveKernelMap_continuous (A := A)).comp
      (idealExtensionDualMap_continuous I hI) |>.le_induced.antisymm ?_
    change induced (primitiveKernelMap (A := A) ∘ idealExtensionDualMap I hI)
      primitiveSpectrumTopology ≤
        (inferInstance : TopologicalSpace
          (AlgebraDual.{u, v} (idealSubalgebra I hI)))
    rw [algebraDualTopology_eq_generateFrom (A := idealSubalgebra I hI)]
    change induced (primitiveKernelMap (A := A) ∘ idealExtensionDualMap I hI)
      inferInstance ≤ generateFrom
        (Set.range (kernelOpen (A := idealSubalgebra I hI)))
    apply le_generateFrom
    rintro _ ⟨b, rfl⟩
    refine ⟨primitiveKernelOpen (b : A),
      isOpen_generateFrom_of_mem ⟨(b : A), rfl⟩, ?_⟩
    rw [Set.preimage_comp, primitiveKernelMap_preimage_open,
      idealExtensionDualMap_preimage_idealKernelOpen]
  exact (primitiveKernelMap_isInducing (A := A)).of_comp_iff.mp hcomp

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI), [extension is a topological embedding
of the unitary dual of I into the ambient unitary dual](goal). -/
theorem idealExtensionDualMap_isEmbedding (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) : IsEmbedding (idealExtensionDualMap.{u, v} I hI) :=
  ⟨idealExtensionDualMap_isInducing I hI, idealExtensionDualMap_injective I hI⟩

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI), [the range of the dual extension
map is exactly the set of ambient representation classes whose kernels do not contain I](goal). -/
theorem range_idealExtensionDualMap (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) :
    Set.range (idealExtensionDualMap.{u, v} I hI) = dualIdealOpen.{u, v} I := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    refine Quotient.inductionOn s ?_
    intro σ hkill
    obtain ⟨b, hne⟩ := HilbertRepresentation.exists_nonzero_action σ
    have hz := hkill b.2
    change (idealExtensionRepresentation I hI σ).ρ (b : A) = 0 at hz
    rw [idealExtensionRepresentation_on_ideal] at hz
    exact hne hz
  · intro ht
    let π := Quotient.out t
    have hk : π.kernel = algebraKernel t :=
      congrArg algebraKernel (Quotient.out_eq t)
    have hn : ¬ (I : Set A) ⊆ π.kernel := by
      rw [hk]
      exact ht
    obtain ⟨a, ha, hne⟩ := (ideal_not_annihilated_iff I π).mp hn
    let σ := idealRestrictionRepresentation I hI π ⟨a, ha, hne⟩
    refine ⟨Quotient.mk _ σ, ?_⟩
    have hφ : idealExtensionStarAlgHom I hI σ = π.ρ :=
      idealExtensionStarAlgHom_unique I hI σ π.ρ (fun _ ↦ rfl)
    have hclass : idealExtensionDualMap I hI (Quotient.mk _ σ) = Quotient.mk _ π := by
      apply Quotient.sound
      refine ⟨LinearIsometryEquiv.refl ℂ π.H, ?_⟩
      intro a x
      change idealExtensionStarAlgHom I hI σ a x = π.ρ a x
      rw [hφ]
      rfl
    exact hclass.trans (Quotient.out_eq t)

/-- For [an ideal I](hyp:I) in [a C*-algebra A](hyp:A) that [is closed](hyp:hI), the
[ideal dual homeomorphism identifies the unitary dual of I with the ambient open
subset of representation classes whose kernels do not contain I, by extension](goal). -/
noncomputable def idealDualHomeomorph (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) :
    AlgebraDual.{u, v} (idealSubalgebra I hI) ≃ₜ dualIdealOpen.{u, v} I :=
  (idealExtensionDualMap_isEmbedding I hI).toHomeomorph.trans
    (Homeomorph.setCongr (range_idealExtensionDualMap I hI))

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI) and [a representation class t of I](hyp:t),
[the ambient class obtained from the ideal dual homeomorphism equals the extension of t](goal). -/
theorem idealDualHomeomorph_apply_coe (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A))
    (t : AlgebraDual.{u, v} (idealSubalgebra I hI)) :
    (idealDualHomeomorph I hI t).1 = idealExtensionDualMap I hI t := rfl

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI) and [a representation class t of I](hyp:t),
[the ideal dual homeomorphism preserves the Hilbert space dimension of t](goal). -/
theorem representationDimension_idealDualHomeomorph (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A))
    (t : AlgebraDual.{u, v} (idealSubalgebra I hI)) :
    representationDimension (idealDualHomeomorph I hI t).1 = representationDimension t := by
  change representationDimension (idealExtensionDualMap I hI t) = representationDimension t
  refine Quotient.inductionOn t ?_
  intro σ
  rw [idealExtensionDualMap_mk, representationDimension_mk, representationDimension_mk]
  rfl

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI), [an element b of I](hyp:b), and
[a representation class t of I](hyp:t), [the rank of b in the ambient class given by
the ideal dual homeomorphism equals its rank in t](goal). -/
theorem elementRank_idealDualHomeomorph (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) (b : idealSubalgebra I hI)
    (t : AlgebraDual.{u, v} (idealSubalgebra I hI)) :
    elementRank (b : A) (idealDualHomeomorph I hI t).1 = elementRank b t := by
  change elementRank (b : A) (idealExtensionDualMap I hI t) = elementRank b t
  refine Quotient.inductionOn t ?_
  intro σ
  rw [idealExtensionDualMap_mk, elementRank_mk, elementRank_mk]
  exact idealExtensionRepresentation_closedRangeDimension I hI σ b

/-- For [an ideal I](hyp:I) in [a C*-algebra A](hyp:A), the [primitive ideal hull of I
is the set of primitive ideals of A that contain I](goal). -/
def primitiveIdealHull (I : TwoSidedIdeal A) : Set (PrimitiveSpectrum.{u, v} A) :=
  {P | (I : Set A) ⊆ P.1}

/-- For [an ideal I](hyp:I), [the set of primitive ideals containing I is closed in the
hull-kernel topology on the primitive spectrum](goal). -/
theorem primitiveIdealHull_isClosed (I : TwoSidedIdeal A) :
    IsClosed (primitiveIdealHull.{u, v} I) := by
  rw [← isOpen_compl_iff]
  have hcomp : (primitiveIdealHull.{u, v} I)ᶜ =
      ⋃ a : I, primitiveKernelOpen (a : A) := by
    ext P
    simp [primitiveIdealHull, primitiveKernelOpen, Set.not_subset]
  rw [hcomp]
  apply isOpen_iUnion
  intro a
  exact isOpen_generateFrom_of_mem ⟨(a : A), rfl⟩

/-- For [an ideal I](hyp:I), [the set of irreducible representation classes whose kernels
contain I is closed in the unitary dual](goal). -/
theorem dualIdealHull_isClosed (I : TwoSidedIdeal A) : IsClosed (dualIdealHull.{u, v} I) := by
  have hEq : dualIdealHull.{u, v} I =
      primitiveKernelMap (A := A) ⁻¹' primitiveIdealHull I := by
    ext t
    rfl
  rw [hEq]
  exact (primitiveIdealHull_isClosed I).preimage
    (primitiveKernelMap_continuous (A := A))

/-- For [an ideal I](hyp:I) in [a C*-algebra A](hyp:A) that [is closed](hyp:hI), the
[quotient dual map sends each irreducible representation class of A modulo I to its
class on A by composition with the quotient map](goal). -/
noncomputable def quotientDualMap (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) :
    AlgebraDual.{u, v} (ClosedIdealQuotient I hI) → AlgebraDual.{u, v} A :=
  Quotient.map
    (pullbackRepresentation (closedIdealQuotientMap I hI)
      (closedIdealQuotientMap_surjective I hI)) (by
        intro π τ h
        exact (pullbackRepresentation_unitaryEquivalent_iff
          (closedIdealQuotientMap I hI) (closedIdealQuotientMap_surjective I hI) π τ).mpr h)

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI) and [an irreducible representation
π of the quotient by I](hyp:π), [the quotient dual map sends the class of π to the
class of its composition with the quotient map](goal). -/
theorem quotientDualMap_mk (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    (π : HilbertRepresentation.{u, v} (ClosedIdealQuotient I hI)) :
    quotientDualMap I hI (Quotient.mk _ π) =
      Quotient.mk _ (pullbackRepresentation (closedIdealQuotientMap I hI)
        (closedIdealQuotientMap_surjective I hI) π) := rfl

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI) and [a representation class t of
the quotient by I](hyp:t), [the kernel of its pullback to the ambient algebra equals
the inverse image of the kernel of t under the quotient map](goal). -/
theorem algebraKernel_quotientDualMap (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A))
    (t : AlgebraDual.{u, v} (ClosedIdealQuotient I hI)) :
    algebraKernel (quotientDualMap I hI t) =
      closedIdealQuotientMap I hI ⁻¹' algebraKernel t := by
  refine Quotient.inductionOn t ?_
  intro π
  ext a
  change (pullbackRepresentation (closedIdealQuotientMap I hI)
      (closedIdealQuotientMap_surjective I hI) π).ρ a = 0 ↔
    π.ρ (closedIdealQuotientMap I hI a) = 0
  rfl

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI), [the range of the quotient dual
map is exactly the set of ambient representation classes whose kernels contain I](goal). -/
theorem range_quotientDualMap (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) :
    Set.range (quotientDualMap.{u, v} I hI) = dualIdealHull.{u, v} I := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    refine Quotient.inductionOn s ?_
    intro π
    change (I : Set A) ⊆
      (pullbackRepresentation (closedIdealQuotientMap I hI)
        (closedIdealQuotientMap_surjective I hI) π).kernel
    intro a ha
    change π.ρ (closedIdealQuotientMap I hI a) = 0
    rw [(closedIdealQuotientMap_eq_zero_iff I hI a).2 ha, map_zero]
  · intro ht
    let π := Quotient.out t
    have hk : π.kernel = algebraKernel t :=
      congrArg algebraKernel (Quotient.out_eq t)
    have hker : (I : Set A) ⊆ π.kernel := by
      rw [hk]
      exact ht
    refine ⟨Quotient.mk _ (quotientFactorRepresentation I hI π hker), ?_⟩
    have hclass : quotientDualMap I hI
        (Quotient.mk _ (quotientFactorRepresentation I hI π hker)) = Quotient.mk _ π := by
      apply Quotient.sound
      exact pullback_quotientFactor_unitaryEquivalent I hI π hker
    exact hclass.trans (Quotient.out_eq t)

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI), [pullback along the quotient map
is injective on irreducible representation classes](goal). -/
theorem quotientDualMap_injective (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) : Function.Injective (quotientDualMap.{u, v} I hI) := by
  intro t s h
  revert h
  refine Quotient.inductionOn₂ t s ?_
  intro π τ h
  apply Quotient.sound
  exact (pullbackRepresentation_unitaryEquivalent_iff
    (closedIdealQuotientMap I hI) (closedIdealQuotientMap_surjective I hI) π τ).mp
      (Quotient.exact h)

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI) and [an ambient element a](hyp:a),
[the inverse image under the quotient dual map of the classes where a acts nontrivially
is exactly the set of quotient representation classes where the image of a acts nontrivially](goal). -/
theorem quotientDualMap_preimage_kernelOpen (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) (a : A) :
    quotientDualMap.{u, v} I hI ⁻¹' kernelOpen a =
      kernelOpen (closedIdealQuotientMap I hI a) := by
  ext t
  refine Quotient.inductionOn t ?_
  intro π
  change (pullbackRepresentation (closedIdealQuotientMap I hI)
    (closedIdealQuotientMap_surjective I hI) π).ρ a ≠ 0 ↔
      π.ρ (closedIdealQuotientMap I hI a) ≠ 0
  rfl

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI), [pullback along the quotient map
is continuous from the quotient unitary dual to the ambient unitary dual](goal). -/
theorem quotientDualMap_continuous (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) : Continuous (quotientDualMap.{u, v} I hI) := by
  apply (primitiveKernelMap_isInducing (A := A)).continuous_iff.mpr
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨a, rfl⟩
  rw [Set.preimage_comp, primitiveKernelMap_preimage_open,
    quotientDualMap_preimage_kernelOpen]
  exact isOpen_induced (f := primitiveKernelMap
    (A := ClosedIdealQuotient I hI))
      (isOpen_generateFrom_of_mem ⟨closedIdealQuotientMap I hI a, rfl⟩)

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI), [the topology on the unitary dual
of the quotient by I equals the topology induced by its pullback map into the ambient
unitary dual](goal). -/
theorem quotientDualMap_isInducing (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) : IsInducing (quotientDualMap.{u, v} I hI) := by
  have hcomp : IsInducing (primitiveKernelMap (A := A) ∘ quotientDualMap I hI) := by
    constructor
    refine (primitiveKernelMap_continuous (A := A)).comp
      (quotientDualMap_continuous I hI) |>.le_induced.antisymm ?_
    change induced (primitiveKernelMap (A := A) ∘ quotientDualMap I hI)
      primitiveSpectrumTopology ≤
        (inferInstance : TopologicalSpace
          (AlgebraDual.{u, v} (ClosedIdealQuotient I hI)))
    rw [algebraDualTopology_eq_generateFrom
      (A := ClosedIdealQuotient I hI)]
    apply le_generateFrom
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := closedIdealQuotientMap_surjective I hI b
    refine ⟨primitiveKernelOpen a,
      isOpen_generateFrom_of_mem ⟨a, rfl⟩, ?_⟩
    rw [Set.preimage_comp, primitiveKernelMap_preimage_open,
      quotientDualMap_preimage_kernelOpen]
  exact (primitiveKernelMap_isInducing (A := A)).of_comp_iff.mp hcomp

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI), [pullback along the quotient map
is a topological embedding of the quotient unitary dual into the ambient unitary dual](goal). -/
theorem quotientDualMap_isEmbedding (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) : IsEmbedding (quotientDualMap.{u, v} I hI) :=
  ⟨quotientDualMap_isInducing I hI, quotientDualMap_injective I hI⟩

/-- For [an ideal I](hyp:I) in [a C*-algebra A](hyp:A) that [is closed](hyp:hI), the
[quotient dual homeomorphism identifies the unitary dual of A modulo I with the
ambient representation classes whose kernels contain I, by quotient pullback](goal). -/
noncomputable def quotientDualHomeomorph (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) :
    AlgebraDual.{u, v} (ClosedIdealQuotient I hI) ≃ₜ dualIdealHull.{u, v} I :=
  (quotientDualMap_isEmbedding I hI).toHomeomorph.trans
    (Homeomorph.setCongr (range_quotientDualMap I hI))

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI) and [a representation class t of
the quotient by I](hyp:t), [the ambient class obtained from the quotient dual
homeomorphism equals the pullback of t along the quotient map](goal). -/
theorem quotientDualHomeomorph_apply_coe (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A))
    (t : AlgebraDual.{u, v} (ClosedIdealQuotient I hI)) :
    (quotientDualHomeomorph I hI t).1 = quotientDualMap I hI t := rfl

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI) and [a representation class t of
the quotient by I](hyp:t), [the quotient dual homeomorphism preserves the Hilbert
space dimension of t](goal). -/
theorem representationDimension_quotientDualHomeomorph (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A))
    (t : AlgebraDual.{u, v} (ClosedIdealQuotient I hI)) :
    representationDimension (quotientDualHomeomorph I hI t).1 =
      representationDimension t := by
  change representationDimension (quotientDualMap I hI t) = representationDimension t
  refine Quotient.inductionOn t ?_
  intro π
  rw [quotientDualMap_mk, representationDimension_mk, representationDimension_mk]
  rfl

/-- For [an ideal I](hyp:I) that [is closed](hyp:hI), [an ambient element a](hyp:a), and
[a representation class t of the quotient by I](hyp:t), [the rank of a in the ambient
class given by the quotient dual homeomorphism equals the rank of the quotient image
of a in t](goal). -/
theorem elementRank_quotientDualHomeomorph (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) (a : A)
    (t : AlgebraDual.{u, v} (ClosedIdealQuotient I hI)) :
    elementRank a (quotientDualHomeomorph I hI t).1 =
      elementRank (closedIdealQuotientMap I hI a) t := by
  change elementRank a (quotientDualMap I hI t) =
    elementRank (closedIdealQuotientMap I hI a) t
  refine Quotient.inductionOn t ?_
  intro π
  rw [quotientDualMap_mk, elementRank_mk, elementRank_mk]
  exact pullbackRepresentation_closedRangeDimension
    (closedIdealQuotientMap I hI) (closedIdealQuotientMap_surjective I hI) π a

end Papers.LiminaryCharacterization20261113.Helpers
