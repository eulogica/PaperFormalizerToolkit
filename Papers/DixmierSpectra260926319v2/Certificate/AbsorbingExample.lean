module

public import Papers.DixmierSpectra260926319v2.Certificate.CuntzSpectra
public import Papers.DixmierSpectra260926319v2.Certificate.KatsuraWordToeplitzProperties
public import Papers.DixmierSpectra260926319v2.Certificate.NuclearTheorems
public import Papers.DixmierSpectra260926319v2.Certificate.ProductSpectrumEmbedding
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicStructuralProperties
public import Toolkit.Staging.CStarTensorNorms.EssentialRepresentation
public import Toolkit.Staging.NuclearTensorPowers.TensorNorms

/-!
# A purely infinite algebra that absorbs 𝒪₂ and has a larger spectrum

Let B be the simple exact crossed product of the paper and let 𝒫 be its Fock algebra. The paper's
algebra B' is the spatial tensor product of 𝒫 with 𝒪₂. We prove that B' is separable, unital,
simple, purely infinite, exact and not nuclear, and that the equivalence of its pure states is
strictly above that of the pure states of 𝒪₂. The tensor product of 𝒫 with the infinite tensor power
of 𝒪₂ has the same properties. We prove that it is also isomorphic to its spatial tensor product
with 𝒪₂. By a theorem of Elliott, which is not used here, 𝒪₂ is isomorphic to its infinite tensor
power, and so the two algebras are isomorphic. -/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
  Toolkit.Tricks.Analysis.Normed Toolkit.Staging.NuclearTensorPowers
  Toolkit.Staging.NuclearCompressions DiscreteFullGroupCStar
open scoped CStarAlgebra TensorProduct InnerProductSpace

universe u i

attribute [local instance] weakDualBorel polishSpace_pureStateWeakStar borelSpace_weakDualBorel

/-! ### The Fock algebra -/

/-- [A unital algebra in which y* y divides 1 in this form for each y ≠ 0](hyp:h) [is a simple
ring](goal). -/
theorem isSimpleRing_of_exists_star_mul_mul_eq_one {D : Type u} [CStarAlgebra D] [Nontrivial D]
    (h : ∀ y : D, y ≠ 0 → ∃ z, star z * (star y * y) * z = 1) : IsSimpleRing D := by
  refine ⟨⟨fun J ↦ or_iff_not_imp_left.mpr fun hJ ↦ ?_⟩⟩
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ J, y ≠ 0 := by
    by_contra h1
    push Not at h1
    refine hJ (le_antisymm (fun y hy ↦ ?_) bot_le)
    rw [h1 y hy]
    exact TwoSidedIdeal.zero_mem _
  obtain ⟨z, hz⟩ := h y hy0
  have h1 : (1 : D) ∈ J := by
    rw [← hz]
    exact J.mul_mem_right _ _ (J.mul_mem_left _ _ (J.mul_mem_left _ _ hy))
  refine le_antisymm le_top fun x _ ↦ ?_
  rw [← mul_one x]
  exact J.mul_mem_left _ _ h1

section Fock

variable {C : Type} [CStarAlgebra C] {ρ : C →⋆ₐ[ℂ] (GNSModel ℕ →L[ℂ] GNSModel ℕ)}

set_option maxHeartbeats 2000000 in
-- the instances of the universal algebra take long to unify
/-- [The Fock algebra of a faithful representation of an exact C*-algebra](hyp:hρ,hC) [is
exact](goal). -/
theorem FockAlgebra.exact (hρ : Function.Injective ρ) (hC : CStarExact.{0, 0} C) :
    CStarExact.{0, 0} (FockAlgebra ρ) := by
  let _ := CStarAlgebra.spectralOrder C
  let _ := CStarAlgebra.spectralOrderedRing C
  exact (wordToeplitz_exact ρ hρ hC).of_starAlgEquiv (toeplitzFockEquiv ρ hρ)

/-- [The inclusion of the Fock algebra in the operators on the Fock space](goal). -/
def fockInclusion (ρ : C →⋆ₐ[ℂ] (GNSModel ℕ →L[ℂ] GNSModel ℕ)) : FockAlgebra ρ →⋆ₐ[ℂ]
    (WordHilbertSum ℕ (GNSModel ℕ) →L[ℂ] WordHilbertSum ℕ (GNSModel ℕ)) :=
  (fockSubalgebra ρ).subtype

lemma fockInclusion_injective (ρ : C →⋆ₐ[ℂ] (GNSModel ℕ →L[ℂ] GNSModel ℕ)) :
    Function.Injective (fockInclusion ρ) := Subtype.val_injective

end Fock

/-! ### Pure infiniteness -/

section PurelyInfinite

variable {A N E : Type u} {I : Type i} [CStarAlgebra A] [CStarAlgebra N] [CStarAlgebra E]
  {α : A →⋆ₐ[ℂ] E} {σ : I → N →⋆ₐ[ℂ] E}

/-- **Pure infiniteness of tensor products**: let [E be the tensor product of A and N](hyp:h). If [A
is separable and purely infinite](hyp:hA), [N has an excising sequence](hyp:hv) and [E is
simple](hyp:hE), then [E is purely infinite](goal). -/
theorem exists_star_mul_mul_eq_one_of_unique [Nontrivial A] [SeparableSpace A] [Unique I]
    (h : IsTensorPower α σ) (hA : ∀ y : A, y ≠ 0 → ∃ z, star z * (star y * y) * z = 1)
    (hv : ∃ v : ℕ → N, IsExcisingSequence v) (hE : IsSimpleRing E) {y : E} (hy : y ≠ 0) :
    ∃ z, star z * (star y * y) * z = 1 := by
  obtain ⟨f, hf⟩ := exists_isPureState A
  obtain ⟨w, hw⟩ := exists_isExcisingSequence_of_purelyInfinite hA
    (pureStateGNS ⟨f, hf⟩).isIrreducibleAction
  obtain ⟨v, hv⟩ := hv
  have hG : Generates (Set.range α ∪ Set.range (σ default)) := by
    have h1 := h.generates
    rwa [show ⋃ i, Set.range (σ i) = Set.range (σ default) from iSup_unique _] at h1
  exact (hw.mul (fun x m ↦ (h.left default m x).symm) hG hv).exists_star_mul_mul_eq_one hE hy

end PurelyInfinite

/-! ### Tensor powers over the Fock algebra -/

/-- [The separable unital C*-algebra E is simple, purely infinite and exact, and the equivalence of
the pure states of each separable nuclear C*-algebra is strictly below that of the pure states of
E](goal). -/
structure IsExactAboveNuclear (E : Type) [CStarAlgebra E] [SeparableSpace E] : Prop where
  simple : IsSimpleRing E
  purelyInfinite (y : E) (hy : y ≠ 0) : ∃ z, star z * (star y * y) * z = 1
  exact : CStarExact.{0, 0} E
  strict (D : Type) [NonUnitalCStarAlgebra D] [SeparableSpace D]
    (hD : HasUniqueCStarTensorNorm.{0, 0} D) :
    StrictBorelReduces (pureStateGNSEquivalent (A := D)) (pureStateGNSEquivalent (A := E))

/-- [Such an algebra](hyp:h) [is not nuclear](goal). -/
theorem IsExactAboveNuclear.not_nuclear {E : Type} [CStarAlgebra E] [SeparableSpace E]
    (h : IsExactAboveNuclear E) : ¬ HasUniqueCStarTensorNorm.{0, 0} E := fun hE ↦
  (h.strict E hE).2 (h.strict E hE).1

section Power

variable {C N E : Type} {I : Type i} [CStarAlgebra C] [CStarAlgebra N] [CStarAlgebra E]
  [PartialOrder N] [StarOrderedRing N] [SeparableSpace C] [SeparableSpace N]
  {ρ : C →⋆ₐ[ℂ] (GNSModel ℕ →L[ℂ] GNSModel ℕ)} {α : FockAlgebra ρ →⋆ₐ[ℂ] E}
  {σ : I → N →⋆ₐ[ℂ] E}

/-- Let [ρ be a faithful representation of C in which only 0 acts by a compact
operator](hyp:hρ,hess), and let [E be the tensor product of the Fock algebra of ρ with a countable
tensor power of N](hyp:h), where [N is simple with the completely positive approximation
property](hyp:hNs,hN) and [C is exact](hyp:hC). Then [E is separable, simple and exact, and the
spectrum of C embeds in the spectrum of E, with Borel lifts](goal). -/
theorem properties_of_isTensorPower_fockAlgebra [Countable I] (hρ : Function.Injective ρ)
    (hess : ∀ a, IsCompactOperator (ρ a) → a = 0) (hC : CStarExact.{0, 0} C)
    (hNs : IsSimpleRing N) (hN : CompletelyPositiveApproximationProperty N)
    (h : IsTensorPower α σ) :
    ∃ _ : SeparableSpace E, IsSimpleRing E ∧ CStarExact.{0, 0} E ∧ SpectrumBorelEmbeds C E := by
  have h1 : Nontrivial E := ⟨1, 0, fun h1 ↦ one_ne_zero (α := FockAlgebra ρ)
    (h.injective (by rw [map_one, map_zero, h1]))⟩
  have h2 : SeparableSpace E := h.separableSpace
  refine ⟨h2, ?_, ?_, ?_⟩
  · exact h.isSimpleRing hNs hN (isSimpleRing_of_exists_star_mul_mul_eq_one fun y hy ↦
      FockAlgebra.exists_star_mul_mul_eq_one ρ hρ hess hy)
  · exact (FockAlgebra.exact hρ hC).of_controls (h.controlsTensorNorms hNs hN)
  · exact (spectrumBorelEmbeds_fockAlgebra hρ (StarAlgEquiv.refl ℂ _)).trans
      (spectrumBorelEmbeds_of_isTensorPower hNs hN h)

end Power

section CuntzPower

variable {C N E : Type} {I : Type i} [CStarAlgebra C] [CStarAlgebra N] [CStarAlgebra E]
  [Nontrivial N] {ρ : C →⋆ₐ[ℂ] (GNSModel ℕ →L[ℂ] GNSModel ℕ)} {α : FockAlgebra ρ →⋆ₐ[ℂ] E}
  {σ : I → N →⋆ₐ[ℂ] E} {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {T : ι → N}

/-- Let [E be a tensor power of N](hyp:h) and let [N be generated by a finite Cuntz family of at
least two elements](hyp:hT,hGen). If [one more factor does not change the index set](hyp:t), then
[E is isomorphic to its spatial tensor product with N](goal). -/
theorem absorbs_of_isCuntzFamily {A : Type} [CStarAlgebra A] {α : A →⋆ₐ[ℂ] E}
    (hT : IsCuntzFamily T) (hGen : GeneratesCStarAlgebra T) (h : IsTensorPower α σ)
    (t : I ≃ Option I) {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : E →⋆ₐ[ℂ] (H →L[ℂ] H)} {θ : N →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hπ : Function.Injective π) (hθ : Function.Injective θ) :
    Nonempty (E ≃⋆ₐ[ℂ] SpatialAlgebra π.toNonUnitalStarAlgHom θ.toNonUnitalStarAlgHom) := by
  let _ := CStarAlgebra.spectralOrder N
  have := CStarAlgebra.spectralOrderedRing N
  exact h.nonempty_equiv_spatialAlgebra ⟨⟨hT.eq_bot_or_eq_top hGen⟩⟩
    (completelyPositiveApproximationProperty_of_isCuntzFamily hT hGen) t hπ hθ

/-- Let the notation be as before, and suppose that [the pure states of each separable nuclear
C*-algebra are strictly below those of C](hyp:hD). If [the tensor power is infinite, or has one
factor](hyp:hI) and [N is generated by a finite Cuntz family of at least two
elements](hyp:hT,hGen), then [E is purely infinite too, and has all properties of the paper's
example](goal). -/
theorem isExactAboveNuclear_of_isTensorPower [SeparableSpace C] [Countable I]
    (hI : Infinite I ∨ Nonempty (Unique I))
    (hρ : Function.Injective ρ) (hess : ∀ a, IsCompactOperator (ρ a) → a = 0)
    (hC : CStarExact.{0, 0} C)
    (hD : ∀ (D : Type) [NonUnitalCStarAlgebra D] [SeparableSpace D],
      HasUniqueCStarTensorNorm.{0, 0} D →
        StrictBorelReduces (pureStateGNSEquivalent (A := D)) (pureStateGNSEquivalent (A := C)))
    (hT : IsCuntzFamily T) (hGen : GeneratesCStarAlgebra T) (h : IsTensorPower α σ) :
    ∃ _ : SeparableSpace E, IsExactAboveNuclear E ∧ SpectrumBorelEmbeds C E := by
  let _ := CStarAlgebra.spectralOrder N
  have := CStarAlgebra.spectralOrderedRing N
  have : SeparableSpace N := hT.separableSpace hGen
  have hNs : IsSimpleRing N := ⟨⟨hT.eq_bot_or_eq_top hGen⟩⟩
  obtain ⟨h1, hE, hEx, hS⟩ := properties_of_isTensorPower_fockAlgebra hρ hess hC hNs
    (completelyPositiveApproximationProperty_of_isCuntzFamily hT hGen) h
  refine ⟨h1, ⟨hE, fun y hy ↦ ?_, hEx, fun D _ _ hD' ↦ ⟨?_, fun h2 ↦ ?_⟩⟩, hS⟩
  · obtain hI | ⟨⟨hI⟩⟩ := hI
    · exact h.exists_star_mul_mul_eq_one
        (IsCuntzFamily.hasOrthogonalIsometries hT (exists_pair_ne ι)) hE hy
    · exact exists_star_mul_mul_eq_one_of_unique h
        (fun y hy ↦ FockAlgebra.exists_star_mul_mul_eq_one ρ hρ hess hy)
        (IsCuntzFamily.exists_isExcisingSequence hT hGen) hE hy
  · exact (hD D hD').1.trans hS.borelReduces
  · exact (hD D hD').2 (hS.borelReduces.trans h2)

end CuntzPower

section CuntzTwo

variable {C : Type} [CStarAlgebra C] [SeparableSpace C]
  {ρ : C →⋆ₐ[ℂ] (GNSModel ℕ →L[ℂ] GNSModel ℕ)}

/-- Let [ρ be a faithful representation of C in which only 0 acts by a compact
operator](hyp:hρ,hess), let [C be exact](hyp:hC), and suppose that [the pure states of each
separable nuclear C*-algebra are strictly below those of C](hyp:hD). Then [the spatial tensor
product of the Fock algebra of ρ with 𝒪₂ is a separable unital C*-algebra that is simple, purely
infinite and exact, the pure states of each separable nuclear C*-algebra are strictly below its
pure states, and the spectrum of C embeds in its spectrum](goal). -/
theorem fockAlgebra_tensor_cuntzTwo (hρ : Function.Injective ρ)
    (hess : ∀ a, IsCompactOperator (ρ a) → a = 0) (hC : CStarExact.{0, 0} C)
    (hD : ∀ (D : Type) [NonUnitalCStarAlgebra D] [SeparableSpace D],
      HasUniqueCStarTensorNorm.{0, 0} D →
        StrictBorelReduces (pureStateGNSEquivalent (A := D)) (pureStateGNSEquivalent (A := C)))
    {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : FockAlgebra ρ →⋆ₐ[ℂ] (H →L[ℂ] H)} {θ : CuntzAlgebra 2 →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hπ : Function.Injective π) (hθ : Function.Injective θ) :
    ∃ (E : Type) (_ : CStarAlgebra E) (_ : SeparableSpace E),
      Nonempty (E ≃⋆ₐ[ℂ] SpatialAlgebra π.toNonUnitalStarAlgHom θ.toNonUnitalStarAlgHom) ∧
        IsExactAboveNuclear E ∧ SpectrumBorelEmbeds C E := by
  obtain ⟨E, _, α, σ, h, e⟩ := exists_isTensorPower_equiv_spatialAlgebra hπ hθ
  obtain ⟨h1, h2⟩ := isExactAboveNuclear_of_isTensorPower (Or.inr ⟨inferInstance⟩) hρ hess hC hD
    (CuntzAlgebra.isCuntzFamily 2) (CuntzAlgebra.generates 2) h
  exact ⟨E, inferInstance, h1, e, h2⟩

/-- Let the notation be as before. [The tensor product E of the Fock algebra of ρ with the infinite
tensor power of 𝒪₂ has the same properties, and E is isomorphic to its spatial tensor product with
𝒪₂](goal). -/
theorem fockAlgebra_tensor_infinite_cuntzTwo (hρ : Function.Injective ρ)
    (hess : ∀ a, IsCompactOperator (ρ a) → a = 0) (hC : CStarExact.{0, 0} C)
    (hD : ∀ (D : Type) [NonUnitalCStarAlgebra D] [SeparableSpace D],
      HasUniqueCStarTensorNorm.{0, 0} D →
        StrictBorelReduces (pureStateGNSEquivalent (A := D)) (pureStateGNSEquivalent (A := C))) :
    ∃ (E : Type) (_ : CStarAlgebra E) (_ : SeparableSpace E),
      (∃ (α : FockAlgebra ρ →⋆ₐ[ℂ] E) (σ : ℕ → CuntzAlgebra 2 →⋆ₐ[ℂ] E), IsTensorPower α σ) ∧
        IsExactAboveNuclear E ∧ SpectrumBorelEmbeds C E ∧
          ∀ {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
            [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
            (π : E →⋆ₐ[ℂ] (H →L[ℂ] H)) (θ : CuntzAlgebra 2 →⋆ₐ[ℂ] (K →L[ℂ] K)),
            Function.Injective π → Function.Injective θ → Nonempty (E ≃⋆ₐ[ℂ]
              SpatialAlgebra π.toNonUnitalStarAlgHom θ.toNonUnitalStarAlgHom) := by
  have h := CuntzTensorPower.isTensorPower (fockInclusion_injective ρ)
  obtain ⟨h1, h2, h3⟩ := isExactAboveNuclear_of_isTensorPower (Or.inl inferInstance) hρ hess hC hD
    (CuntzAlgebra.isCuntzFamily 2) (CuntzAlgebra.generates 2) h
  refine ⟨CuntzTensorPower (fockInclusion ρ), inferInstance, h1, ⟨_, _, h⟩, h2, h3, ?_⟩
  intro H K _ _ _ _ _ _ π θ hπ hθ
  obtain ⟨t⟩ : Nonempty (ℕ ≃ Option ℕ) := nonempty_equiv_of_countable
  exact absorbs_of_isCuntzFamily (CuntzAlgebra.isCuntzFamily 2) (CuntzAlgebra.generates 2) h t hπ hθ

end CuntzTwo

/-! ### The example of the paper -/

section Example

attribute [local instance] sl3DyadicCollapseAction sl3DyadicCollapseContinuousAction
  sl3DyadicCollapseGroupCountable

local notation "𝓑" => ReducedPointCrossedProduct SL3Integer SL3DyadicCompletion

set_option maxHeartbeats 1800000 in
-- unfolding the crossed product and its action needs more time
/-- [The crossed product B has a faithful representation on ℓ² in which only 0 acts by a compact
operator, B is exact, and the pure states of each separable nuclear C*-algebra are strictly below
those of B](goal). -/
theorem crossedProduct_facts : ∃ (_ : SeparableSpace 𝓑)
    (ρ : 𝓑 →⋆ₐ[ℂ] (GNSModel ℕ →L[ℂ] GNSModel ℕ)), Function.Injective ρ ∧
      (∀ a, IsCompactOperator (ρ a) → a = 0) ∧ CStarExact.{0, 0} 𝓑 ∧
      ∀ (D : Type) [NonUnitalCStarAlgebra D] [SeparableSpace D],
        HasUniqueCStarTensorNorm.{0, 0} D →
          StrictBorelReduces (pureStateGNSEquivalent (A := D))
            (pureStateGNSEquivalent (A := 𝓑)) := by
  have h1 : SeparableSpace 𝓑 := sl3Dyadic_crossedProduct_separableSpace
  have h2 : Nontrivial 𝓑 := sl3Dyadic_crossedProduct_simple.1
  obtain ⟨ρ, hρ, hess⟩ := exists_faithful_essential_representation 𝓑
  exact ⟨h1, ρ, hρ, hess, sl3DyadicCrossedProduct_exact_of_published_preservation,
    fun D _ _ hD ↦ nuclear_strictBorelReduces_crossedProduct D hD⟩

set_option maxHeartbeats 1800000 in
-- unfolding the crossed product and its action needs more time
/-- **The paper's example**: let ρ be [a faithful representation of the crossed product B on ℓ² in
which only 0 acts by a compact operator](hyp:hρ,hess), and let 𝒫 be its Fock algebra. For [faithful
representations of 𝒫 and 𝒪₂](hyp:hπ,hθ), [the spatial tensor product B' of 𝒫 and 𝒪₂ is a separable
unital C*-algebra that is simple, purely infinite and exact, the pure states of each separable
nuclear C*-algebra are strictly below its pure states, and the spectrum of B embeds in its
spectrum](goal). -/
theorem crossedFock_tensor_cuntzTwo {ρ : 𝓑 →⋆ₐ[ℂ] (GNSModel ℕ →L[ℂ] GNSModel ℕ)}
    (hρ : Function.Injective ρ) (hess : ∀ a, IsCompactOperator (ρ a) → a = 0) {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : FockAlgebra ρ →⋆ₐ[ℂ] (H →L[ℂ] H)} {θ : CuntzAlgebra 2 →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hπ : Function.Injective π) (hθ : Function.Injective θ) :
    ∃ (E : Type) (_ : CStarAlgebra E) (_ : SeparableSpace E) (_ : SeparableSpace 𝓑),
      Nonempty (E ≃⋆ₐ[ℂ] SpatialAlgebra π.toNonUnitalStarAlgHom θ.toNonUnitalStarAlgHom) ∧
        IsExactAboveNuclear E ∧ SpectrumBorelEmbeds 𝓑 E := by
  obtain ⟨h1, -, -, -, hC, hD⟩ := crossedProduct_facts
  obtain ⟨E, h2, h3, h4⟩ := fockAlgebra_tensor_cuntzTwo hρ hess hC hD hπ hθ
  exact ⟨E, h2, h3, h1, h4⟩

set_option maxHeartbeats 1800000 in
-- unfolding the crossed product and its action needs more time
/-- **Two simple 𝒪₂-absorbing algebras with different spectra**: [there is a separable unital
C*-algebra E that is simple, purely infinite, exact and not nuclear, that is isomorphic to its
spatial tensor product with 𝒪₂, and that has pure states strictly above those of 𝒪₂](goal). -/
theorem exists_cuntzTwoAbsorbing_above_cuntzTwo :
    ∃ (E : Type) (_ : CStarAlgebra E) (_ : SeparableSpace E), IsExactAboveNuclear E ∧
      ¬ HasUniqueCStarTensorNorm.{0, 0} E ∧
        (∀ {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
          (π : E →⋆ₐ[ℂ] (H →L[ℂ] H)) (θ : CuntzAlgebra 2 →⋆ₐ[ℂ] (K →L[ℂ] K)),
          Function.Injective π → Function.Injective θ → Nonempty (E ≃⋆ₐ[ℂ]
            SpatialAlgebra π.toNonUnitalStarAlgHom θ.toNonUnitalStarAlgHom)) ∧
          StrictBorelReduces (pureStateGNSEquivalent (A := CuntzAlgebra 2))
            (pureStateGNSEquivalent (A := E)) := by
  obtain ⟨h1, ρ, hρ, hess, hC, hD⟩ := crossedProduct_facts
  obtain ⟨E, h2, h3, -, h5, -, h7⟩ := fockAlgebra_tensor_infinite_cuntzTwo hρ hess hC hD
  exact ⟨E, h2, h3, h5, h5.not_nuclear, h7, h5.strict _ (cuntzAlgebra_nuclear 2 le_rfl)⟩

end Example

end Papers.DixmierSpectra260926319v2.Certificate
