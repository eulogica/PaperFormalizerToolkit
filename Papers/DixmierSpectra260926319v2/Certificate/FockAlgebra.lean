module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSClasswise
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSIdealistic
public import Papers.DixmierSpectra260926319v2.Certificate.DiscreteFullGroupCStar
public import Papers.DixmierSpectra260926319v2.Certificate.FockGNSCodeEquivalence
public import Papers.DixmierSpectra260926319v2.Certificate.GNSQuotientPullback
public import Papers.DixmierSpectra260926319v2.Certificate.IdealisticReductionEmbedding
public import Papers.DixmierSpectra260926319v2.Certificate.KatsuraWordToeplitzUniqueness
public import Papers.DixmierSpectra260926319v2.Certificate.KumjianWordToeplitzProperties
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedNonTypeI
public import Papers.DixmierSpectra260926319v2.Certificate.SubalgebraExactness

/-!
# The Fock algebra of a representation

Let C be a separable unital C*-algebra with a faithful representation ρ on ℓ². The operators of C
and the creation operators on the full Fock space of ℓ² ⊗ C generate a separable unital C*-algebra.
If only 0 acts by a compact operator, it is simple and purely infinite. The spectrum of C embeds in
its spectrum, with Borel lifts.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace Toolkit.Foundations.Operator Toolkit.Tricks.Analysis.Normed
open DiscreteFullGroupCStar Toolkit.Foundations.Operator.Nuclearity

universe u v

/-! ### General facts -/

private theorem exists_dense_seq_zero_eq_one (A : Type*) [TopologicalSpace A] [One A]
    [SeparableSpace A] : ∃ a : ℕ → A, DenseRange a ∧ a 0 = 1 := by
  have : Nonempty A := ⟨1⟩
  obtain ⟨a, ha⟩ := exists_dense_seq A
  refine ⟨fun n ↦ Nat.casesOn n 1 a, ha.mono ?_, rfl⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, rfl⟩

/-- For [a surjective *-homomorphism](hyp:hq) of separable unital C*-algebras, [the spectrum of the
quotient embeds in the spectrum of the algebra, with Borel lifts](goal). -/
theorem nonempty_classwiseEmbedding_of_surjective {A : Type u} {D : Type v} [CStarAlgebra A]
    [CStarAlgebra D] [SeparableSpace A] [SeparableSpace D]
    [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]
    [MeasurableSpace (WeakDual ℂ D)] [BorelSpace (WeakDual ℂ D)]
    {q : A →⋆ₐ[ℂ] D} (hq : Function.Surjective q) :
    letI : PolishSpace {f : WeakDual ℂ A // IsPureState f} := polishSpace_pureStateWeakStar A
    letI : PolishSpace {f : WeakDual ℂ D // IsPureState f} := polishSpace_pureStateWeakStar D
    Nonempty (ClasswiseBorelEmbedding (pureStateGNSBorelPresentation D)
      (pureStateGNSBorelPresentation A)) := by
  obtain ⟨a, ha, ha1⟩ := exists_dense_seq_zero_eq_one A
  obtain ⟨d, hd, hd1⟩ := exists_dense_seq_zero_eq_one D
  exact ⟨pureStateClasswiseEmbedding_of_surjective q hq a ha ha1 d hd hd1⟩

/-- [A Borel map between codes of irreducible representations that preserves and reflects unitary
equivalence](hyp:hF,hiff) [gives an embedding of the spectra with Borel lifts](goal). -/
theorem nonempty_classwiseEmbedding_of_codeMap {A : Type u} {D : Type v} [CStarAlgebra A]
    [CStarAlgebra D] [SeparableSpace A] [SeparableSpace D]
    [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]
    [MeasurableSpace (WeakDual ℂ D)] [BorelSpace (WeakDual ℂ D)]
    {F : GNSIrreducibleCodeSum A → GNSIrreducibleCodeSum D} (hF : Measurable F)
    (hiff : ∀ π σ, GNSCodeUnitaryEquivalent (F π) (F σ) ↔ GNSCodeUnitaryEquivalent π σ) :
    letI : PolishSpace {f : WeakDual ℂ A // IsPureState f} := polishSpace_pureStateWeakStar A
    letI : PolishSpace {f : WeakDual ℂ D // IsPureState f} := polishSpace_pureStateWeakStar D
    Nonempty (ClasswiseBorelEmbedding (pureStateGNSBorelPresentation A)
      (pureStateGNSBorelPresentation D)) := by
  let _ : PolishSpace {f : WeakDual ℂ A // IsPureState f} := polishSpace_pureStateWeakStar A
  let _ : PolishSpace {f : WeakDual ℂ D // IsPureState f} := polishSpace_pureStateWeakStar D
  obtain ⟨a, ha, -⟩ := exists_dense_seq_zero_eq_one A
  obtain ⟨d, hd, hd1⟩ := exists_dense_seq_zero_eq_one D
  obtain ⟨e, -⟩ := classwiseBorelEmbedding_with_forwardLift_of_idealistic_reduction
    (pureStateGNSBorelPresentation A) (pureStateGNSBorelPresentation D)
    (stronglyIdealistic_pureStateGNSSetoid A)
    (gnsCodeFirstVectorPureState ∘ F ∘ pureStateGNSCodeMap a ha)
    (measurable_gnsCodeFirstVectorPureState.comp (hF.comp (measurable_pureStateGNSCodeMap a ha)))
    fun x y ↦ (pureStateGNSEquivalent_iff_codeUnitaryEquivalent a ha x y).trans
      ((hiff _ _).symm.trans (gnsCodeUnitaryEquivalent_iff_firstVector d hd hd1 _ _))
  exact ⟨e⟩

/-- [A nonzero unital C*-algebra has a pure state](goal). -/
theorem exists_isPureState (A : Type u) [CStarAlgebra A] [Nontrivial A] :
    ∃ f : WeakDual ℂ A, IsPureState f := by
  by_contra h
  push Not at h
  obtain ⟨f, hf, h1⟩ := exists_quasiState_apply_star_mul_self_eq_sq_norm (1 : A)
  have h2 := norm_apply_le_of_isPureState (a := star (1 : A) * 1) le_rfl
    (fun f hf ↦ (h f hf).elim) hf
  rw [h1, norm_one] at h2
  norm_num at h2

/-- [A simple unital C*-algebra of infinite dimension](hyp:hA,hInf) [is not of type I](goal). -/
theorem not_isTypeI_of_simple {A : Type u} [CStarAlgebra A]
    (hA : IsTopologicallySimpleCStarAlgebra A) (hInf : ¬ FiniteDimensional ℂ A) :
    ¬ IsTypeI A := by
  intro hI
  have := hA.1
  obtain ⟨f, hf⟩ := exists_isPureState A
  let π : IrreducibleRepresentation A := (pureStateGNS ⟨f, hf⟩).rep
  obtain ⟨v, hv⟩ : ∃ v : π.val.H, v ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : π.val.hom 1 = 0 := ContinuousLinearMap.ext fun v ↦ h _
    have h2 := eq_zero_of_irreducibleRepresentation_compact_of_simple hA hInf π (a := 1)
      (by rw [h1]; exact isCompactOperator_zero)
    exact one_ne_zero h2
  let T := InnerProductSpace.rankOne ℂ v v
  have hT : IsCompactOperator T := by
    dsimp [T]
    rw [InnerProductSpace.rankOne_def']
    exact ((isCompactOperator_id (E := ℂ)).continuous_comp
      (ContinuousLinearMap.toSpanSingleton ℂ v).continuous).comp_clm (innerSL ℂ v)
  obtain ⟨a, ha⟩ := hI π T hT
  have ha0 := eq_zero_of_irreducibleRepresentation_compact_of_simple hA hInf π (a := a)
    (by rw [ha]; exact hT)
  rw [ha0, map_zero] at ha
  exact InnerProductSpace.rankOne_ne_zero (𝕜 := ℂ) hv hv ha.symm

private theorem exists_star_mul_mul_eq_one_of_equiv {D : Type u} {E : Type v} [CStarAlgebra D]
    [CStarAlgebra E] (e : D ≃⋆ₐ[ℂ] E)
    (h : ∀ y : D, star y * y ≠ 0 → ∃ z, star z * (star y * y) * z = 1) {y : E} (hy : y ≠ 0) :
    ∃ z, star z * (star y * y) * z = 1 := by
  have h1 : star (e.symm y) * e.symm y ≠ 0 := fun h ↦ hy <| by
    rw [CStarRing.star_mul_self_eq_zero_iff] at h
    exact (map_eq_zero_iff e.symm e.symm.injective).mp h
  obtain ⟨z, hz⟩ := h _ h1
  refine ⟨e z, ?_⟩
  have h2 := congrArg e hz
  rwa [map_mul, map_mul, map_mul, map_star, map_star, e.apply_symm_apply, map_one] at h2

/-! ### The algebra -/

variable {C : Type u} [CStarAlgebra C] (ρ : C →⋆ₐ[ℂ] (GNSModel ℕ →L[ℂ] GNSModel ℕ))

/-- [The operators on the full Fock space generated by a representation of C on ℓ² and by the
creation operators](goal). -/
def fockSubalgebra : StarSubalgebra ℂ
    (WordHilbertSum ℕ (GNSModel ℕ) →L[ℂ] WordHilbertSum ℕ (GNSModel ℕ)) :=
  wordConcreteToeplitzModel (J := ℕ) (LinearIsometryEquiv.refl ℂ (GNSModel ℕ)) ρ ρ

/-- [The Fock algebra of a representation of C on ℓ²](goal). -/
def FockAlgebra : Type := fockSubalgebra ρ

instance : CStarAlgebra (FockAlgebra ρ) :=
  letI : IsClosed (fockSubalgebra ρ : Set (WordHilbertSum ℕ (GNSModel ℕ) →L[ℂ]
      WordHilbertSum ℕ (GNSModel ℕ))) :=
    StarSubalgebra.isClosed_topologicalClosure (StarAlgebra.adjoin ℂ (wordConcreteGeneratorSet
      (I := ℕ) (J := ℕ) (LinearIsometryEquiv.refl ℂ (GNSModel ℕ)) ρ ρ))
  StarSubalgebra.cstarAlgebra (fockSubalgebra ρ)

instance [SeparableSpace C] : SeparableSpace (FockAlgebra ρ) := by
  let e := LinearIsometryEquiv.refl ℂ (GNSModel ℕ)
  let G := wordConcreteGeneratorSet (I := ℕ) (J := ℕ) e ρ ρ
  have hG : IsSeparable G := by
    refine (isSeparable_range ?_).union (Set.countable_range _).isSeparable
    have h1 := NonUnitalStarAlgHom.norm_apply_le
      (wordCoefficientRepresentation (I := ℕ) (J := ℕ) e ρ ρ).toNonUnitalStarAlgHom
    exact AddMonoidHomClass.continuous_of_bound
      (wordCoefficientRepresentation (I := ℕ) (J := ℕ) e ρ ρ) 1 fun a ↦ by
        rw [one_mul]
        exact h1 a
  obtain ⟨t, htG, ht, hGt⟩ := hG.exists_countable_dense_subset
  have h1 : fockSubalgebra ρ = (StarAlgebra.adjoin ℂ t).topologicalClosure := by
    refine le_antisymm (StarSubalgebra.topologicalClosure_minimal ?_
      (StarSubalgebra.isClosed_topologicalClosure _))
      (StarSubalgebra.topologicalClosure_mono (StarAlgebra.adjoin_mono htG))
    refine StarAlgebra.adjoin_le (hGt.trans ?_)
    exact closure_mono (StarAlgebra.subset_adjoin ℂ t)
  have h2 := topologicalClosure_adjoin_separable_of_countable t ht
  rw [← h1] at h2
  exact h2

/-- The creation operator of the k-th basis vector, [as an element of the Fock algebra](goal). -/
def FockAlgebra.creation (k : ℕ) : FockAlgebra ρ :=
  ⟨wordCreation k, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨k, rfl⟩))⟩

theorem FockAlgebra.star_creation_mul (j k : ℕ) :
    star (creation ρ j) * creation ρ k = if j = k then 1 else 0 := by
  refine Subtype.ext ((wordCreation_star_mul_wordCreation (H := GNSModel ℕ) j k).trans ?_)
  split_ifs <;> rfl

/-- The coefficient inclusion, [a unital *-homomorphism from C to its Fock algebra](goal). -/
def FockAlgebra.coefficient : C →⋆ₐ[ℂ] FockAlgebra ρ :=
  (wordCoefficientRepresentation (I := ℕ) (J := ℕ) (LinearIsometryEquiv.refl ℂ (GNSModel ℕ))
    ρ ρ).codRestrict (fockSubalgebra ρ) fun a ↦ StarSubalgebra.le_topologicalClosure _
      (StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨a, rfl⟩))

/-- If [ρ is faithful](hyp:hρ), then [C embeds in its Fock algebra](goal). -/
theorem FockAlgebra.coefficient_injective (hρ : Function.Injective ρ) :
    Function.Injective (coefficient ρ) := fun _ _ h ↦
  injective_wordCoefficientRepresentation_of_vacuum _ ρ ρ hρ (congrArg Subtype.val h)

instance : Nontrivial (FockAlgebra ρ) := by
  refine ⟨1, 0, fun h ↦ ?_⟩
  have h1 : (1 : WordHilbertSum ℕ (GNSModel ℕ) →L[ℂ] WordHilbertSum ℕ (GNSModel ℕ)) = 0 :=
    congrArg Subtype.val h
  have : Nontrivial (GNSModel ℕ) := gnsPositiveDimensionModel_nontrivial none
  have : Nontrivial (WordHilbertSum ℕ (GNSModel ℕ)) :=
    wordHilbertSum_nontrivial (I := ℕ) (H := GNSModel ℕ)
  exact one_ne_zero h1

/-- [The Fock algebra has infinite dimension](goal). -/
theorem FockAlgebra.not_finiteDimensional : ¬ FiniteDimensional ℂ (FockAlgebra ρ) := by
  intro h
  have hc (x : FockAlgebra ρ) : star (creation ρ 0) * (creation ρ 0 * x) = x := by
    rw [← mul_assoc, star_creation_mul, if_pos rfl, one_mul]
  let L : FockAlgebra ρ →ₗ[ℂ] FockAlgebra ρ := LinearMap.mulLeft ℂ (creation ρ 0)
  have hL : Function.Injective L := fun x y hxy ↦ by
    have h1 : creation ρ 0 * x = creation ρ 0 * y := hxy
    rw [← hc x, h1, hc]
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hL (creation ρ 1)
  have h1 : creation ρ 0 * x = creation ρ 1 := hx
  have h2 : x = 0 := by
    rw [← hc x, h1, star_creation_mul, if_neg zero_ne_one]
  have h3 := star_creation_mul ρ 1 1
  rw [← h1, h2, mul_zero, mul_zero, if_pos rfl] at h3
  exact zero_ne_one h3

section Order

variable [PartialOrder C] [StarOrderedRing C] (hρ : Function.Injective ρ)

/-- The universal Toeplitz algebra of the correspondence ℓ² ⊗ C [is the Fock algebra](goal). -/
def toeplitzFockEquiv :
    UniversalToeplitzAlgebra.{u, u, 0} (wordToeplitzCorrespondence (I := ℕ) ρ hρ) ≃⋆ₐ[ℂ]
      FockAlgebra ρ :=
  wordToeplitzConcreteEquiv ρ hρ (LinearIsometryEquiv.refl ℂ (GNSModel ℕ)) ρ hρ

end Order

set_option maxHeartbeats 2000000 in
-- the instances of the universal algebra take long to unify
/-- **Pure infiniteness**: if [ρ is faithful](hyp:hρ) and [only 0 acts by a compact
operator](hyp:hess), then [for y ≠ 0 there is z with z* y* y z = 1](goal). -/
theorem FockAlgebra.exists_star_mul_mul_eq_one (hρ : Function.Injective ρ)
    (hess : ∀ a, IsCompactOperator (ρ a) → a = 0) {y : FockAlgebra ρ} (hy : y ≠ 0) :
    ∃ z, star z * (star y * y) * z = 1 := by
  let _ := CStarAlgebra.spectralOrder C
  let _ := CStarAlgebra.spectralOrderedRing C
  exact exists_star_mul_mul_eq_one_of_equiv (toeplitzFockEquiv ρ hρ)
    (fun y hy ↦ exists_star_mul_mul_eq_one_word ρ hρ hess hy) hy

/-- If [ρ is faithful](hyp:hρ) and [only 0 acts by a compact operator](hyp:hess), then [the Fock
algebra is simple](goal). -/
theorem FockAlgebra.simple (hρ : Function.Injective ρ)
    (hess : ∀ a, IsCompactOperator (ρ a) → a = 0) :
    IsTopologicallySimpleCStarAlgebra (FockAlgebra ρ) := by
  refine ⟨inferInstance, fun J _ ↦ or_iff_not_imp_left.mpr fun hJ ↦ ?_⟩
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ J, y ≠ 0 := by
    by_contra h
    push Not at h
    refine hJ (le_antisymm (fun y hy ↦ ?_) bot_le)
    rw [h y hy]
    exact TwoSidedIdeal.zero_mem _
  obtain ⟨z, hz⟩ := exists_star_mul_mul_eq_one ρ hρ hess hy0
  have h1 : (1 : FockAlgebra ρ) ∈ J := by
    rw [← hz]
    exact J.mul_mem_right _ _ (J.mul_mem_left _ _ (J.mul_mem_left _ _ hy))
  refine le_antisymm le_top fun x _ ↦ ?_
  rw [← mul_one x]
  exact J.mul_mem_left _ _ h1

/-- If [ρ is faithful](hyp:hρ) and [C is not exact](hyp:hC), then [the Fock algebra is not
exact](goal). -/
theorem FockAlgebra.not_exact (hρ : Function.Injective ρ) (hC : ¬ CStarExact.{u, v} C) :
    ¬ CStarExact.{0, v} (FockAlgebra ρ) := fun h ↦
  hC (h.of_injective (f := (coefficient ρ).toNonUnitalStarAlgHom) (coefficient_injective ρ hρ))

set_option maxHeartbeats 2000000 in
-- the instances of the universal algebra take long to unify
/-- **Fock induction**: if [ρ is faithful](hyp:hρ), then [the spectrum of C embeds in the spectrum
of each C*-algebra isomorphic to its Fock algebra, with Borel lifts](goal). -/
theorem nonempty_fockAlgebra_classwiseEmbedding [SeparableSpace C] (hρ : Function.Injective ρ)
    [MeasurableSpace (WeakDual ℂ C)] [BorelSpace (WeakDual ℂ C)]
    {E : Type v} [CStarAlgebra E] [SeparableSpace E] (e : E ≃⋆ₐ[ℂ] FockAlgebra ρ)
    [MeasurableSpace (WeakDual ℂ E)] [BorelSpace (WeakDual ℂ E)] :
    letI : PolishSpace {f : WeakDual ℂ C // IsPureState f} := polishSpace_pureStateWeakStar C
    letI : PolishSpace {f : WeakDual ℂ E // IsPureState f} := polishSpace_pureStateWeakStar E
    Nonempty (ClasswiseBorelEmbedding (pureStateGNSBorelPresentation C)
      (pureStateGNSBorelPresentation E)) := by
  let _ := CStarAlgebra.spectralOrder C
  let _ := CStarAlgebra.spectralOrderedRing C
  let e₁ := e.trans (toeplitzFockEquiv ρ hρ).symm
  let e₂ : E →⋆ₐ[ℂ] UniversalToeplitzAlgebra.{u, u, 0}
    (wordToeplitzCorrespondence (I := ℕ) ρ hρ) := StarAlgHomClass.toStarAlgHom e₁
  have he : Function.Surjective e₂ := e₁.surjective
  exact nonempty_classwiseEmbedding_of_codeMap
    (F := gnsCodePullback e₂ he ∘ fockGNSCodeInduction ρ hρ)
    ((gnsCodePullback_measurable e₂ he).comp (measurable_fockGNSCodeInduction ρ hρ))
    fun π σ ↦ (gnsCodeUnitaryEquivalent_pullback_iff e₂ he _ _).trans
      (fockGNSCodeInduction_unitaryEquivalent_iff ρ hρ π σ)

end Papers.DixmierSpectra260926319v2.Certificate
