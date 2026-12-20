module

public import Papers.LiminaryCharacterization20261113.Helpers.QuotientRankOne

/-! # Transport and zero extension of positive rank-one patches

Star-algebra charts preserve represented closed ranges. Inclusion of a closed ideal
preserves ranks on its spectral open set and gives rank zero on its complement.
These facts transport the homogeneous matrix-field patch into the quotient algebra.
-/

@[expose] public section

universe u v

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]

-- @node: positive_map_nonUnitalStarAlgHom
/-- If [an element is positive in the spectral order](hyp:hb), then [its image under
a nonunital star-algebra homomorphism is positive in the spectral order](goal). -/
lemma positive_map_nonUnitalStarAlgHom {B : Type v} [NonUnitalCStarAlgebra B]
    (φ : B →⋆ₙₐ[ℂ] A) {b : B} (hb : Positive b) : Positive (φ b) := by
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  have hB := CStarAlgebra.spectralOrderedRing B
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  have hA := CStarAlgebra.spectralOrderedRing A
  rw [Positive, StarOrderedRing.nonneg_iff] at hb ⊢
  induction hb using AddSubmonoid.closure_induction with
  | zero => simpa only [map_zero] using (AddSubmonoid.zero_mem _)
  | add x y hx hy ihx ihy => simpa only [map_add] using add_mem ihx ihy
  | mem z hz =>
    obtain ⟨w, rfl⟩ := hz
    exact AddSubmonoid.subset_closure ⟨φ w, by simp [map_star]⟩

-- @node: idealElement_positive_coe
/-- If [an ideal is closed](hyp:hI) and [an element of that ideal is spectrally
positive](hyp:hb), then [the same element is spectrally positive in the ambient algebra](goal). -/
lemma idealElement_positive_coe (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    {b : idealSubalgebra I hI} (hb : Positive b) : Positive (b : A) := by
  exact positive_map_nonUnitalStarAlgHom
    (NonUnitalStarSubalgebraClass.subtype (idealSubalgebra I hI)) hb

-- @node: starAlgEquivSpectrumMap
/-- Given [a star-algebra isomorphism from A to B](hyp:e), the [map from the spectrum
of A to the unitary-equivalence classes of irreducible representations of B](goal)
transports each representation by composition with the inverse isomorphism. -/
noncomputable def starAlgEquivSpectrumMap {B : Type v} [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : Spectrum A → AlgebraDual.{v, u} B :=
  Quotient.map (pullbackRepresentation e.symm.toNonUnitalStarAlgHom e.symm.surjective)
    (fun _ _ h ↦ (pullbackRepresentation_unitaryEquivalent_iff
      e.symm.toNonUnitalStarAlgHom e.symm.surjective _ _).mpr h)

-- @node: elementWeight_starAlgEquivSpectrumMap
/-- [The rank of an element of B at a representation transported through a star-algebra
isomorphism equals the rank of its inverse image at the original spectral point](goal). -/
lemma elementWeight_starAlgEquivSpectrumMap {B : Type v} [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (b : B) (t : Spectrum A) :
    elementRank b (starAlgEquivSpectrumMap e t) = elementWeight (e.symm b) t := by
  induction t using Quotient.inductionOn with
  | h π => rfl

-- @node: positive_rank_one_patch_of_starAlgEquiv
/-- If [B has a positive element with rank at most one at every irreducible representation
and rank one at the image of a chosen spectral point under a star-algebra isomorphism](hyp:hpatch),
then [A has a positive element with rank at most one everywhere and rank one at that
chosen spectral point](goal). -/
lemma positive_rank_one_patch_of_starAlgEquiv {B : Type v} [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (t : Spectrum A)
    (hpatch : ∃ b : B, Positive b ∧ (∀ s : AlgebraDual.{v, u} B, elementRank b s ≤ 1) ∧
      elementRank b (starAlgEquivSpectrumMap e t) = 1) :
    ∃ a : A, Positive a ∧ (∀ s : Spectrum A, elementWeight a s ≤ 1) ∧
      elementWeight a t = 1 := by
  obtain ⟨b, hb, hbound, ht⟩ := hpatch
  refine ⟨e.symm b, positive_map_nonUnitalStarAlgHom e.symm.toNonUnitalStarAlgHom hb,
    ?_, ?_⟩
  · intro s
    rw [← elementWeight_starAlgEquivSpectrumMap e b s]
    exact hbound _
  · rwa [elementWeight_starAlgEquivSpectrumMap] at ht

-- @node: ideal_elementWeight_coe_le_one
/-- If [an ideal is closed](hyp:hI) and [one of its elements has rank at most one at
every spectral point of the ideal](hyp:hb), then [that element, viewed in the ambient
algebra, has rank at most one at any ambient spectral point](goal). -/
lemma ideal_elementWeight_coe_le_one (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) (b : idealSubalgebra I hI)
    (hb : ∀ s : Spectrum (idealSubalgebra I hI), elementWeight b s ≤ 1)
    (t : Spectrum A) : elementWeight (b : A) t ≤ 1 := by
  by_cases ht : t ∈ idealOpenSet I
  · let s := (idealDualHomeomorph I hI).symm ⟨t, ht⟩
    have hs : (idealDualHomeomorph I hI s).1 = t :=
      congrArg Subtype.val ((idealDualHomeomorph I hI).apply_symm_apply ⟨t, ht⟩)
    rw [← hs]
    change elementRank (b : A) (idealDualHomeomorph I hI s).1 ≤ 1
    rw [elementRank_idealDualHomeomorph]
    exact hb s
  · rw [ideal_elementWeight_eq_zero_off_open I hI b t ht]
    exact zero_le

-- @node: positive_rank_one_patch_of_ideal
/-- If [an ideal is closed](hyp:hI) and [it contains a positive element with rank at most
one throughout its spectrum and rank one at a chosen point](hyp:hpatch), then [the
ambient algebra contains a positive element with rank at most one everywhere and rank
one at the corresponding ambient spectral point](goal). -/
lemma positive_rank_one_patch_of_ideal (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) (s : Spectrum (idealSubalgebra I hI))
    (hpatch : ∃ b : idealSubalgebra I hI, Positive b ∧
      (∀ q : Spectrum (idealSubalgebra I hI), elementWeight b q ≤ 1) ∧
      elementWeight b s = 1) :
    ∃ a : A, Positive a ∧ (∀ q : Spectrum A, elementWeight a q ≤ 1) ∧
      elementWeight a (idealDualHomeomorph I hI s).1 = 1 := by
  obtain ⟨b, hb, hbound, hs⟩ := hpatch
  refine ⟨b, idealElement_positive_coe I hI hb,
    ideal_elementWeight_coe_le_one I hI b hbound, ?_⟩
  change elementRank (b : A) (idealDualHomeomorph I hI s).1 = 1
  rw [elementRank_idealDualHomeomorph]
  exact hs

end Papers.LiminaryCharacterization20261113
