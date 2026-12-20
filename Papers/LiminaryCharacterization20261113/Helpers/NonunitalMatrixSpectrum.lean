module

public import Papers.LiminaryCharacterization20261113.Helpers.RealizationCore
public import Papers.LiminaryCharacterization20261113.Helpers.MatrixCornerInclusion
public import Papers.LiminaryCharacterization20261113.Helpers.IdealSpectrumCorrespondence
public import Papers.LiminaryCharacterization20261113.Helpers.UnitizationTopology


open Papers.LiminaryCharacterization20261113
open Papers.LiminaryCharacterization20261113.Helpers
open scoped CStarAlgebra

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

/-- The [coefficient ideal in the unitization](goal) consists of the elements whose scalar
component is zero. -/
noncomputable def unitizationCoefficientIdeal {A : Type} [NonUnitalCStarAlgebra A] :
    TwoSidedIdeal (Unitization ℂ A) :=
  TwoSidedIdeal.ker (scalarQuotientCharacter A).toNonUnitalRingHom

/-- [The coefficient ideal in the unitization is exactly the image of the original algebra
under its canonical inclusion](goal). -/
lemma unitizationCoefficientIdeal_eq_inr_range {A : Type} [NonUnitalCStarAlgebra A] :
    (unitizationCoefficientIdeal (A := A) : Set (Unitization ℂ A)) =
      Set.range (Unitization.inrNonUnitalStarAlgHom ℂ A) := by
  ext z
  constructor
  · intro hz
    change z ∈ TwoSidedIdeal.ker (scalarQuotientCharacter A).toNonUnitalRingHom at hz
    rw [TwoSidedIdeal.mem_ker] at hz
    change z.fst = 0 at hz
    refine ⟨z.snd, ?_⟩
    apply Unitization.ext
    · exact hz.symm
    · rfl
  · rintro ⟨a, rfl⟩
    change (Unitization.inrNonUnitalStarAlgHom ℂ A a) ∈
      TwoSidedIdeal.ker (scalarQuotientCharacter A).toNonUnitalRingHom
    rw [TwoSidedIdeal.mem_ker]
    change (Unitization.fstHom ℂ A) (a : Unitization ℂ A) = 0
    simp

/-- [The coefficient ideal in the unitization is closed](goal). -/
lemma unitizationCoefficientIdeal_isClosed {A : Type} [NonUnitalCStarAlgebra A] :
    IsClosed (unitizationCoefficientIdeal (A := A) : Set (Unitization ℂ A)) := by
  rw [unitizationCoefficientIdeal_eq_inr_range]
  exact (Unitization.isometry_inr (𝕜 := ℂ)).isClosedEmbedding.isClosed_range

/-- The [canonical isomorphism from the original algebra to the coefficient ideal in its
unitization](goal) sends each element to its canonical inclusion and preserves addition,
multiplication, complex scalars, and adjoints. -/
noncomputable def unitizationCoefficientIdealEquiv {A : Type} [NonUnitalCStarAlgebra A] :
    A ≃⋆ₐ[ℂ]
      Helpers.idealSubalgebra (unitizationCoefficientIdeal (A := A))
        (unitizationCoefficientIdeal_isClosed (A := A)) where
  toFun a := ⟨Unitization.inrNonUnitalStarAlgHom ℂ A a, by
    change (Unitization.inrNonUnitalStarAlgHom ℂ A a) ∈
      (unitizationCoefficientIdeal (A := A) : Set (Unitization ℂ A))
    rw [unitizationCoefficientIdeal_eq_inr_range]
    exact ⟨a, rfl⟩⟩
  invFun b := b.1.snd
  left_inv a := by simp
  right_inv b := by
    apply Subtype.ext
    apply Unitization.ext
    · have hbI : b.1 ∈ unitizationCoefficientIdeal (A := A) := b.2
      change b.1 ∈ TwoSidedIdeal.ker (scalarQuotientCharacter A).toNonUnitalRingHom at hbI
      rw [TwoSidedIdeal.mem_ker] at hbI
      change b.1.fst = 0 at hbI
      exact hbI.symm
    · rfl
  map_add' a b := by apply Subtype.ext; simp
  map_mul' a b := by apply Subtype.ext; simp
  map_smul' c a := by apply Subtype.ext; simp
  map_star' a := by apply Subtype.ext; simp

-- keep: This lemma handles the finite-weight spectrum point introduced by unitization.
/-- If [the original algebra is type I and all its irreducible representations have finite
dimension](hyp:hA), then [all irreducible representations of the coefficient ideal in its
unitization have finite dimension](goal). -/
lemma unitizationCoefficientIdeal_finiteWeight {A : Type} [NonUnitalCStarAlgebra A]
    (hA : IsPreliminary A) :
    FiniteWeight (dimensionWeight
      (Helpers.idealSubalgebra (unitizationCoefficientIdeal (A := A))
        (unitizationCoefficientIdeal_isClosed (A := A)))) := by
  intro t
  refine Quotient.inductionOn t ?_
  intro π
  let e := unitizationCoefficientIdealEquiv (A := A)
  let τ := pullbackRepresentation e.toNonUnitalStarAlgHom e.surjective π
  have hτ := hA.2 (Quotient.mk _ τ)
  change hilbertDimension τ.H ≠ ⊤ at hτ
  change hilbertDimension π.H ≠ ⊤
  change hilbertDimension π.H ≠ ⊤ at hτ
  exact hτ

/-- If [all irreducible representations of the original algebra have finite dimension](hyp:hA),
then [all irreducible representations of its unitization have finite dimension](goal). -/
lemma unitization_finiteWeight_of_finiteWeight {A : Type} [NonUnitalCStarAlgebra A]
    (hA : FiniteWeight (dimensionWeight A)) :
    FiniteWeight (dimensionWeight (Unitization ℂ A)) := by
  intro t
  refine Quotient.inductionOn t ?_
  intro π
  by_cases hkill : ∀ a : A, π.ρ (Unitization.inr a) = 0
  · have heq := unitization_representation_equivalent_character_of_kills_ideal π hkill
    let R := irreducibleRepresentationSetoid (A := Unitization ℂ A)
    have hclass :
        Quotient.mk R π = Quotient.mk R (characterRepresentation (scalarQuotientCharacter A)) :=
      Quotient.sound heq
    have hchar :
        dimensionWeight (Unitization ℂ A)
          (Quotient.mk _ (characterRepresentation (scalarQuotientCharacter A))) ≠ ⊤ := by
      rw [dimensionWeight_characterRepresentation]
      exact ENat.one_ne_top
    rw [hclass]
    exact hchar
  · push_neg at hkill
    obtain ⟨a, ha⟩ := hkill
    let I := unitizationCoefficientIdeal (A := A)
    let hI := unitizationCoefficientIdeal_isClosed (A := A)
    have hnonzero : ∃ z : Unitization ℂ A, z ∈ I ∧ π.ρ z ≠ 0 := by
      refine ⟨Unitization.inrNonUnitalStarAlgHom ℂ A a, ?_, ha⟩
      change (Unitization.inrNonUnitalStarAlgHom ℂ A a) ∈ (I : Set (Unitization ℂ A))
      rw [unitizationCoefficientIdeal_eq_inr_range]
      exact ⟨a, rfl⟩
    let σ := idealRestrictionRepresentation I hI π hnonzero
    let e := unitizationCoefficientIdealEquiv (A := A)
    let τ := pullbackRepresentation e.toNonUnitalStarAlgHom e.surjective σ
    have hτ := hA (Quotient.mk _ τ)
    change hilbertDimension τ.H ≠ ⊤ at hτ
    change hilbertDimension π.H ≠ ⊤
    change hilbertDimension π.H ≠ ⊤ at hτ
    exact hτ

/-- If [the original algebra is type I and all its irreducible representations have finite
dimension](hyp:hA), then [its unitization has these same two properties](goal). -/
lemma unitization_isPreliminary_of_preliminary {A : Type} [NonUnitalCStarAlgebra A]
    (hA : IsPreliminary A) : IsPreliminary (Unitization ℂ A) := by
  have hf := unitization_finiteWeight_of_finiteWeight hA.2
  exact ⟨isTypeI_of_finiteWeight hf, hf⟩



/-- For [a matrix size d](hyp:d), the [matrix scalar quotient](goal) sends a square matrix over
the unitization to the complex matrix of its scalar components, preserving addition,
multiplication, complex scalars, and adjoints. -/
noncomputable def unitizationMatrixScalarQuotient {A : Type} [NonUnitalCStarAlgebra A]
    (d : ℕ) : CStarMatrix (Fin d) (Fin d) (Unitization ℂ A) →⋆ₙₐ[ℂ]
      CStarMatrix (Fin d) (Fin d) ℂ :=
  CStarMatrix.mapₙₐ (scalarQuotientCharacter A).toNonUnitalStarAlgHom

/-- For [a matrix size d](hyp:d), the [matrix coefficient ideal](goal) consists of the square
matrices over the unitization whose scalar quotient is zero. -/
noncomputable def unitizationMatrixCoefficientIdeal {A : Type} [NonUnitalCStarAlgebra A]
    (d : ℕ) : TwoSidedIdeal (CStarMatrix (Fin d) (Fin d) (Unitization ℂ A)) :=
  TwoSidedIdeal.ker (unitizationMatrixScalarQuotient (A := A) d)

/-- [The coefficient ideal of square matrices over the unitization is exactly the image of
matrices over the original algebra under entrywise canonical inclusion](goal). -/
lemma unitizationMatrixCoefficientIdeal_eq_inr_range {A : Type}
    [NonUnitalCStarAlgebra A] (d : ℕ) :
    (unitizationMatrixCoefficientIdeal (A := A) d :
      Set (CStarMatrix (Fin d) (Fin d) (Unitization ℂ A))) =
        Set.range (CStarMatrix.mapₙₐ (Unitization.inrNonUnitalStarAlgHom ℂ A)) := by
  ext X
  constructor
  · intro hX
    change X ∈ TwoSidedIdeal.ker (unitizationMatrixScalarQuotient (A := A) d) at hX
    rw [TwoSidedIdeal.mem_ker] at hX
    change unitizationMatrixScalarQuotient (A := A) d X = 0 at hX
    have hEntry : ∀ i j, (X i j).fst = 0 := by
      intro i j
      have hij := congrFun (congrFun hX i) j
      change (scalarQuotientCharacter A) (X i j) = 0 at hij
      change (X i j).fst = 0 at hij
      exact hij
    refine ⟨fun i j => (X i j).snd, ?_⟩
    apply CStarMatrix.ext
    intro i j
    apply Unitization.ext
    · change 0 = (X i j).fst
      exact (hEntry i j).symm
    · rfl
  · rintro ⟨Y, rfl⟩
    change (CStarMatrix.mapₙₐ (Unitization.inrNonUnitalStarAlgHom ℂ A) Y) ∈
      TwoSidedIdeal.ker (unitizationMatrixScalarQuotient (A := A) d)
    rw [TwoSidedIdeal.mem_ker]
    apply CStarMatrix.ext
    intro i j
    change (Unitization.fstHom ℂ A) (Y i j : Unitization ℂ A) = 0
    simp

/-- [The coefficient ideal of square matrices over the unitization is closed](goal). -/
lemma unitizationMatrixCoefficientIdeal_isClosed {A : Type}
    [NonUnitalCStarAlgebra A] (d : ℕ) :
    IsClosed (unitizationMatrixCoefficientIdeal (A := A) d :
      Set (CStarMatrix (Fin d) (Fin d) (Unitization ℂ A))) := by
  change IsClosed {X : CStarMatrix (Fin d) (Fin d) (Unitization ℂ A) |
    unitizationMatrixScalarQuotient (A := A) d X = 0}
  have hker : {X : CStarMatrix (Fin d) (Fin d) (Unitization ℂ A) |
      unitizationMatrixScalarQuotient (A := A) d X = 0} =
      ⋂ i : Fin d, ⋂ j : Fin d,
        {X : CStarMatrix (Fin d) (Fin d) (Unitization ℂ A) |
          scalarQuotientCharacter A (X i j) = 0} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro hX i j
      have hij := congrFun (congrFun hX i) j
      change scalarQuotientCharacter A (X i j) = 0 at hij
      exact hij
    · intro hX
      apply CStarMatrix.ext
      intro i j
      exact hX i j
  rw [hker]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_singleton.preimage
  have hentry : Continuous (fun X : CStarMatrix (Fin d) (Fin d) (Unitization ℂ A) => X i j) := by
    let f : CStarMatrix (Fin d) (Fin d) (Unitization ℂ A) →+ Unitization ℂ A :=
      { toFun := fun X => X i j
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change Continuous f
    apply AddMonoidHomClass.continuous_of_bound f 1
    intro X
    have hfeval : f X = X i j := rfl
    rw [hfeval]
    simpa only [one_mul] using
      (CStarMatrix.norm_entry_le_norm (M := X) (i := i) (j := j))
  have hquot : Continuous (scalarQuotientCharacter A) := by
    apply AddMonoidHomClass.continuous_of_bound (scalarQuotientCharacter A) 1
    intro x
    have hqeval : (scalarQuotientCharacter A).toNonUnitalStarAlgHom x =
        scalarQuotientCharacter A x := rfl
    rw [← hqeval]
    simpa only [one_mul] using
      NonUnitalStarAlgHom.norm_apply_le
        ((scalarQuotientCharacter A).toNonUnitalStarAlgHom) x
  exact hquot.comp hentry

/-- For [a matrix size d](hyp:d), the [canonical isomorphism from square matrices over the
original algebra to the matrix coefficient ideal in its unitization](goal) applies the
canonical inclusion entry by entry and preserves the complex algebra operations and adjoints. -/
noncomputable def unitizationMatrixCoefficientIdealEquiv {A : Type}
    [NonUnitalCStarAlgebra A] (d : ℕ) :
    CStarMatrix (Fin d) (Fin d) A ≃⋆ₐ[ℂ]
      Helpers.idealSubalgebra (unitizationMatrixCoefficientIdeal (A := A) d)
        (unitizationMatrixCoefficientIdeal_isClosed (A := A) d) :=
  StarAlgEquiv.ofBijective
    (NonUnitalStarAlgHom.codRestrict
      (CStarMatrix.mapₙₐ (Unitization.inrNonUnitalStarAlgHom ℂ A))
      (Helpers.idealSubalgebra (unitizationMatrixCoefficientIdeal (A := A) d)
        (unitizationMatrixCoefficientIdeal_isClosed (A := A) d))
      (by
        intro X
        change CStarMatrix.mapₙₐ (Unitization.inrNonUnitalStarAlgHom ℂ A) X ∈
          (unitizationMatrixCoefficientIdeal (A := A) d :
            Set (CStarMatrix (Fin d) (Fin d) (Unitization ℂ A)))
        rw [unitizationMatrixCoefficientIdeal_eq_inr_range]
        exact ⟨X, rfl⟩))
    (by
      constructor
      · intro X Y hXY
        apply CStarMatrix.ext
        intro i j
        have hEntry := congrArg (fun z : Helpers.idealSubalgebra
          (unitizationMatrixCoefficientIdeal (A := A) d)
          (unitizationMatrixCoefficientIdeal_isClosed (A := A) d) => z.1 i j) hXY
        change Unitization.inrNonUnitalStarAlgHom ℂ A (X i j) =
          Unitization.inrNonUnitalStarAlgHom ℂ A (Y i j) at hEntry
        exact (Unitization.isometry_inr (𝕜 := ℂ)).injective hEntry
      · intro z
        have hz : z.1 ∈ (unitizationMatrixCoefficientIdeal (A := A) d :
            Set (CStarMatrix (Fin d) (Fin d) (Unitization ℂ A))) := z.2
        rw [unitizationMatrixCoefficientIdeal_eq_inr_range] at hz
        obtain ⟨X, hX⟩ := hz
        refine ⟨X, ?_⟩
        apply Subtype.ext
        exact hX)

/-- [An irreducible representation class belongs to the open set associated with an ideal
if and only if some element of that ideal acts nontrivially in that class](goal). -/
lemma dualIdealOpen_iff_exists_kernelOpen {A : Type} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) (t : Spectrum A) :
    t ∈ Helpers.dualIdealOpen I ↔ ∃ a : A, a ∈ I ∧ t ∈ kernelOpen a := by
  classical
  constructor
  · intro ht
    by_contra h
    apply ht
    intro a haI
    by_contra haK
    exact h ⟨a, haI, haK⟩
  · rintro ⟨a, haI, haK⟩ hsub
    exact haK (hsub haI)

/-- If [the original algebra is type I with finite-dimensional irreducible
representations](hyp:hA), then [the inverse image under the chosen diagonal corner map of the
open spectrum set associated with the unitization's coefficient ideal is the open spectrum
set associated with the matrix coefficient ideal](goal). -/
lemma unitizationMatrixIdeal_cornerSpectrum_preimage {A : Type}
    [NonUnitalCStarAlgebra A] {d : ℕ} (hA : IsPreliminary A) (o : Fin d) :
    (amplificationCornerSpectrum (A := Unitization ℂ A)
      (unitization_isPreliminary_of_preliminary hA).1 o) ⁻¹'
        Helpers.dualIdealOpen (unitizationCoefficientIdeal (A := A)) =
      Helpers.dualIdealOpen (unitizationMatrixCoefficientIdeal (A := A) d) := by
  classical
  let hAplus := unitization_isPreliminary_of_preliminary hA
  let g := amplificationCornerSpectrum (A := Unitization ℂ A) hAplus.1 o
  let I := unitizationCoefficientIdeal (A := A)
  let J := unitizationMatrixCoefficientIdeal (A := A) d
  change g ⁻¹' Helpers.dualIdealOpen I = Helpers.dualIdealOpen J
  ext t
  induction t using Quotient.inductionOn with
  | h π =>
    change g (Quotient.mk _ π) ∈ Helpers.dualIdealOpen I ↔
      Quotient.mk _ π ∈ Helpers.dualIdealOpen J
    constructor
    · intro ht
      obtain ⟨a, haI, haOpen⟩ :=
        (dualIdealOpen_iff_exists_kernelOpen I (g (Quotient.mk _ π))).mp ht
      have hra : a ∈ Set.range (Unitization.inrNonUnitalStarAlgHom ℂ A) := by
        rw [← unitizationCoefficientIdeal_eq_inr_range]
        exact haI
      obtain ⟨x, hx⟩ := hra
      let c := amplificationCornerEmbedding (A := Unitization ℂ A) o
        (Unitization.inrNonUnitalStarAlgHom ℂ A x)
      have hcJ : c ∈ J := by
        change c ∈ (unitizationMatrixCoefficientIdeal (A := A) d :
          Set (CStarMatrix (Fin d) (Fin d) (Unitization ℂ A)))
        rw [unitizationMatrixCoefficientIdeal_eq_inr_range]
        refine ⟨CStarMatrix.ofMatrix (Matrix.single o o x), ?_⟩
        change CStarMatrix.mapₙₐ (Unitization.inrNonUnitalStarAlgHom ℂ A)
          (CStarMatrix.ofMatrix (Matrix.single o o x)) =
            amplificationCornerEmbedding (A := Unitization ℂ A) o
              (Unitization.inrNonUnitalStarAlgHom ℂ A x)
        apply CStarMatrix.ext
        intro i j
        change Unitization.inrNonUnitalStarAlgHom ℂ A (Matrix.single o o x i j) =
          Matrix.single o o (Unitization.inrNonUnitalStarAlgHom ℂ A x) i j
        by_cases hij : i = o ∧ j = o
        · simp [Matrix.single_apply, hij]
        · have hij' : ¬ (o = i ∧ o = j) := by simpa [eq_comm] using hij
          simp [Matrix.single_apply, hij']
      let tM : Spectrum (matrixUnitalAlgebra
          (⟨Unitization ℂ A, inferInstance⟩ : BundledUnitalCStar) d).1 := Quotient.mk _ π
      have htCorner : tM ∈ kernelOpen c := by
        have haOpen' : g tM ∈
            kernelOpen (Unitization.inrNonUnitalStarAlgHom ℂ A x) := by
          simpa only [← hx] using haOpen
        have hp : tM ∈
            g ⁻¹' kernelOpen (Unitization.inrNonUnitalStarAlgHom ℂ A x) := haOpen'
        rw [amplificationCornerSpectrum_preimage_kernelOpen hAplus.1 o
          (Unitization.inrNonUnitalStarAlgHom ℂ A x)] at hp
        exact hp
      exact (dualIdealOpen_iff_exists_kernelOpen J (Quotient.mk _ π)).2
        ⟨c, hcJ, htCorner⟩
    · intro ht
      obtain ⟨b, hbJ, hbOpen⟩ :=
        (dualIdealOpen_iff_exists_kernelOpen J (Quotient.mk _ π)).mp ht
      have hentries : Quotient.mk _ π ∈ g ⁻¹'
          (⋃ i : Fin d, ⋃ j : Fin d, kernelOpen (b i j)) := by
        rw [amplificationCornerSpectrum_preimage_entry_union hAplus.1 o b]
        exact hbOpen
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hentries
      obtain ⟨j, hij⟩ := Set.mem_iUnion.mp hi
      have hb0 : unitizationMatrixScalarQuotient (A := A) d b = 0 := by
        change b ∈ TwoSidedIdeal.ker (unitizationMatrixScalarQuotient (A := A) d) at hbJ
        rw [TwoSidedIdeal.mem_ker] at hbJ
        exact hbJ
      have hentry0 := congrFun (congrFun hb0 i) j
      have hentryI : b i j ∈ I := by
        change b i j ∈ TwoSidedIdeal.ker
          (scalarQuotientCharacter A).toNonUnitalRingHom
        rw [TwoSidedIdeal.mem_ker]
        change (scalarQuotientCharacter A) (b i j) = 0
        exact hentry0
      exact (dualIdealOpen_iff_exists_kernelOpen I (g (Quotient.mk _ π))).2
        ⟨b i j, hentryI, hij⟩
/-- Given [an isomorphism of complex algebras preserving adjoints](hyp:e) and [an irreducible,
nondegenerate Hilbert space representation of its source](hyp:π), the [transported
representation of its target](goal) uses the same Hilbert space and acts by first applying
the inverse isomorphism. -/
noncomputable def starAlgEquivTransportRepresentation
    {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (π : HilbertRepresentation.{0, 0} A) :
    HilbertRepresentation.{0, 0} B where
  H := π.H
  ρ := π.ρ.comp e.symm.toNonUnitalStarAlgHom
  nontrivial := π.nontrivial
  nondegenerate := by
    change (Submodule.span ℂ (Set.range fun p : B × π.H ↦ π.ρ (e.symm p.1) p.2)).topologicalClosure = ⊤
    have hrange :
        Set.range (fun p : B × π.H ↦ π.ρ (e.symm p.1) p.2) =
          Set.range (fun p : A × π.H ↦ π.ρ p.1 p.2) := by
      ext y
      constructor
      · rintro ⟨⟨b, x⟩, rfl⟩
        exact ⟨⟨e.symm b, x⟩, rfl⟩
      · rintro ⟨⟨a, x⟩, rfl⟩
        exact ⟨⟨e a, x⟩, by simp⟩
    rw [hrange]
    exact π.nondegenerate
  irreducible := by
    intro W hW hInv
    apply π.irreducible W hW
    intro a x hx
    have hmem := hInv (e a) x hx
    simpa using hmem

/-- Given [an isomorphism of complex algebras preserving adjoints](hyp:e), the [induced map
from the source spectrum to the target spectrum](goal) transports each irreducible
representation along the inverse isomorphism. -/
noncomputable def idealStarAlgEquivSpectrumMap
    {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : Spectrum A → Spectrum B :=
  Quotient.map (starAlgEquivTransportRepresentation e) (by
      intro π σ h
      rcases h with ⟨U, hU⟩
      exact ⟨U, fun b x ↦ hU (e.symm b) x⟩)

/-- [Transporting a source spectrum point along an isomorphism and then along its inverse
returns the original point](goal). -/
theorem idealStarAlgEquivSpectrumMap_symm_left
    {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (t : Spectrum A) :
    idealStarAlgEquivSpectrumMap e.symm (idealStarAlgEquivSpectrumMap e t) = t := by
  refine Quotient.inductionOn t ?_
  intro π
  apply Quotient.sound
  refine ⟨LinearIsometryEquiv.refl ℂ π.H, ?_⟩
  intro a x
  change π.ρ (e.symm (e a)) x = π.ρ a x
  simp

/-- [Transporting a target spectrum point along the inverse isomorphism and then along the
isomorphism returns the original point](goal). -/
theorem idealStarAlgEquivSpectrumMap_symm_right
    {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (t : Spectrum B) :
    idealStarAlgEquivSpectrumMap e (idealStarAlgEquivSpectrumMap e.symm t) = t := by
  refine Quotient.inductionOn t ?_
  intro π
  apply Quotient.sound
  refine ⟨LinearIsometryEquiv.refl ℂ π.H, ?_⟩
  intro b x
  change π.ρ (e (e.symm b)) x = π.ρ b x
  simp

/-- [The inverse image under spectrum transport of the classes where a target element acts
nontrivially consists exactly of the classes where its inverse image under the algebra
isomorphism acts nontrivially](goal). -/
theorem idealStarAlgEquivSpectrumMap_preimage_kernelOpen
    {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (b : B) :
    idealStarAlgEquivSpectrumMap e ⁻¹' kernelOpen b = kernelOpen (e.symm b) := by
  ext t
  refine Quotient.inductionOn t ?_
  intro π
  change b ∉ algebraKernel (Quotient.mk _
      (starAlgEquivTransportRepresentation e π)) ↔
    e.symm b ∉ algebraKernel (Quotient.mk _ π)
  rw [algebraKernel_mk, algebraKernel_mk]
  change (π.ρ (e.symm b) ≠ 0) ↔ (π.ρ (e.symm b) ≠ 0)
  rfl

/-- [The spectrum map induced by an isomorphism of complex algebras preserving adjoints is
continuous](goal). -/
theorem idealStarAlgEquivSpectrumMap_continuous
    {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : Continuous (idealStarAlgEquivSpectrumMap e) := by
  exact Papers.LiminaryCharacterization20261113.spectrumMap_continuous_of_kernelOpen
    (A := A) (B := B) (idealStarAlgEquivSpectrumMap e) (e.symm)
    (idealStarAlgEquivSpectrumMap_preimage_kernelOpen e)

/-- Given [an isomorphism of complex algebras preserving adjoints](hyp:e), the [induced
homeomorphism between their spectra](goal) is built from [forward transport of representation
classes](step:1), [backward transport along the inverse isomorphism](step:2), and [the resulting
bijection with these mutually inverse maps](step:3). -/
noncomputable def spectrumHomeomorphOfStarAlgEquiv
    {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : Spectrum A ≃ₜ Spectrum B := by
  let f := idealStarAlgEquivSpectrumMap e
  let g := idealStarAlgEquivSpectrumMap e.symm
  have hleft : ∀ t, g (f t) = t := idealStarAlgEquivSpectrumMap_symm_left e
  have hright : ∀ t, f (g t) = t := idealStarAlgEquivSpectrumMap_symm_right e
  let equiv : Spectrum A ≃ Spectrum B :=
    { toFun := f, invFun := g, left_inv := hleft, right_inv := hright }
  exact
    { toEquiv := equiv
      continuous_toFun := by simpa [equiv, f] using idealStarAlgEquivSpectrumMap_continuous e
      continuous_invFun := by
        simpa [equiv, g] using idealStarAlgEquivSpectrumMap_continuous e.symm }

/-- [The spectrum homeomorphism induced by an isomorphism of complex algebras preserving
adjoints preserves the dimension of each irreducible representation class](goal). -/
theorem spectrumHomeomorphOfStarAlgEquiv_dimension
    {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (t : Spectrum A) :
    dimensionWeight B (spectrumHomeomorphOfStarAlgEquiv e t) = dimensionWeight A t := by
  induction t using Quotient.inductionOn with
  | h π => rfl

/-- For [a type I algebra with finite-dimensional irreducible representations](hyp:hA) and
[a matrix size of at least one](hyp:hd), the [homeomorphism from the square matrix algebra's
spectrum to the original spectrum](goal) identifies representation classes by a diagonal
corner. Its construction chooses [the spectral order on the algebra](step:1), [the compatible
ordered ring structure](step:2), [the corresponding type I and finite-dimension properties of
the unitization](step:3), [its coefficient ideal](step:4), [the matrix coefficient
ideal](step:5), [closedness of the first ideal](step:6), [closedness of the second
ideal](step:7), [the original algebra's isomorphism to the first ideal](step:8), [the matrix
algebra's isomorphism to the second ideal](step:9), [the spectrum homeomorphism for the first
isomorphism](step:10), [the spectrum homeomorphism for the second isomorphism](step:11), [the
first diagonal coordinate](step:12), [its corner spectrum map](step:13), [the homeomorphism
given by that corner map](step:14), and [its restriction to the open spectrum sets associated
with the two ideals](step:15). -/
noncomputable def nonunitalMatrixSpectrumHomeomorph {A : Type}
    [NonUnitalCStarAlgebra A] (hA : IsPreliminary A) {d : ℕ} (hd : 1 ≤ d) :
    Spectrum (matrixAlgebra A d).1 ≃ₜ Spectrum A := by
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing A
  let hAplus := unitization_isPreliminary_of_preliminary hA
  let I := unitizationCoefficientIdeal (A := A)
  let J := unitizationMatrixCoefficientIdeal (A := A) d
  let hI := unitizationCoefficientIdeal_isClosed (A := A)
  let hJ := unitizationMatrixCoefficientIdeal_isClosed (A := A) d
  let eI := unitizationCoefficientIdealEquiv (A := A)
  let eJ := unitizationMatrixCoefficientIdealEquiv (A := A) d
  let hIHomeo := spectrumHomeomorphOfStarAlgEquiv eI
  let hJHomeo := spectrumHomeomorphOfStarAlgEquiv eJ
  let o : Fin d := ⟨0, by omega⟩
  let corner := amplificationCornerSpectrum (A := Unitization ℂ A) hAplus.1 o
  let hcorner :=
    (Equiv.ofBijective corner
      ⟨amplificationCornerSpectrum_injective hAplus o,
        amplificationCornerSpectrum_surjective hAplus.1 o⟩).toHomeomorphOfIsInducing
      (amplificationCornerSpectrum_isInducing hAplus.1 o)
  have hopen : corner ⁻¹' dualIdealOpen I = dualIdealOpen J := by
    simpa [corner, I, J] using
      unitizationMatrixIdeal_cornerSpectrum_preimage (A := A) hA o
  let hcornerOpen : dualIdealOpen.{0, 0} J ≃ₜ dualIdealOpen.{0, 0} I :=
    hcorner.sets hopen.symm
  exact hJHomeo.trans ((idealDualHomeomorph J hJ).trans
    (hcornerOpen.trans ((idealDualHomeomorph I hI).symm.trans hIHomeo.symm)))

/-- For [a type I algebra with finite-dimensional irreducible representations](hyp:hA) and
[a matrix size d of at least one](hyp:hd), [the dimension of each matrix algebra spectrum
point is d times the dimension of its image under the corner spectrum homeomorphism](goal). -/
theorem nonunitalMatrixSpectrumHomeomorph_dimension {A : Type}
    [NonUnitalCStarAlgebra A] (hA : IsPreliminary A) {d : ℕ} (hd : 1 ≤ d)
    (t : Spectrum (matrixAlgebra A d).1) :
    dimensionWeight (matrixAlgebra A d).1 t =
      (d : ℕ∞) * dimensionWeight A (nonunitalMatrixSpectrumHomeomorph hA hd t) := by
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing A
  let hAplus := unitization_isPreliminary_of_preliminary hA
  let I := unitizationCoefficientIdeal (A := A)
  let J := unitizationMatrixCoefficientIdeal (A := A) d
  let hI := unitizationCoefficientIdeal_isClosed (A := A)
  let hJ := unitizationMatrixCoefficientIdeal_isClosed (A := A) d
  let eI := unitizationCoefficientIdealEquiv (A := A)
  let eJ := unitizationMatrixCoefficientIdealEquiv (A := A) d
  let hIHomeo := spectrumHomeomorphOfStarAlgEquiv eI
  let hJHomeo := spectrumHomeomorphOfStarAlgEquiv eJ
  let o : Fin d := ⟨0, by omega⟩
  let corner := amplificationCornerSpectrum (A := Unitization ℂ A) hAplus.1 o
  let hcorner :=
    (Equiv.ofBijective corner
      ⟨amplificationCornerSpectrum_injective hAplus o,
        amplificationCornerSpectrum_surjective hAplus.1 o⟩).toHomeomorphOfIsInducing
      (amplificationCornerSpectrum_isInducing hAplus.1 o)
  have hopen : corner ⁻¹' dualIdealOpen I = dualIdealOpen J := by
    simpa [corner, I, J] using
      unitizationMatrixIdeal_cornerSpectrum_preimage (A := A) hA o
  let hcornerOpen : dualIdealOpen.{0, 0} J ≃ₜ dualIdealOpen.{0, 0} I :=
    hcorner.sets hopen.symm
  let e := nonunitalMatrixSpectrumHomeomorph hA hd
  let tJ := hJHomeo t
  let tOpenJ := idealDualHomeomorph J hJ tJ
  let tOpenI := hcornerOpen tOpenJ
  let tI := (idealDualHomeomorph I hI).symm tOpenI
  have h1 : dimensionWeight (matrixAlgebra A d).1 t =
      dimensionWeight (idealSubalgebra J hJ) tJ := by
    change dimensionWeight (CStarMatrix (Fin d) (Fin d) A) t =
      dimensionWeight (idealSubalgebra J hJ)
        (spectrumHomeomorphOfStarAlgEquiv eJ t)
    exact (spectrumHomeomorphOfStarAlgEquiv_dimension eJ t).symm
  have h2 : dimensionWeight (idealSubalgebra J hJ) tJ =
      dimensionWeight (matrixUnitalAlgebra
        (⟨Unitization ℂ A, inferInstance⟩ : BundledUnitalCStar) d).1 tOpenJ.1 := by
    change representationDimension tJ =
      representationDimension (idealDualHomeomorph J hJ tJ).1
    exact (representationDimension_idealDualHomeomorph J hJ tJ).symm
  have h3 : dimensionWeight (matrixUnitalAlgebra
        (⟨Unitization ℂ A, inferInstance⟩ : BundledUnitalCStar) d).1 tOpenJ.1 =
      (d : ℕ∞) * dimensionWeight (Unitization ℂ A) (corner tOpenJ.1) := by
    exact amplificationCornerSpectrum_dimension hAplus.1 o tOpenJ.1
  have h4 : dimensionWeight (Unitization ℂ A) (corner tOpenJ.1) =
      dimensionWeight (idealSubalgebra I hI) tI := by
    have hdim := representationDimension_idealDualHomeomorph I hI tI
    have hval : (idealDualHomeomorph I hI tI).1 = corner tOpenJ.1 := by
      change (idealDualHomeomorph I hI
        ((idealDualHomeomorph I hI).symm (hcornerOpen tOpenJ))).1 = corner tOpenJ.1
      rw [Homeomorph.apply_symm_apply]
      rfl
    rw [← hval]
    exact hdim
  have h5 : dimensionWeight (idealSubalgebra I hI) tI =
      dimensionWeight A (e t) := by
    have heval : e t = hIHomeo.symm tI := rfl
    have hdim := spectrumHomeomorphOfStarAlgEquiv_dimension eI
      (hIHomeo.symm tI)
    change dimensionWeight (idealSubalgebra I hI)
        (hIHomeo (hIHomeo.symm tI)) = dimensionWeight A (hIHomeo.symm tI) at hdim
    simp only [Homeomorph.apply_symm_apply] at hdim
    rw [heval]
    exact hdim
  rw [h1, h2, h3, h4, h5]

-- @node: lem:sums
/-- For [a countable family of separable type I algebras with finite-dimensional irreducible
representations](hyp:hD), [each separable](hyp:hSep)
and [each having nondegenerate irreducible representations](hyp:hRep), assume [the
Archbold–Somerset trace estimate](hyp:h_trace_of_gate). Then [the c₀ direct sum is type I,
its Pedersen length, Pedersen rank, and Fell rank are the respective suprema of those of its
summands; moreover, every positive-size matrix amplification of any type I algebra with
finite-dimensional irreducible representations preserves Pedersen length, admits a spectrum
homeomorphism preserving every dimension-weight derivative, and has Pedersen rank ω times α
plus d times m whenever the original algebra has last stratum at α with maximal dimension
m](goal). -/
lemma sums_and_amplification {ι : Type} (D : ι → BundledCStar.{0}) (hD : SumsFamily D)
    (hSep : ∀ i, Separability (D i).1)
    (hRep : ∀ i, RepresentationsNondegenerate (D i).1)
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{0, 1}) :
    (∃ hsum : IsTypeI (c0Sum (fun i ↦ (D i).1)),
      pedersenLength (c0Sum (fun i ↦ (D i).1)) = ⨆ i, pedersenLength (D i).1 ∧
      pedersenRank (c0Sum (fun i ↦ (D i).1)) = ⨆ i, pedersenRank (D i).1 ∧
      fellRank hsum = ⨆ i, fellRank (hD.2 i).1.1) ∧
    (∀ (A : Type) (inst : NonUnitalCStarAlgebra A),
      letI := inst
      IsPreliminary A → ∀ d : ℕ, SumsMatrixSize d →
        pedersenLength (matrixAlgebra A d).1 = pedersenLength A ∧
        (∃ e : Spectrum (matrixAlgebra A d).1 ≃ₜ Spectrum A,
          ∀ α, e '' weightDerivative (dimensionWeight (matrixAlgebra A d).1) α =
            weightDerivative (dimensionWeight A) α) ∧
        (∀ α m, SumsLastStratum A α m →
          pedersenRank (matrixAlgebra A d).1 = omegaMul α + (d * m : ℕ))) := by
  have hsum := c0Nonunital_isPreliminary (fun i ↦ (D i).1) (fun i ↦ (hD.2 i).1)
  have hex (i : ι) : ∃ α : Ordinal.{1},
      weightDerivative (dimensionWeight (D i).1) α = ∅ := by
    have hw := dimensionWeight_isWeight_of_separable (hSep i) h_trace_of_gate
    obtain ⟨α, _, hα⟩ := weightDerivative_exhausts_countable _
      (dimensionWeight_preliminarySpace (hD.2 i).1 hw)
    exact ⟨α, hα⟩
  -- The two Pedersen equalities follow from open locality on the coordinate cover.
  -- Coordinate section transport supplies the Fell equality.
  suffices hremaining :
      (∀ (A : Type) (inst : NonUnitalCStarAlgebra A),
        letI := inst
        IsPreliminary A → ∀ d : ℕ, SumsMatrixSize d →
          ∃ e : Spectrum (matrixAlgebra A d).1 ≃ₜ Spectrum A,
            ∀ t, dimensionWeight (matrixAlgebra A d).1 t =
              (d : ℕ∞) * dimensionWeight A (e t)) by
    refine ⟨⟨hsum.1, c0Nonunital_pedersenLength _ hex,
      c0Nonunital_pedersenRank _,
      c0Nonunital_fellRank _ hsum.1 (fun i ↦ (hD.2 i).1.1)⟩, ?_⟩
    intro A inst hA d hd
    obtain ⟨e, he⟩ := hremaining A inst hA d hd
    refine ⟨?_, ⟨e, ?_⟩, ?_⟩
    · exact spaceLength_nat_mul_homeomorph (dimensionWeight A)
        (dimensionWeight (matrixAlgebra A d).1) e d hd he
    · intro α
      exact weightDerivative_image_nat_mul_homeomorph (dimensionWeight A)
        (dimensionWeight (matrixAlgebra A d).1) e d hd he α
    · intro α m hm
      exact spaceRank_nat_mul_homeomorph_of_last_stratum (dimensionWeight A)
        (dimensionWeight (matrixAlgebra A d).1) e dimensionWeight_pos d hd he α m
        hm.1 hm.2
  intro A inst hA d hd
  letI := inst
  refine ⟨nonunitalMatrixSpectrumHomeomorph hA hd, ?_⟩
  intro t
  exact nonunitalMatrixSpectrumHomeomorph_dimension hA hd t


end Papers.LiminaryCharacterization20261113




