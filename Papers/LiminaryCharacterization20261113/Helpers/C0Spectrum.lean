module

public import Papers.LiminaryCharacterization20261113.Helpers.C0SummandRepresentations
public import Papers.LiminaryCharacterization20261113.Helpers.FiniteRepresentationImage
public import Papers.LiminaryCharacterization20261113.Helpers.Sections

/-! # The disjoint-union spectrum of a nonunital dependent c₀ sum

Coordinate evaluation and restriction to the coordinate ideals identify the actual
irreducible representation classes, their topology, and their dimensions.
-/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers TopologicalSpace
open scoped ENNReal

variable {ι : Type u} (D : ι → Type u) [∀ i, NonUnitalCStarAlgebra (D i)]

/-- For [a family of possibly nonunital C*-algebras](hyp:D) and
[a coordinate in that family](hyp:i), the [coordinate evaluation homomorphism](goal)
returns the entry at that coordinate of an element of the c₀ sum. -/
-- @node: c0NonunitalEvaluation
noncomputable def c0NonunitalEvaluation (i : ι) : c0Sum D →⋆ₙₐ[ℂ] D i where
  toFun x := x.1 i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

-- @node: c0NonunitalEvaluation_surjective
/-- [Every element of a summand is the coordinate evaluation of some element of
the c₀ sum](goal). -/
lemma c0NonunitalEvaluation_surjective (i : ι) :
    Function.Surjective (c0NonunitalEvaluation D i) := by
  classical
  intro a
  exact ⟨c0NonunitalSingle D i a, lp.single_apply_self ∞ i a⟩

/-- An element of a coordinate ideal [equals the element of the c₀ sum obtained
by placing its entry at that coordinate and zero at every other coordinate](goal). -/
-- @node: c0NonunitalCoordinate_reconstruct
lemma c0NonunitalCoordinate_reconstruct (i : ι)
    (b : idealSubalgebra (c0NonunitalCoordinateIdeal D i)
      (c0NonunitalCoordinateIdeal_isClosed D i)) :
    c0NonunitalSingle D i (b.1.1 i) = b.1 := by
  apply Subtype.ext
  apply lp.ext
  funext j
  classical
  by_cases hj : j = i
  · subst j; exact lp.single_apply_self ∞ i _
  · change (lp.single ∞ i (b.1.1 i)) j = b.1.1 j
    rw [lp.single_apply_ne ∞ i _ hj,
      (mem_c0NonunitalCoordinateIdeal D i b.1).mp b.2 j hj]

/-- For [a family of possibly nonunital C*-algebras](hyp:D) and
[a chosen coordinate](hyp:i), the [map from the summand's spectrum to the spectrum
of the c₀ sum](goal) sends an irreducible representation class to its pullback
along evaluation at that coordinate. -/
-- @node: c0SpectrumComponent
noncomputable def c0SpectrumComponent (i : ι) : Spectrum (D i) → Spectrum (c0Sum D) :=
  Quotient.map (pullbackRepresentation (c0NonunitalEvaluation D i)
    (c0NonunitalEvaluation_surjective D i))
    (fun _ _ h ↦ (pullbackRepresentation_unitaryEquivalent_iff _ _ _ _).mpr h)

-- @node: c0SpectrumComponent_dimension
/-- [Pulling an irreducible representation class of a summand back to the c₀ sum
preserves its Hilbert space dimension](goal). -/
lemma c0SpectrumComponent_dimension (i : ι) (t : Spectrum (D i)) :
    dimensionWeight (c0Sum D) (c0SpectrumComponent D i t) = dimensionWeight (D i) t := by
  induction t using Quotient.inductionOn with
  | h π => rfl

-- @node: c0SpectrumComponent_preimage_kernelOpen
/-- [The inverse image, under the coordinate spectrum map, of the classes that
do not annihilate an element of the c₀ sum is exactly the set of summand classes
that do not annihilate its entry at that coordinate](goal). -/
lemma c0SpectrumComponent_preimage_kernelOpen (i : ι) (a : c0Sum D) :
    c0SpectrumComponent D i ⁻¹' kernelOpen a = kernelOpen (a.1 i) := by
  ext t
  induction t using Quotient.inductionOn with
  | h π => rfl

/-- [The image of a summand's spectrum in the spectrum of the c₀ sum consists
exactly of the irreducible classes that do not annihilate its coordinate ideal](goal). -/
-- @node: c0SpectrumComponent_range
lemma c0SpectrumComponent_range (i : ι) :
    Set.range (c0SpectrumComponent D i) = idealOpenSet (c0NonunitalCoordinateIdeal D i) := by
  classical
  ext t
  induction t using Quotient.inductionOn with
  | h π =>
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨σ, rfl⟩ := Quotient.exists_rep s
      obtain ⟨a, ha⟩ := σ.exists_nonzero_action
      intro hkill
      have hmem : c0NonunitalSingle D i a ∈ c0NonunitalCoordinateIdeal D i := by
        rw [mem_c0NonunitalCoordinateIdeal]
        intro j hj
        exact lp.single_apply_ne ∞ i a hj
      have hz := hkill hmem
      change c0NonunitalSingle D i a ∈ π.kernel at hz
      have hk := HilbertRepresentation.kernel_eq_of_unitaryEquivalent (Quotient.exact hs)
      rw [← hk] at hz
      change σ.ρ ((c0NonunitalSingle D i a).1 i) = 0 at hz
      rw [show (c0NonunitalSingle D i a).1 i = a from lp.single_apply_self ∞ i a] at hz
      exact ha hz
    · intro ht
      have hnonzero : ∃ a ∈ c0NonunitalCoordinateIdeal D i, π.ρ a ≠ 0 :=
        (ideal_not_annihilated_iff _ π).mp ht
      let τ := idealRestrictionRepresentation (c0NonunitalCoordinateIdeal D i)
        (c0NonunitalCoordinateIdeal_isClosed D i) π hnonzero
      let σ := pullbackRepresentation (c0NonunitalCoordinateHom D i)
        (c0NonunitalCoordinateHom_surjective D i) τ
      refine ⟨Quotient.mk _ σ, Quotient.sound ?_⟩
      have hequiv : π.UnitaryEquivalent
          (pullbackRepresentation (c0NonunitalEvaluation D i)
            (c0NonunitalEvaluation_surjective D i) σ) := by
        refine ⟨LinearIsometryEquiv.refl ℂ π.H, ?_⟩
        apply ideal_intertwiner_ext (c0NonunitalCoordinateIdeal D i)
          (c0NonunitalCoordinateIdeal_isClosed D i) π
          (pullbackRepresentation (c0NonunitalEvaluation D i)
            (c0NonunitalEvaluation_surjective D i) σ)
          (idealActionSpace_eq_top _ _ π hnonzero)
          (LinearIsometryEquiv.refl ℂ π.H).toLinearIsometry.toContinuousLinearMap
        intro b x
        change π.ρ b.1 x = π.ρ (c0NonunitalSingle D i (b.1.1 i)) x
        rw [c0NonunitalCoordinate_reconstruct]
      exact Quotient.exact (Quotient.sound hequiv).symm

-- @node: c0SpectrumComponent_injective
/-- [Distinct irreducible representation classes of a summand remain distinct
after pullback to the c₀ sum](goal). -/
lemma c0SpectrumComponent_injective (i : ι) :
    Function.Injective (c0SpectrumComponent D i) := by
  intro t s
  induction t using Quotient.inductionOn with
  | h π =>
    induction s using Quotient.inductionOn with
    | h σ =>
      intro h
      exact Quotient.sound ((pullbackRepresentation_unitaryEquivalent_iff _ _ π σ).mp
        (Quotient.exact h))

-- @node: c0SpectrumComponent_isInducing
/-- [The topology on a summand's spectrum is exactly the topology induced by its
map into the spectrum of the c₀ sum](goal). -/
lemma c0SpectrumComponent_isInducing (i : ι) :
    Topology.IsInducing (c0SpectrumComponent D i) := by
  classical
  have hc : Continuous (c0SpectrumComponent D i) := by
    apply (primitiveKernelMap_isInducing (A := c0Sum D)).continuous_iff.mpr
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨a, rfl⟩
    rw [Set.preimage_comp, primitiveKernelMap_preimage_open,
      c0SpectrumComponent_preimage_kernelOpen]
    exact isOpen_induced (f := primitiveKernelMap (A := D i))
      (isOpen_generateFrom_of_mem ⟨a.1 i, rfl⟩)
  refine ⟨hc.le_induced.antisymm ?_⟩
  change induced (c0SpectrumComponent D i) _ ≤ induced (primitiveKernelMap (A := D i))
    (generateFrom (Set.range (primitiveKernelOpen (A := D i))))
  rw [induced_generateFrom_eq]
  apply le_generateFrom
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  refine ⟨kernelOpen (c0NonunitalSingle D i a), ?_, ?_⟩
  · exact isOpen_induced (f := primitiveKernelMap (A := c0Sum D))
      (isOpen_generateFrom_of_mem ⟨_, rfl⟩)
  · rw [c0SpectrumComponent_preimage_kernelOpen]
    congr 1
    exact lp.single_apply_self ∞ i a

-- @node: c0SpectrumComponent_isOpenEmbedding
/-- [The coordinate spectrum map identifies a summand's spectrum homeomorphically
with an open subset of the spectrum of the c₀ sum](goal). -/
lemma c0SpectrumComponent_isOpenEmbedding (i : ι) :
    Topology.IsOpenEmbedding (c0SpectrumComponent D i) := by
  refine ⟨⟨c0SpectrumComponent_isInducing D i, c0SpectrumComponent_injective D i⟩, ?_⟩
  rw [c0SpectrumComponent_range]
  exact idealOpenSet_isOpen _

-- @node: c0SpectrumComponent_cover
/-- [Every irreducible representation class of the c₀ sum is the pullback of
an irreducible representation class of some summand](goal). -/
lemma c0SpectrumComponent_cover (t : Spectrum (c0Sum D)) :
    ∃ i s, c0SpectrumComponent D i s = t := by
  classical
  induction t using Quotient.inductionOn with
  | h π =>
    obtain ⟨i, a, ha⟩ := c0Nonunital_exists_nonzero_coordinate D π
    have ht : Quotient.mk _ π ∈ idealOpenSet (c0NonunitalCoordinateIdeal D i) := by
      intro hkill
      apply ha
      apply hkill
      change c0NonunitalSingle D i a ∈ c0NonunitalCoordinateIdeal D i
      rw [mem_c0NonunitalCoordinateIdeal]
      intro j hj
      exact lp.single_apply_ne ∞ i a hj
    rw [← c0SpectrumComponent_range] at ht
    obtain ⟨s, hs⟩ := ht
    exact ⟨i, s, hs⟩

/-- If [every summand is of type I and all of its irreducible representations
have finite dimension](hyp:hD), then [the c₀ sum also has both properties](goal). -/
-- @node: c0Nonunital_isPreliminary
lemma c0Nonunital_isPreliminary (hD : ∀ i, IsPreliminary (D i)) :
    IsPreliminary (c0Sum D) := by
  have hf := c0Nonunital_finiteWeight D (fun i ↦ (hD i).2)
  exact ⟨isTypeI_of_finiteWeight hf, hf⟩

/-- [At any ordinal stage, the inverse image of the dimension-weight derivative
of the c₀ sum under a coordinate spectrum map equals the dimension-weight
derivative of that summand](goal). -/
-- @node: c0SpectrumComponent_derivative
lemma c0SpectrumComponent_derivative (i : ι) (α : Ordinal.{u + 1}) :
    c0SpectrumComponent D i ⁻¹' weightDerivative (dimensionWeight (c0Sum D)) α =
      weightDerivative (dimensionWeight (D i)) α := by
  let U := Set.range (c0SpectrumComponent D i)
  let e : Spectrum (D i) ≃ₜ U :=
    (c0SpectrumComponent_isOpenEmbedding D i).isEmbedding.toHomeomorph
  let w : U → ℕ∞ := fun t ↦ dimensionWeight (c0Sum D) t.1
  have he : dimensionWeight (D i) = w ∘ e :=
    funext (fun t ↦ (c0SpectrumComponent_dimension D i t).symm)
  rw [he, weightDerivative_homeomorph_preimage,
    weightDerivative_open_preimage _ _ (c0SpectrumComponent_isOpenEmbedding D i).isOpen_range]
  rfl

-- @node: c0SpectrumComponent_pointPedersenRank
/-- [An irreducible representation class of a summand and its pullback to the
c₀ sum have the same pointwise Pedersen rank](goal). -/
lemma c0SpectrumComponent_pointPedersenRank (i : ι) (t : Spectrum (D i)) :
    pointPedersenRank (c0SpectrumComponent D i t) = pointPedersenRank t := by
  let U := Set.range (c0SpectrumComponent D i)
  let e : Spectrum (D i) ≃ₜ U :=
    (c0SpectrumComponent_isOpenEmbedding D i).isEmbedding.toHomeomorph
  let w : U → ℕ∞ := fun s ↦ dimensionWeight (c0Sum D) s.1
  have he : dimensionWeight (D i) = w ∘ e :=
    funext (fun s ↦ (c0SpectrumComponent_dimension D i s).symm)
  change pointRank (dimensionWeight (c0Sum D)) (c0SpectrumComponent D i t) =
    pointRank (dimensionWeight (D i)) t
  rw [he, pointRank_homeomorph]
  exact (pointRank_open_restriction _ _
    (c0SpectrumComponent_isOpenEmbedding D i).isOpen_range (e t)).symm

/-- [The Pedersen rank of the c₀ sum is the supremum of the Pedersen ranks of
its summands](goal). -/
-- @node: c0Nonunital_pedersenRank
lemma c0Nonunital_pedersenRank : pedersenRank (c0Sum D) = ⨆ i, pedersenRank (D i) := by
  rw [pedersenRank_eq_iSup_pointPedersenRank]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro t
    obtain ⟨i, s, rfl⟩ := c0SpectrumComponent_cover D t
    rw [c0SpectrumComponent_pointPedersenRank]
    have hs : pointPedersenRank s ≤ pedersenRank (D i) := by
      rw [pedersenRank_eq_iSup_pointPedersenRank]
      exact Ordinal.le_iSup (fun q : Spectrum (D i) ↦ pointPedersenRank q) s
    exact hs.trans (Ordinal.le_iSup (fun j ↦ pedersenRank (D j)) i)
  · apply Ordinal.iSup_le
    intro i
    rw [pedersenRank_eq_iSup_pointPedersenRank]
    apply Ordinal.iSup_le
    intro t
    rw [← c0SpectrumComponent_pointPedersenRank D i t]
    exact Ordinal.le_iSup (fun q : Spectrum (c0Sum D) ↦ pointPedersenRank q)
      (c0SpectrumComponent D i t)

/-- If [a weight is strictly positive at every point](hyp:hw) and
[its derivative is empty at some ordinal stage](hyp:hex), then [its space length
is at most a given ordinal exactly when its derivative at that ordinal is empty](goal). -/
-- @node: spaceLength_le_iff_derivative_empty_of_positive
lemma spaceLength_le_iff_derivative_empty_of_positive
    {X : Type (u + 1)} [TopologicalSpace X] (w : X → ℕ∞) (hw : ∀ x, 0 < w x)
    (hex : ∃ β : Ordinal.{u + 1}, weightDerivative w β = ∅) (α : Ordinal.{u + 1}) :
    spaceLength w ≤ α ↔ weightDerivative w α = ∅ := by
  have hs : Function.support w = Set.univ := by
    ext x
    exact iff_of_true (ne_of_gt (hw x)) (Set.mem_univ x)
  have ho : IsOpen (Function.support w) := hs ▸ isOpen_univ
  constructor
  · intro hle
    have hmem : weightDerivative (fun x : Function.support w ↦ w x.1)
        (spaceLength w) = ∅ := csInf_mem (support_derivative_exhausts w hex)
    have hα : weightDerivative (fun x : Function.support w ↦ w x.1) α = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x hx ↦ by
        have := weightDerivative_antitone (fun x : Function.support w ↦ w x.1) hle hx
        simpa only [hmem, Set.mem_empty_iff_false] using this)
    rw [weightDerivative_open_preimage w _ ho] at hα
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hz : (⟨x, ne_of_gt (hw x)⟩ : Function.support w) ∈
        Subtype.val ⁻¹' weightDerivative w α := hx
    rw [hα] at hz
    exact hz
  · intro hα
    apply csInf_le'
    change weightDerivative (fun x : Function.support w ↦ w x.1) α = ∅
    rw [weightDerivative_open_preimage w _ ho, hα, Set.preimage_empty]

/-- If [the dimension-weight derivative of every summand becomes empty at some
ordinal stage](hyp:hex), then [the Pedersen length of the c₀ sum is the supremum
of the Pedersen lengths of its summands](goal). -/
-- @node: c0Nonunital_pedersenLength
lemma c0Nonunital_pedersenLength
    (hex : ∀ i, ∃ α : Ordinal.{u + 1}, weightDerivative (dimensionWeight (D i)) α = ∅) :
    pedersenLength (c0Sum D) = ⨆ i, pedersenLength (D i) := by
  let β := ⨆ i, pedersenLength (D i)
  have hempty : weightDerivative (dimensionWeight (c0Sum D)) β = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨i, s, rfl⟩ := c0SpectrumComponent_cover D t
    have hi : weightDerivative (dimensionWeight (D i)) β = ∅ :=
      (spaceLength_le_iff_derivative_empty_of_positive _ dimensionWeight_pos (hex i) β).mp
        (Ordinal.le_iSup (fun j ↦ pedersenLength (D j)) i)
    have hs : s ∈ weightDerivative (dimensionWeight (D i)) β := by
      rw [← c0SpectrumComponent_derivative D i β]
      exact ht
    rw [hi] at hs
    exact hs
  apply le_antisymm
  · exact (spaceLength_le_iff_derivative_empty_of_positive _ dimensionWeight_pos
      ⟨β, hempty⟩ β).mpr hempty
  · apply Ordinal.iSup_le
    intro i
    apply (spaceLength_le_iff_derivative_empty_of_positive _ dimensionWeight_pos
      (hex i) _).mpr
    have hsum : weightDerivative (dimensionWeight (c0Sum D))
        (pedersenLength (c0Sum D)) = ∅ :=
      (spaceLength_le_iff_derivative_empty_of_positive _ dimensionWeight_pos
        ⟨β, hempty⟩ _).mp le_rfl
    rw [← c0SpectrumComponent_derivative D i, hsum, Set.preimage_empty]

end Papers.LiminaryCharacterization20261113
