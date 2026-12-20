module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.DFinsupp
public import Papers.LiminaryCharacterization20261113.Helpers.Filtrations
public import Papers.LiminaryCharacterization20261113.Helpers.IdealOpenSets
public import Papers.LiminaryCharacterization20261113.Helpers.PedersenLengthOne
public import Toolkit.Foundations.Operator.CStarAlgebraBasics

/-! # c₀-sums of orthogonal closed ideals -/

@[expose] public section

open Set Filter
open scoped Topology ENNReal CStarAlgebra

universe u v

namespace Papers.LiminaryCharacterization20261113

open Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A] {ι : Type v}

/-- Suppose [elements from distinct ideals always multiply to zero](hyp:hIJ),
[each selected element belongs to its corresponding ideal](hyp:hf), and
[a common bound is nonnegative](hyp:hC) and [bounds every selected element's norm](hyp:hbound).
Then [the norm of the sum over any finite set of indices is at most that bound](goal). -/
theorem norm_sum_le_of_orthogonal_closedIdeals
    (I : ι → ClosedIdeal A)
    (hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0)
    (f : ι → A) (hf : ∀ i, f i ∈ (I i).1) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ i, ‖f i‖ ≤ C) (s : Finset ι) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hC
  | insert i s hi ih =>
    have hleft : star (f i) * (∑ j ∈ s, f j) = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro j hj
      have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      exact hIJ i j hij _ (Helpers.star_mem_closedTwoSidedIdeal
        (I i).1 (I i).2 _ (hf i)) _ (hf j)
    have hright : f i * star (∑ j ∈ s, f j) = 0 := by
      rw [star_sum, Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro j hj
      have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      exact hIJ i j hij _ (hf i) _ (Helpers.star_mem_closedTwoSidedIdeal
        (I j).1 (I j).2 _ (hf j))
    rw [Finset.sum_insert hi, Toolkit.Foundations.Operator.norm_add_eq_max_of_star_mul_eq_zero _ _ hleft hright]
    exact max_le (hbound i) ih

/-- If [elements from distinct ideals always multiply to zero](hyp:hIJ) and
[each selected element belongs to its corresponding ideal](hyp:hf), then
[the norm of their sum over a finite set is the largest selected norm, or zero for the empty
set](goal). -/
theorem nnnorm_sum_eq_sup_of_orthogonal_closedIdeals
    (I : ι → ClosedIdeal A)
    (hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0)
    (f : ι → A) (hf : ∀ i, f i ∈ (I i).1) (s : Finset ι) :
    ‖∑ i ∈ s, f i‖₊ = s.sup (fun i ↦ ‖f i‖₊) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hleft : star (f i) * (∑ j ∈ s, f j) = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro j hj
      have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      exact hIJ i j hij _ (Helpers.star_mem_closedTwoSidedIdeal
        (I i).1 (I i).2 _ (hf i)) _ (hf j)
    have hright : f i * star (∑ j ∈ s, f j) = 0 := by
      rw [star_sum, Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro j hj
      have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      exact hIJ i j hij _ (hf i) _ (Helpers.star_mem_closedTwoSidedIdeal
        (I j).1 (I j).2 _ (hf j))
    rw [Finset.sum_insert hi, Finset.sup_insert, ← ih]
    apply NNReal.eq
    exact Toolkit.Foundations.Operator.norm_add_eq_max_of_star_mul_eq_zero _ _ hleft hright

/-- For [a family of closed ideals](hyp:I) and [an index in that family](hyp:i),
[the coordinate algebra is the corresponding ideal, with its inherited algebraic operations
and norm](goal). -/
noncomputable abbrev OrthogonalIdealCoordinate (I : ι → ClosedIdeal A) (i : ι) :=
  ↥(closedIdealAlgebra (I i))

/-- For [a family of closed ideals](hyp:I), [the finite-support core consists of families of
elements in the corresponding ideals with only finitely many nonzero entries](goal). -/
abbrev OrthogonalIdealCore (I : ι → ClosedIdeal A) :=
  Π₀ i, OrthogonalIdealCoordinate I i

/-- For [the index type](hyp:ι), [classical reasoning provides a decision whether any two
indices are equal](goal). -/
noncomputable local instance : DecidableEq ι := Classical.decEq ι

/-- For [a family of closed ideals](hyp:I) and [a coordinate index](hyp:i),
[the coordinate inclusion is the complex-linear map sending an element of that ideal to the
same element in the ambient algebra](goal). -/
def orthogonalIdealCoordinateLinear (I : ι → ClosedIdeal A) (i : ι) :
    OrthogonalIdealCoordinate I i →ₗ[ℂ] A where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For [a family of closed ideals](hyp:I), [the summation map sends a finitely supported family
of ideal elements to their sum in the ambient algebra and is complex-linear](goal). -/
noncomputable def orthogonalIdealCoreSum (I : ι → ClosedIdeal A) :
    OrthogonalIdealCore I →ₗ[ℂ] A :=
  DFinsupp.lsum ℂ (orthogonalIdealCoordinateLinear I)

/-- Given [a family of closed ideals](hyp:I), [a coordinate index](hyp:i), and
[an element of the ideal at that index](hyp:a), [the single-coordinate family has this element
at that index and zero elsewhere, and belongs to the c₀ sum](goal). -/
noncomputable def orthogonalIdealC0Single (I : ι → ClosedIdeal A) (i : ι)
    (a : OrthogonalIdealCoordinate I i) : c0Sum (OrthogonalIdealCoordinate I) := by
  classical
  refine ⟨lp.single ∞ i a, ?_⟩
  change Tendsto (fun j ↦ ‖(lp.single ∞ i a : lp (OrthogonalIdealCoordinate I) ∞) j‖)
    cofinite (𝓝 0)
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_cofinite_ne i] with j hj
  rw [lp.single_apply_ne (E := OrthogonalIdealCoordinate I) ∞ i a hj]
  simp only [norm_zero]

/-- For [a family of closed ideals](hyp:I) and [a coordinate index](hyp:i),
[the complex-linear coordinate inclusion sends an ideal element to the c₀ family with that
element at the chosen index and zero elsewhere](goal). -/
noncomputable def orthogonalIdealCoordinateC0Linear (I : ι → ClosedIdeal A) (i : ι) :
    OrthogonalIdealCoordinate I i →ₗ[ℂ] c0Sum (OrthogonalIdealCoordinate I) where
  toFun := orthogonalIdealC0Single I i
  map_add' a b := by
    apply Subtype.ext
    exact lp.single_add ∞ i a b
  map_smul' c a := by
    apply Subtype.ext
    exact lp.single_smul ∞ i c a

/-- For [a family of closed ideals](hyp:I), [the core embedding is the complex-linear map
viewing each finitely supported family of ideal elements as a family in the c₀ sum](goal). -/
noncomputable def orthogonalIdealCoreEmbedding (I : ι → ClosedIdeal A) :
    OrthogonalIdealCore I →ₗ[ℂ] c0Sum (OrthogonalIdealCoordinate I) :=
  DFinsupp.lsum ℂ (orthogonalIdealCoordinateC0Linear I)

/-- [Summing a family supported at just one index gives its single ideal element, viewed in
the ambient algebra](goal). -/
@[simp] theorem orthogonalIdealCoreSum_single (I : ι → ClosedIdeal A)
    (i : ι) (a : OrthogonalIdealCoordinate I i) :
    orthogonalIdealCoreSum I (DFinsupp.single i a) = (a : A) :=
  DFinsupp.lsum_single ℂ (orthogonalIdealCoordinateLinear I) i a

/-- [Embedding a family supported at one index into the c₀ sum gives the single-coordinate
inclusion of its ideal element](goal). -/
@[simp] theorem orthogonalIdealCoreEmbedding_single (I : ι → ClosedIdeal A)
    (i : ι) (a : OrthogonalIdealCoordinate I i) :
    orthogonalIdealCoreEmbedding I (DFinsupp.single i a) = orthogonalIdealC0Single I i a :=
  DFinsupp.lsum_single ℂ (orthogonalIdealCoordinateC0Linear I) i a

/-- [At every index, the embedded finitely supported family has exactly its original
coordinate value](goal). -/
theorem orthogonalIdealCoreEmbedding_apply (I : ι → ClosedIdeal A)
    (f : OrthogonalIdealCore I) (j : ι) :
    (orthogonalIdealCoreEmbedding I f).1 j = f j := by
  classical
  induction f using DFinsupp.induction with
  | h0 => rfl
  | ha i a f hi ha ih =>
    rw [map_add, orthogonalIdealCoreEmbedding_single]
    change (lp.single ∞ i a) j + (orthogonalIdealCoreEmbedding I f).1 j =
      (DFinsupp.single i a) j + f j
    rw [ih]
    congr 1

/-- [Two finitely supported families with the same image in the c₀ sum are equal](goal). -/
theorem orthogonalIdealCoreEmbedding_injective (I : ι → ClosedIdeal A) :
    Function.Injective (orthogonalIdealCoreEmbedding I) := by
  intro f g h
  ext i
  rw [← orthogonalIdealCoreEmbedding_apply I f i,
    ← orthogonalIdealCoreEmbedding_apply I g i, h]

/-- [Every family in the c₀ sum can be approximated arbitrarily closely in norm by embedded
finitely supported families of ideal elements](goal). -/
theorem orthogonalIdealCoreEmbedding_denseRange (I : ι → ClosedIdeal A) :
    DenseRange (orthogonalIdealCoreEmbedding I) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hev : ∀ᶠ i : ι in cofinite, ‖x.1 i‖ < δ :=
    (tendsto_order.mp x.2).2 δ hδ
  have hfinite : {i : ι | δ ≤ ‖x.1 i‖}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using hev
  let s : Finset ι := hfinite.toFinset
  let f : OrthogonalIdealCore I := ∑ i ∈ s, DFinsupp.single i (x.1 i)
  have hf (i : ι) : f i = if i ∈ s then x.1 i else 0 := by
    classical
    simp [f]
  have hnorm : ‖(orthogonalIdealCoreEmbedding I f).1 - x.1‖ ≤ δ := by
    apply lp.norm_le_of_forall_le (le_of_lt hδ)
    intro i
    change ‖(orthogonalIdealCoreEmbedding I f).1 i - x.1 i‖ ≤ δ
    rw [orthogonalIdealCoreEmbedding_apply I f i, hf]
    by_cases hi : i ∈ s
    · simpa [hi] using (le_of_lt hδ)
    · have hnot : ¬ δ ≤ ‖x.1 i‖ := by
        intro h
        exact hi (by simpa [s, Set.Finite.mem_toFinset] using h)
      have htail : ‖x.1 i‖ < δ := lt_of_not_ge hnot
      simpa [hi] using le_of_lt htail
  refine ⟨orthogonalIdealCoreEmbedding I f, ⟨f, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  change ‖x.1 - (orthogonalIdealCoreEmbedding I f).1‖ < ε
  rw [norm_sub_rev]
  exact hnorm.trans_lt (by dsimp [δ]; linarith)

/-- [The core summation map equals the finite sum of the family's nonzero coordinates, each
viewed in the ambient algebra](goal). -/
theorem orthogonalIdealCoreSum_eq_sum (I : ι → ClosedIdeal A)
    (f : OrthogonalIdealCore I) :
    orthogonalIdealCoreSum I f = ∑ i ∈ f.support, (f i : A) := by
  classical
  simp only [orthogonalIdealCoreSum, DFinsupp.lsum_apply_apply,
    DFinsupp.sumAddHom_apply]
  rfl

/-- If [the right factor is a finite sum of coordinate ideal elements](hyp:hb), then
[multiplying it on the left by any ambient algebra element again gives a finite sum of
coordinate ideal elements](goal). -/
theorem orthogonalIdealCoreSum_range_mul_left (I : ι → ClosedIdeal A) (a : A)
    {b : A} (hb : b ∈ LinearMap.range (orthogonalIdealCoreSum I)) :
    a * b ∈ LinearMap.range (orthogonalIdealCoreSum I) := by
  obtain ⟨f, rfl⟩ := hb
  classical
  induction f using DFinsupp.induction with
  | h0 => simpa only [map_zero, mul_zero] using (LinearMap.range (orthogonalIdealCoreSum I)).zero_mem
  | ha i b f hi hb ih =>
      rw [map_add, orthogonalIdealCoreSum_single, mul_add]
      apply (LinearMap.range (orthogonalIdealCoreSum I)).add_mem
      · have hbI : (b : A) ∈ (I i).1 := b.property
        have hm : a * (b : A) ∈ (I i).1 := (I i).1.mul_mem_left a _ hbI
        refine ⟨DFinsupp.single i ⟨a * (b : A), ?_⟩,
          orthogonalIdealCoreSum_single I i _⟩
        change a * (b : A) ∈ (I i).1
        exact hm
      · exact ih

/-- If [the left factor is a finite sum of coordinate ideal elements](hyp:ha), then
[multiplying it on the right by any ambient algebra element again gives a finite sum of
coordinate ideal elements](goal). -/
theorem orthogonalIdealCoreSum_range_mul_right (I : ι → ClosedIdeal A)
    {a : A} (ha : a ∈ LinearMap.range (orthogonalIdealCoreSum I)) (b : A) :
    a * b ∈ LinearMap.range (orthogonalIdealCoreSum I) := by
  obtain ⟨f, rfl⟩ := ha
  classical
  induction f using DFinsupp.induction with
  | h0 => simpa only [map_zero, zero_mul] using (LinearMap.range (orthogonalIdealCoreSum I)).zero_mem
  | ha i a f hi ha ih =>
      rw [map_add, orthogonalIdealCoreSum_single, add_mul]
      apply (LinearMap.range (orthogonalIdealCoreSum I)).add_mem
      · have haI : (a : A) ∈ (I i).1 := a.property
        have hm : (a : A) * b ∈ (I i).1 := (I i).1.mul_mem_right _ _ haI
        refine ⟨DFinsupp.single i ⟨(a : A) * b, ?_⟩,
          orthogonalIdealCoreSum_single I i _⟩
        change (a : A) * b ∈ (I i).1
        exact hm
      · exact ih

/-- For [a family of closed ideals](hyp:I), [the closed range subspace is the norm closure of
all finite sums of elements from the coordinate ideals, regarded as a complex vector
subspace](goal). -/
noncomputable def orthogonalIdealCoreRangeClosureSubmodule (I : ι → ClosedIdeal A) :
    Submodule ℂ A := (LinearMap.range (orthogonalIdealCoreSum I)).topologicalClosure

/-- For [a family of closed ideals](hyp:I), [the closed range ideal is the norm closure of all
finite sums of coordinate ideal elements, equipped with its closed two-sided ideal
structure](goal). -/
noncomputable def orthogonalIdealCoreRangeClosure (I : ι → ClosedIdeal A) : ClosedIdeal A := by
  let R := orthogonalIdealCoreRangeClosureSubmodule I
  refine ⟨TwoSidedIdeal.mk' (R : Set A) R.zero_mem ?_ ?_ ?_ ?_, ?_⟩
  · exact fun hx hy ↦ R.add_mem hx hy
  · exact R.neg_mem
  · intro x y hy
    have hy' : y ∈ closure (LinearMap.range (orthogonalIdealCoreSum I) : Set A) := by
      simpa [R, orthogonalIdealCoreRangeClosureSubmodule, Submodule.topologicalClosure_coe]
        using hy
    have hmap : MapsTo (fun z : A ↦ x * z)
        (LinearMap.range (orthogonalIdealCoreSum I) : Set A)
        (LinearMap.range (orthogonalIdealCoreSum I) : Set A) :=
      fun _ hz ↦ orthogonalIdealCoreSum_range_mul_left I x hz
    have hmem := hmap.closure (continuous_const.mul continuous_id) hy'
    simpa [R, orthogonalIdealCoreRangeClosureSubmodule, Submodule.topologicalClosure_coe]
      using hmem
  · intro x y hx
    have hx' : x ∈ closure (LinearMap.range (orthogonalIdealCoreSum I) : Set A) := by
      simpa [R, orthogonalIdealCoreRangeClosureSubmodule, Submodule.topologicalClosure_coe]
        using hx
    have hmap : MapsTo (fun z : A ↦ z * y)
        (LinearMap.range (orthogonalIdealCoreSum I) : Set A)
        (LinearMap.range (orthogonalIdealCoreSum I) : Set A) :=
      fun _ hz ↦ orthogonalIdealCoreSum_range_mul_right I hz y
    have hmem := hmap.closure (continuous_id.mul continuous_const) hx'
    simpa [R, orthogonalIdealCoreRangeClosureSubmodule, Submodule.topologicalClosure_coe]
      using hmem
  · simpa only [R, orthogonalIdealCoreRangeClosureSubmodule,
      TwoSidedIdeal.coe_mk'] using
      (LinearMap.range (orthogonalIdealCoreSum I)).isClosed_topologicalClosure

/-- [Each coordinate ideal is contained in the norm closure of the finite sums of coordinate
ideal elements](goal). -/
theorem orthogonalIdealCoreRangeClosure_mono (I : ι → ClosedIdeal A) (i : ι) :
    (I i).1 ≤ (orthogonalIdealCoreRangeClosure I).1 := by
  intro a ha
  have hmem : a ∈ LinearMap.range (orthogonalIdealCoreSum I) := by
    refine ⟨DFinsupp.single i ⟨a, ?_⟩, orthogonalIdealCoreSum_single I i _⟩
    change a ∈ (I i).1
    exact ha
  have hclosure : a ∈ orthogonalIdealCoreRangeClosureSubmodule I :=
    Submodule.le_topologicalClosure _ hmem
  change a ∈ (orthogonalIdealCoreRangeClosureSubmodule I : Set A) at hclosure
  simpa only [orthogonalIdealCoreRangeClosure,
    orthogonalIdealCoreRangeClosureSubmodule, TwoSidedIdeal.mem_mk'] using hclosure

/-- If [a closed ideal contains every ideal in the family](hyp:hIJ) and
[the open subsets of the spectrum associated with the family cover the entire spectrum](hyp:hcover),
then [that closed ideal is the whole ambient algebra](goal). -/
theorem closedIdeal_eq_top_of_idealOpen_cover (I : ι → ClosedIdeal A)
    (J : ClosedIdeal A) (hIJ : ∀ i, (I i).1 ≤ J.1)
    (hcover : (⋃ i, idealOpenSet (I i).1) = Set.univ) : J.1 = ⊤ := by
  classical
  by_contra hJ
  have hex : ∃ a : A, a ∉ J.1 := by
    by_contra h
    have hall : ∀ a : A, a ∈ J.1 := by
      intro a
      by_contra ha
      exact h ⟨a, ha⟩
    apply hJ
    apply SetLike.coe_injective
    ext a
    simp [hall]
  have hQ : Nontrivial (Helpers.ClosedIdealQuotient J.1 J.2) := by
    by_contra hQ
    have hsub : Subsingleton (Helpers.ClosedIdealQuotient J.1 J.2) :=
      not_nontrivial_iff_subsingleton.mp hQ
    obtain ⟨a, ha⟩ := hex
    have hzero : Helpers.closedIdealQuotientMap J.1 J.2 a = 0 :=
      Subsingleton.elim _ _
    exact ha ((Helpers.closedIdealQuotientMap_eq_zero_iff J.1 J.2 a).mp hzero)
  obtain ⟨q⟩ := nonempty_spectrum_of_nontrivial hQ
  let t : Spectrum A := (Helpers.quotientDualHomeomorph J.1 J.2 q).1
  have ht : t ∈ Helpers.dualIdealHull J.1 := (Helpers.quotientDualHomeomorph J.1 J.2 q).2
  have htcover : t ∈ ⋃ i, idealOpenSet (I i).1 := by
    rw [hcover]
    exact Set.mem_univ t
  obtain ⟨i, hit⟩ := Set.mem_iUnion.mp htcover
  have hkernel : ((I i).1 : Set A) ⊆ algebraKernel t := by
    intro a ha
    exact ht (hIJ i ha)
  change ¬ ((I i).1 : Set A) ⊆ algebraKernel t at hit
  exact hit hkernel

/-- If [the open subsets of the spectrum associated with the coordinate ideals cover the
entire spectrum](hyp:hcover), then [every ambient algebra element can be approximated
arbitrarily closely in norm by finite sums of coordinate ideal elements](goal). -/
theorem orthogonalIdealCoreSum_denseRange_of_idealOpen_cover (I : ι → ClosedIdeal A)
    (hcover : (⋃ i, idealOpenSet (I i).1) = Set.univ) :
    DenseRange (orthogonalIdealCoreSum I) := by
  have htop := closedIdeal_eq_top_of_idealOpen_cover I
    (orthogonalIdealCoreRangeClosure I)
    (orthogonalIdealCoreRangeClosure_mono I) hcover
  intro a
  have hmem : a ∈ (orthogonalIdealCoreRangeClosure I).1 := by
    rw [htop]
    exact Set.mem_univ a
  have hrange : (LinearMap.range (orthogonalIdealCoreSum I) : Set A) =
      Set.range (orthogonalIdealCoreSum I) := by
    ext x
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, hf⟩
    · rintro ⟨f, hf⟩
      exact ⟨f, hf⟩
  rw [← hrange]
  simpa only [orthogonalIdealCoreRangeClosure,
    orthogonalIdealCoreRangeClosureSubmodule, TwoSidedIdeal.mem_mk',
    Submodule.topologicalClosure_coe] using hmem

/-- If [elements from distinct coordinate ideals always multiply to zero](hyp:hIJ), then
[the norm of the ambient sum of a finitely supported family equals the norm of that family
embedded in the c₀ sum](goal). -/
theorem orthogonalIdealCoreSum_norm_eq (I : ι → ClosedIdeal A)
    (hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0)
    (f : OrthogonalIdealCore I) :
    ‖orthogonalIdealCoreSum I f‖ = ‖orthogonalIdealCoreEmbedding I f‖ := by
  classical
  rw [orthogonalIdealCoreSum_eq_sum]
  apply le_antisymm
  · apply norm_sum_le_of_orthogonal_closedIdeals I hIJ (fun i ↦ (f i : A))
      (fun i ↦ (f i).property) _ (norm_nonneg _) _ f.support
    intro i
    exact (congrArg norm (congrArg Subtype.val
      (orthogonalIdealCoreEmbedding_apply I f i)).symm).trans_le
      (lp.norm_apply_le_norm ENNReal.top_ne_zero
        ((orthogonalIdealCoreEmbedding I f).1 : lp (OrthogonalIdealCoordinate I) ∞) i)
  · change ‖(orthogonalIdealCoreEmbedding I f).1‖ ≤ _
    apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro i
    rw [orthogonalIdealCoreEmbedding_apply]
    by_cases hi : f i = 0
    · simp only [hi, norm_zero]
      exact norm_nonneg _
    · have hs : i ∈ f.support := DFinsupp.mem_support_iff.mpr hi
      have h := Finset.le_sup (f := fun j ↦ ‖(f j : A)‖₊) hs
      rw [← nnnorm_sum_eq_sup_of_orthogonal_closedIdeals I hIJ
        (fun j ↦ (f j : A)) (fun j ↦ (f j).property) f.support] at h
      exact_mod_cast h

/-- If [elements from distinct coordinate ideals always multiply to zero](hyp:hIJ), then
[two finitely supported families with the same ambient sum must be equal](goal). -/
theorem orthogonalIdealCoreSum_injective (I : ι → ClosedIdeal A)
    (hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0) :
    Function.Injective (orthogonalIdealCoreSum I) := by
  intro f g h
  apply orthogonalIdealCoreEmbedding_injective I
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← map_sub, ← orthogonalIdealCoreSum_norm_eq I hIJ, map_sub, h, sub_self, norm_zero]

/-- If [the open subsets of the spectrum associated with the coordinate ideals cover the
entire spectrum](hyp:hcover), then [the inclusion of the summation range into the ambient
algebra has dense range: its elements approximate every ambient element in norm](goal). -/
theorem orthogonalIdealCoreSum_rangeSubtype_denseRange (I : ι → ClosedIdeal A)
    (hcover : (⋃ i, idealOpenSet (I i).1) = Set.univ) :
    DenseRange (LinearMap.range (orthogonalIdealCoreSum I)).subtype := by
  intro a
  have ha := orthogonalIdealCoreSum_denseRange_of_idealOpen_cover I hcover a
  have hset : Set.range (LinearMap.range (orthogonalIdealCoreSum I)).subtype =
      Set.range (orthogonalIdealCoreSum I) := by
    ext b
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨f, hf⟩ := c.property
      exact ⟨f, hf.trans hc⟩
    · rintro ⟨f, rfl⟩
      exact ⟨⟨orthogonalIdealCoreSum I f, ⟨f, rfl⟩⟩, rfl⟩
  rw [hset]
  exact ha

/-- If [elements from distinct coordinate ideals always multiply to zero](hyp:hIJ), then
[sending a finitely supported family to the summation range and then including it in the
ambient algebra gives the same norm as embedding the family in the c₀ sum](goal). -/
theorem orthogonalIdealCore_norm_range_equiv
    (I : ι → ClosedIdeal A)
    (hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0)
    (f : OrthogonalIdealCore I) :
    ‖(LinearMap.range (orthogonalIdealCoreSum I)).subtype
      (LinearEquiv.ofInjective (orthogonalIdealCoreSum I)
        (orthogonalIdealCoreSum_injective I hIJ) f)‖ =
      ‖orthogonalIdealCoreEmbedding I f‖ := by
  change ‖orthogonalIdealCoreSum I f‖ = ‖orthogonalIdealCoreEmbedding I f‖
  exact orthogonalIdealCoreSum_norm_eq I hIJ f

/-- For [a family of closed ideals](hyp:I) such that [elements from distinct ideals always
multiply to zero](hyp:hIJ) and [their associated open subsets cover the entire
spectrum](hyp:hcover), [the completed summation map is a complex-linear, norm-preserving
bijection from the c₀ sum of the ideals onto the ambient algebra](goal). -/
noncomputable def orthogonalIdealC0CompletionLinearIsometryEquiv
    (I : ι → ClosedIdeal A)
    (hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0)
    (hcover : (⋃ i, idealOpenSet (I i).1) = Set.univ) :
    c0Sum (OrthogonalIdealCoordinate I) ≃ₗᵢ[ℂ] A :=
  (LinearEquiv.ofInjective (orthogonalIdealCoreSum I)
      (orthogonalIdealCoreSum_injective I hIJ)).extendOfIsometry
    (orthogonalIdealCoreEmbedding I) (LinearMap.range (orthogonalIdealCoreSum I)).subtype
    (orthogonalIdealCoreEmbedding_denseRange I)
    (orthogonalIdealCoreSum_rangeSubtype_denseRange I hcover)
    (orthogonalIdealCore_norm_range_equiv I hIJ)

/-- If [elements from distinct coordinate ideals always multiply to zero](hyp:hIJ) and
[their associated open subsets cover the entire spectrum](hyp:hcover), then
[the completed summation map sends an embedded finitely supported family to the sum of its
entries in the ambient algebra](goal). -/
theorem orthogonalIdealC0CompletionLinearIsometryEquiv_core
    (I : ι → ClosedIdeal A)
    (hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0)
    (hcover : (⋃ i, idealOpenSet (I i).1) = Set.univ)
    (f : OrthogonalIdealCore I) :
    orthogonalIdealC0CompletionLinearIsometryEquiv I hIJ hcover
      (orthogonalIdealCoreEmbedding I f) = orthogonalIdealCoreSum I f := by
  exact LinearEquiv.extendOfIsometry_eq
    (LinearEquiv.ofInjective (orthogonalIdealCoreSum I)
      (orthogonalIdealCoreSum_injective I hIJ))
    (orthogonalIdealCoreEmbedding I) (LinearMap.range (orthogonalIdealCoreSum I)).subtype
    (orthogonalIdealCoreEmbedding_denseRange I)
    (orthogonalIdealCoreSum_rangeSubtype_denseRange I hcover)
    (orthogonalIdealCore_norm_range_equiv I hIJ) f

/-- If [elements from distinct coordinate ideals always multiply to zero](hyp:hIJ) and
[their associated open subsets cover the entire spectrum](hyp:hcover), then
[the completed summation map sends a single-coordinate family to its sole ideal element,
viewed in the ambient algebra](goal). -/
theorem orthogonalIdealC0CompletionLinearIsometryEquiv_single
    (I : ι → ClosedIdeal A)
    (hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0)
    (hcover : (⋃ i, idealOpenSet (I i).1) = Set.univ)
    (i : ι) (a : OrthogonalIdealCoordinate I i) :
    orthogonalIdealC0CompletionLinearIsometryEquiv I hIJ hcover
      (orthogonalIdealC0Single I i a) = (a : A) := by
  rw [← orthogonalIdealCoreEmbedding_single, orthogonalIdealC0CompletionLinearIsometryEquiv_core,
    orthogonalIdealCoreSum_single]

/-- [Taking the adjoint of a single-coordinate family gives the single-coordinate family
containing the adjoint of its ideal element](goal). -/
@[simp] theorem orthogonalIdealC0Single_star (I : ι → ClosedIdeal A)
    (i : ι) (a : OrthogonalIdealCoordinate I i) :
    star (orthogonalIdealC0Single I i a) =
      orthogonalIdealC0Single I i (star a) := by
  apply Subtype.ext
  apply lp.ext
  funext j
  by_cases hji : j = i
  · subst j
    simp [orthogonalIdealC0Single]
  · simp [orthogonalIdealC0Single, lp.star_apply, hji]

/-- [The product of two single-coordinate families supported at the same index is the
single-coordinate family containing the product of their ideal elements](goal). -/
theorem orthogonalIdealC0Single_mul_same (I : ι → ClosedIdeal A)
    (i : ι) (a b : OrthogonalIdealCoordinate I i) :
    orthogonalIdealC0Single I i a * orthogonalIdealC0Single I i b =
      orthogonalIdealC0Single I i (a * b) := by
  apply Subtype.ext
  apply lp.ext
  funext j
  by_cases hji : j = i
  · subst j
    simp [orthogonalIdealC0Single]
  · simp [orthogonalIdealC0Single, lp.infty_coeFn_mul, hji]

/-- If [the two coordinate indices are distinct](hyp:hij), then [the product of families
supported only at those respective indices is zero](goal). -/
theorem orthogonalIdealC0Single_mul_single_of_ne (I : ι → ClosedIdeal A)
    (i j : ι) (hij : i ≠ j)
    (a : OrthogonalIdealCoordinate I i) (b : OrthogonalIdealCoordinate I j) :
    orthogonalIdealC0Single I i a * orthogonalIdealC0Single I j b = 0 := by
  apply Subtype.ext
  apply lp.ext
  funext k
  by_cases hki : k = i
  · subst k
    simp [orthogonalIdealC0Single, lp.infty_coeFn_mul, hij]
  · simp [orthogonalIdealC0Single, lp.infty_coeFn_mul, hki]

/-- If [elements from distinct coordinate ideals always multiply to zero](hyp:hIJ) and
[their associated open subsets cover the entire spectrum](hyp:hcover), then
[the completed summation map sends the adjoint of a c₀ family to the adjoint of its
image](goal). -/
theorem orthogonalIdealC0CompletionLinearIsometryEquiv_map_star
    (I : ι → ClosedIdeal A)
    (hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0)
    (hcover : (⋃ i, idealOpenSet (I i).1) = Set.univ)
    (f : c0Sum (OrthogonalIdealCoordinate I)) :
    orthogonalIdealC0CompletionLinearIsometryEquiv I hIJ hcover (star f) =
      star (orthogonalIdealC0CompletionLinearIsometryEquiv I hIJ hcover f) := by
  let F := orthogonalIdealC0CompletionLinearIsometryEquiv I hIJ hcover
  have hs (i : ι) (a : OrthogonalIdealCoordinate I i) :
      F (orthogonalIdealC0Single I i a) = (a : A) :=
    orthogonalIdealC0CompletionLinearIsometryEquiv_single I hIJ hcover i a
  have hss (i : ι) (a : OrthogonalIdealCoordinate I i) :
      F (star (orthogonalIdealC0Single I i a)) = star (a : A) := by
    rw [orthogonalIdealC0Single_star, hs]
    rfl
  change F (star f) = star (F f)
  refine (orthogonalIdealCoreEmbedding_denseRange I).induction_on
    (p := fun z ↦ F (star z) = star (F z)) f ?_ ?_
  · exact isClosed_eq (F.continuous.comp continuous_star) (continuous_star.comp F.continuous)
  intro x
  classical
  induction x using DFinsupp.induction with
  | h0 => simp only [map_zero, star_zero]
  | ha i a x hi ha ih =>
      simp only [map_add, orthogonalIdealCoreEmbedding_single, star_add, hss, ih, hs]

/-- If [elements from distinct coordinate ideals always multiply to zero](hyp:hIJ) and
[their associated open subsets cover the entire spectrum](hyp:hcover), then
[the completed summation map sends the product of two c₀ families to the product of their
images in the same order](goal). -/
theorem orthogonalIdealC0CompletionLinearIsometryEquiv_map_mul
    (I : ι → ClosedIdeal A)
    (hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0)
    (hcover : (⋃ i, idealOpenSet (I i).1) = Set.univ)
    (f g : c0Sum (OrthogonalIdealCoordinate I)) :
    orthogonalIdealC0CompletionLinearIsometryEquiv I hIJ hcover (f * g) =
      orthogonalIdealC0CompletionLinearIsometryEquiv I hIJ hcover f *
        orthogonalIdealC0CompletionLinearIsometryEquiv I hIJ hcover g := by
  let F := orthogonalIdealC0CompletionLinearIsometryEquiv I hIJ hcover
  have hs (i : ι) (a : OrthogonalIdealCoordinate I i) :
      F (orthogonalIdealC0Single I i a) = (a : A) :=
    orthogonalIdealC0CompletionLinearIsometryEquiv_single I hIJ hcover i a
  have hpair (i j : ι) (a : OrthogonalIdealCoordinate I i)
      (b : OrthogonalIdealCoordinate I j) :
      F (orthogonalIdealC0Single I i a * orthogonalIdealC0Single I j b) =
        (a : A) * (b : A) := by
    classical
    by_cases hij : i = j
    · subst j
      rw [orthogonalIdealC0Single_mul_same, hs]
      rfl
    · rw [orthogonalIdealC0Single_mul_single_of_ne I i j hij, map_zero]
      have ha : (a : A) ∈ (I i).1 := a.property
      have hb : (b : A) ∈ (I j).1 := b.property
      exact (hIJ i j hij (a : A) ha (b : A) hb).symm
  have hsingle (i : ι) (a : OrthogonalIdealCoordinate I i)
      (y : OrthogonalIdealCore I) :
      F (orthogonalIdealC0Single I i a * orthogonalIdealCoreEmbedding I y) =
        (a : A) * F (orthogonalIdealCoreEmbedding I y) := by
    classical
    induction y using DFinsupp.induction with
    | h0 => simp only [map_zero, mul_zero]
    | ha j b y hj hb ih =>
        simp only [map_add, orthogonalIdealCoreEmbedding_single, mul_add, hpair, ih, hs]
  have hcore (x y : OrthogonalIdealCore I) :
      F (orthogonalIdealCoreEmbedding I x * orthogonalIdealCoreEmbedding I y) =
        F (orthogonalIdealCoreEmbedding I x) * F (orthogonalIdealCoreEmbedding I y) := by
    classical
    induction x using DFinsupp.induction with
    | h0 => simp only [map_zero, zero_mul]
    | ha i a x hi ha ih =>
        simp only [map_add, orthogonalIdealCoreEmbedding_single, add_mul, hsingle, ih, hs]
  change F (f * g) = F f * F g
  exact (orthogonalIdealCoreEmbedding_denseRange I).induction_on₂
    (p := fun x y ↦ F (x * y) = F x * F y)
    (isClosed_eq (F.continuous.comp (continuous_fst.mul continuous_snd))
      ((F.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd)))
    hcore f g

/-- For [a family of closed ideals](hyp:I) such that [elements from distinct ideals always
multiply to zero](hyp:hIJ) and [their associated open subsets cover the entire
spectrum](hyp:hcover), [summation defines a bijection from their c₀ sum onto the ambient
algebra that preserves addition, multiplication, complex scalar multiplication, and
adjoints](goal). -/
noncomputable def orthogonalIdealC0Equivalence
    (I : ι → ClosedIdeal A)
    (hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0)
    (hcover : (⋃ i, idealOpenSet (I i).1) = Set.univ) :
    c0Sum (OrthogonalIdealCoordinate I) ≃⋆ₐ[ℂ] A where
  toEquiv := (orthogonalIdealC0CompletionLinearIsometryEquiv I hIJ hcover).toEquiv
  map_add' := map_add (orthogonalIdealC0CompletionLinearIsometryEquiv I hIJ hcover)
  map_mul' := orthogonalIdealC0CompletionLinearIsometryEquiv_map_mul I hIJ hcover
  map_smul' := map_smul (orthogonalIdealC0CompletionLinearIsometryEquiv I hIJ hcover)
  map_star' := orthogonalIdealC0CompletionLinearIsometryEquiv_map_star I hIJ hcover

/-- If [elements from distinct coordinate ideals always multiply to zero](hyp:hIJ) and
[their associated open subsets cover the entire spectrum](hyp:hcover), then
[the summation equivalence preserving the algebra operations and adjoints sends a
single-coordinate family to its sole ideal element in the ambient algebra](goal). -/
-- keep: This C0-equivalence supports direct-sum reconstruction of homogeneous pieces.
theorem orthogonalIdealC0Equivalence_single
    (I : ι → ClosedIdeal A)
    (hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0)
    (hcover : (⋃ i, idealOpenSet (I i).1) = Set.univ)
    (i : ι) (a : OrthogonalIdealCoordinate I i) :
    orthogonalIdealC0Equivalence I hIJ hcover (orthogonalIdealC0Single I i a) = (a : A) :=
  orthogonalIdealC0CompletionLinearIsometryEquiv_single I hIJ hcover i a

end Papers.LiminaryCharacterization20261113

