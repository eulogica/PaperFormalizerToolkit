module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.ComplexityPolishSubgroups20261115.Foundations.DifferenceLemma
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRange
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactFractionalIndices

/-! The compact product construction in the Banach realization corollary. -/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachCompactProduct

open Set TopologicalSpace BorelHierarchy FractionalOrdinal
open scoped Ordinal

section Pointclasses

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {β : Ordinal.{0}} {A : Set X} {B : Set Y}

/-- Intersecting the two coordinate cylinders gives a difference of Pi sets at the same level. -/
theorem isDifferencePi_prod_of_isSigma_isPi (hβ : 0 < β)
    (hA : IsSigma X β A) (hB : IsPi Y β B) : IsDifferencePi (X × Y) β (A ×ˢ B) := by
  have hSecond : IsPi (X × Y) β (Prod.snd ⁻¹' B : Set (X × Y)) :=
    hB.preimage continuous_snd
  have hFirstCompl : IsPi (X × Y) β (Prod.fst ⁻¹' Aᶜ : Set (X × Y)) :=
    (show IsPi X β Aᶜ from by simpa only [IsPi, compl_compl] using hA).preimage continuous_fst
  refine ⟨_, _, hSecond, IsPi.inter_of_pos hβ hFirstCompl hSecond, ?_⟩
  ext p
  simp [mem_prod, and_comm]

/-- A section over a point of the second factor detects failure of the multiplicative class. -/
theorem not_isPi_prod (hB : B.Nonempty) (hA : ¬ IsPi X β A) :
    ¬ IsPi (X × Y) β (A ×ˢ B) := by
  obtain ⟨b, hb⟩ := hB
  intro h
  apply hA
  have hSection : Continuous (fun x : X ↦ (x, b)) := continuous_id.prodMk continuous_const
  simpa only [mk_preimage_prod_left hb] using
    h.preimage hSection

/-- A section over a point of the first factor detects failure of the additive class. -/
theorem not_isSigma_prod (hA : A.Nonempty) (hB : ¬ IsSigma Y β B) :
    ¬ IsSigma (X × Y) β (A ×ˢ B) := by
  obtain ⟨a, ha⟩ := hA
  intro h
  apply hB
  have hSection : Continuous (fun y : Y ↦ (a, y)) := continuous_const.prodMk continuous_id
  simpa only [mk_preimage_prod_right ha] using
    h.preimage hSection

end Pointclasses

section ProductOperator

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The product operator has precisely the product of the two original ranges. -/
theorem range_prodMap (T : E →L[ℝ] X) (U : F →L[ℝ] Y) :
    range (T.prodMap U) = range T ×ˢ range U :=
  Set.range_prodMap

/-- Injectivity is checked in each coordinate. -/
theorem injective_prodMap {T : E →L[ℝ] X} {U : F →L[ℝ] Y}
    (hT : Function.Injective T) (hU : Function.Injective U) :
    Function.Injective (T.prodMap U) := by
  intro p q hpq
  exact Prod.ext (hT (congrArg Prod.fst hpq)) (hU (congrArg Prod.snd hpq))

/-- Compact containing sets for the images of the two unit balls give compactness of the
product operator. The inherited product norm has the same topology as the finite ℓ₂ sum. -/
theorem isCompactOperator_prodMap {T : E →L[ℝ] X} {U : F →L[ℝ] Y}
    (hT : IsCompactOperator T) (hU : IsCompactOperator U) :
    IsCompactOperator (T.prodMap U) := by
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (r := 1)
  obtain ⟨L, hL, hUL⟩ := hU.image_closedBall_subset_compact (r := 1)
  apply (isCompactOperator_iff_image_closedBall_subset_compact (T.prodMap U).toLinearMap
    (r := 1) zero_lt_one).2
  refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hp
  have hFst : p.1 ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_fst_le p).trans hp
  have hSnd : p.2 ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_snd_le p).trans hp
  exact ⟨hTK ⟨p.1, hFst, rfl⟩, hUL ⟨p.2, hSnd, rfl⟩⟩

variable [CompleteSpace E] [SeparableSpace E] [CompleteSpace F] [SeparableSpace F]
  [CompleteSpace X] [SeparableSpace X] [CompleteSpace Y] [SeparableSpace Y]

/-- The product of an exact additive range and an exact multiplicative range at the same
positive countable level has exact difference complexity. Dual exclusion uses the subgroup
collapsing lemma on the actual product range with its transported Polish topology. -/
theorem exact_difference_range_prodMap {T : E →L[ℝ] X} {U : F →L[ℝ] Y}
    (hT : Function.Injective T) (hU : Function.Injective U)
    (β : CountableOrdinal) (hβ : 1 ≤ β.val)
    (hA : IsSigma X β.val (range T)) (hNotPi : ¬ IsPi X β.val (range T))
    (hB : IsPi Y β.val (range U)) (hNotSigma : ¬ IsSigma Y β.val (range U)) :
    let P := T.prodMap U
    IsDifferencePi (X × Y) β.val (range P) ∧
      ¬ IsPi (X × Y) β.val (range P) ∧
      ¬ IsSigma (X × Y) β.val (range P) ∧
      ¬ IsDifferencePi (X × Y) β.val (range P)ᶜ := by
  have hp : 0 < β.val := zero_lt_one.trans_le hβ
  have hDiff := isDifferencePi_prod_of_isSigma_isPi hp hA hB
  have hPi := not_isPi_prod (range_nonempty (f := U)) hNotPi
  have hSigma := not_isSigma_prod (range_nonempty (f := T)) hNotSigma
  refine ⟨by simpa only [range_prodMap] using hDiff,
    by simpa only [range_prodMap] using hPi,
    by simpa only [range_prodMap] using hSigma, ?_⟩
  intro hDual
  let : PolishSpace (Multiplicative (E × F)) := inferInstanceAs (PolishSpace (E × F))
  let : PolishSpace (Multiplicative (X × Y)) := inferInstanceAs (PolishSpace (X × Y))
  let P := T.prodMap U
  let f : Multiplicative (E × F) →* Multiplicative (X × Y) :=
    P.toLinearMap.toAddMonoidHom.toMultiplicative
  let H := PolishSubgroup.ofContinuousInjectiveHom f P.continuous (injective_prodMap hT hU)
  have hDual' : IsDifferencePi (Multiplicative (X × Y)) β.val (H.subgroup : Set _)ᶜ := hDual
  obtain h | h := H.dualDifference_collapse β hβ hDual'
  · apply hPi
    rw [← range_prodMap T U]
    exact h
  · apply hSigma
    rw [← range_prodMap T U]
    exact h

/-- The compact product realizes the manuscript's half-step at a successor base. -/
theorem compact_product_successor_index [MeasurableSpace (X × Y)] [BorelSpace (X × Y)]
    {T : E →L[ℝ] X} {U : F →L[ℝ] Y}
    (hT : Function.Injective T) (hU : Function.Injective U)
    (hcT : IsCompactOperator T) (hcU : IsCompactOperator U)
    (a : CountableOrdinal) (ha : ∃ b : Ordinal.{0}, a.val = b + 1)
    (hA : IsSigma X (successorRank a.val) (range T))
    (hNotPi : ¬ IsPi X (successorRank a.val) (range T))
    (hB : IsPi Y (successorRank a.val) (range U))
    (hNotSigma : ¬ IsSigma Y (successorRank a.val) (range U)) :
    let P := T.prodMap U
    Function.Injective P ∧ IsCompactOperator P ∧ range P ≠ univ ∧
      ∃ hBorel : MeasurableSet (range P), borelIndex (X × Y) (range P) hBorel = half a := by
  have hβ : 1 ≤ successorRank a.val := by
    exact Order.one_le_iff_ne_zero.mpr (ne_of_gt (successorRank_pos a.val))
  let β := ((CountableOrdinal.one.add a).succ : CountableOrdinal)
  obtain ⟨hDiff, _, hNoSigma, hNoDual⟩ :=
    exact_difference_range_prodMap hT hU β hβ hA hNotPi hB hNotSigma
  have hBorel := IsDifferencePi.measurable (X × Y) hDiff
  have hProper : range (T.prodMap U) ≠ univ := by
    intro h
    apply hNoSigma
    rw [h]
    exact IsSigma.univ_of_pos (successorRank_pos a.val)
  exact ⟨injective_prodMap hT hU, isCompactOperator_prodMap hcT hcU, hProper, hBorel,
    borelIndex_eq_half_of_exact_successor_difference hBorel a ha hDiff hNoDual⟩

end ProductOperator

end Papers.ComplexityPolishSubgroups20261115.BanachCompactProduct
