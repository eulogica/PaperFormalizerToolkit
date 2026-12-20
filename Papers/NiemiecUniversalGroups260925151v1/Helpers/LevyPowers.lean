module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Concentration
public import Mathlib.Topology.MetricSpace.Thickening

/-! Averaged finite powers and the metric comparison used in the Levy construction. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u

open scoped NNReal

variable {A : Type u} [AddCommGroup A]

/-- On [an abelian group](hyp:A), for [an additive group norm p](hyp:p) and
[a positive integer dimension m](hyp:m),
the [averaged norm on m-coordinate tuples](goal) assigns to each tuple the sum of the
norms of its coordinates divided by m. -/
-- @node: averagedPowerNorm
noncomputable def averagedPowerNorm (p : AddGroupNorm A) (m : ℕ+) :
    AddGroupNorm (Fin (m : ℕ) → A) where
  toFun x := (∑ i, p (x i)) / (m : ℕ)
  map_zero' := by simp
  add_le' x y := by
    have hm : (0 : ℝ) < (m : ℕ) := by exact_mod_cast m.pos
    change (∑ i, p (x i + y i)) / (m : ℕ) ≤
      (∑ i, p (x i)) / (m : ℕ) + (∑ i, p (y i)) / (m : ℕ)
    rw [← add_div, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ map_add_le_add p (x i) (y i)) hm.le
  neg' x := by simp only [Pi.neg_apply, map_neg_eq_map]
  eq_zero_of_map_eq_zero' x hx := by
    have hm : (m : ℕ) ≠ 0 := m.ne_zero
    have hs : ∑ i, p (x i) = 0 :=
      (div_eq_zero_iff.mp hx).resolve_right (by exact_mod_cast hm)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ apply_nonneg p (x i))).mp hs
    funext i
    exact eq_zero_of_map_eq_zero p (hz i (Finset.mem_univ i))

-- @node: averagedPowerNorm_apply
/-- [The averaged power norm of a tuple is the sum of its coordinate norms divided by
the number of coordinates](goal). -/
lemma averagedPowerNorm_apply (p : AddGroupNorm A) (m : ℕ+)
    (x : Fin (m : ℕ) → A) :
    averagedPowerNorm p m x = (∑ i, p (x i)) / (m : ℕ) := rfl

/-- [The averaged power norm of the constant tuple with entry a equals the original
norm of a](goal). -/
-- @node: averagedPowerNorm_diagonal
lemma averagedPowerNorm_diagonal (p : AddGroupNorm A) (m : ℕ+) (a : A) :
    averagedPowerNorm p m (fun _ ↦ a) = p a := by
  rw [averagedPowerNorm_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm : (m : ℕ) ≠ 0 := m.ne_zero
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hm)

-- @node: averagedPowerNorm_bounded
/-- If [every group element has norm at most one](hyp:hp),
[every tuple has averaged power norm at most one](goal). -/
lemma averagedPowerNorm_bounded (p : AddGroupNorm A) (m : ℕ+) (hp : ∀ a, p a ≤ 1)
    (x : Fin (m : ℕ) → A) : averagedPowerNorm p m x ≤ 1 := by
  have hm : (0 : ℝ) < (m : ℕ) := by exact_mod_cast m.pos
  rw [averagedPowerNorm_apply, div_le_iff₀ hm]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hp (x i)))

/-- [Sending a group element to the constant tuple with that entry preserves distances
for the metrics induced by the original norm and its averaged power norm](goal). -/
-- @node: averagedPowerNorm_diagonal_isometry
lemma averagedPowerNorm_diagonal_isometry (p : AddGroupNorm A) (m : ℕ+) :
    Isometry (α := WithValue A p)
      (β := WithValue (Fin (m : ℕ) → A) (averagedPowerNorm p m))
      (fun a ↦ fun _ ↦ a) := by
  apply isometry_iff_dist_eq.mpr
  intro a b
  change averagedPowerNorm p m (fun _ ↦ -(a : A) + (b : A)) = p (-(a : A) + (b : A))
  exact averagedPowerNorm_diagonal p m _

/-- If [every group element has norm at most D](hyp:hp),
[the averaged power norm of the difference of two tuples is at most D times the
fraction of coordinates at which they differ](goal). -/
-- @node: averagedPowerNorm_hamming_bound
lemma averagedPowerNorm_hamming_bound (p : AddGroupNorm A) (m : ℕ+) (D : ℝ)
    (hp : ∀ a, p a ≤ D) (x y : Fin (m : ℕ) → A) :
    averagedPowerNorm p m (x - y) ≤ D * normalizedHammingDist A m x y := by
  classical
  have hm : (0 : ℝ) < (m : ℕ) := by exact_mod_cast m.pos
  change (∑ i, p ((x - y) i)) / (m : ℕ) ≤ D * ((hammingDist x y : ℝ) / (m : ℕ))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hm.le
  calc
    ∑ i, p ((x - y) i) ≤ ∑ i : Fin (m : ℕ), if x i ≠ y i then D else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · exact hp _
      · simp only [ne_eq, not_not] at hi
        simp [Pi.sub_apply, hi]
    _ = D * (hammingDist x y : ℝ) := by
      simp [hammingDist, Finset.sum_ite, mul_comm]

/-- If [every element has norm at most D](hyp:hp) and an additive map from the tuple
group to another normed group [preserves the averaged power norm](hyp:hψ),
[the distance between the images of two tuples is at most D times the fraction of
coordinates at which they differ](goal). -/
-- @node: averagedPowerNorm_realization_dist
lemma averagedPowerNorm_realization_dist {G : Type u} [AddCommGroup G]
    (p : AddGroupNorm A) (q : AddGroupNorm G) (m : ℕ+) (D : ℝ)
    (hp : ∀ a, p a ≤ D)
    (ψ : (Fin (m : ℕ) → A) →+ G)
    (hψ : ∀ x, q (ψ x) = averagedPowerNorm p m x)
    (x y : Fin (m : ℕ) → A) :
    @dist (WithValue G q) _ (ψ x) (ψ y) ≤ D * normalizedHammingDist A m x y := by
  change q (-(ψ x) + ψ y) ≤ _
  rw [← map_neg, ← map_add, hψ]
  calc
    averagedPowerNorm p m (-x + y) = averagedPowerNorm p m (-(x - y)) :=
      congrArg (averagedPowerNorm p m) (by abel)
    _ = averagedPowerNorm p m (x - y) := map_neg_eq_map _ _
    _ ≤ _ := averagedPowerNorm_hamming_bound p m D hp x y

section Neighborhoods

open MeasureTheory

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

-- @node: openNeighborhood_eq_thickening
/-- [The open ε-neighborhood of a set equals its metric thickening by ε](goal). -/
lemma openNeighborhood_eq_thickening (E : Set X) (ε : ℝ) :
    openNeighborhood E ε = Metric.thickening ε E := by
  ext x
  exact Metric.mem_thickening_iff.symm

-- @node: isOpen_openNeighborhood
/-- [The open ε-neighborhood of any set in a metric space is open](goal). -/
lemma isOpen_openNeighborhood (E : Set X) (ε : ℝ) : IsOpen (openNeighborhood E ε) := by
  rw [openNeighborhood_eq_thickening]
  exact Metric.isOpen_thickening

/-- If [D is positive](hyp:hD) and [a map increases distances by at most a factor D](hyp:hf),
[the open ε/D-neighborhood of the inverse image of any set is contained in the inverse
image of that set's open ε-neighborhood](goal). -/
-- @node: openNeighborhood_preimage_of_dist_le
lemma openNeighborhood_preimage_of_dist_le (f : X → Y) (D : ℝ) (hD : 0 < D)
    (hf : ∀ x y, dist (f x) (f y) ≤ D * dist x y) (E : Set Y) (ε : ℝ) :
    openNeighborhood (f ⁻¹' E) (ε / D) ⊆ f ⁻¹' openNeighborhood E ε := by
  rintro x ⟨a, ha, hxa⟩
  refine ⟨f a, ha, (hf x a).trans_lt ?_⟩
  simpa only [mul_comm] using (lt_div_iff₀ hD).mp hxa

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- If [a map is measurable](hyp:hf), [sends the source probability measure to the target
measure](hyp:hmap), and [increases distances by at most a factor D](hyp:hdist), where
[D is positive](hyp:hD), then [the source probability of the open ε/D-neighborhood of
the inverse image of any set is at most the target measure of its open ε-neighborhood](goal). -/
-- @node: measureReal_openNeighborhood_preimage_le
lemma measureReal_openNeighborhood_preimage_le
    (ν : Measure X) [IsProbabilityMeasure ν] (μ : Measure Y)
    (f : X → Y) (hf : Measurable f) (hmap : Measure.map f ν = μ)
    (D : ℝ) (hD : 0 < D) (hdist : ∀ x y, dist (f x) (f y) ≤ D * dist x y)
    (E : Set Y) (ε : ℝ) :
    ν.real (openNeighborhood (f ⁻¹' E) (ε / D)) ≤ μ.real (openNeighborhood E ε) := by
  calc
    ν.real (openNeighborhood (f ⁻¹' E) (ε / D)) ≤
        ν.real (f ⁻¹' openNeighborhood E ε) :=
      measureReal_mono (openNeighborhood_preimage_of_dist_le f D hD hdist E ε)
    _ = μ.real (openNeighborhood E ε) := by
      rw [← hmap, map_measureReal_apply hf (isOpen_openNeighborhood E ε).measurableSet]

/-- If [a map is measurable](hyp:hf), [sends the source probability measure to the target
probability measure](hyp:hmap), and [increases distances by at most a factor D](hyp:hdist),
where [D is positive](hyp:hD), then for [a nonnegative radius ε](hyp:ε) that
[is positive](hyp:hε), [the target concentration function at ε is at most the source
concentration function at radius ε/D](goal). -/
-- @node: concentrationFunction_le_of_pushforward_dist_le
lemma concentrationFunction_le_of_pushforward_dist_le
    (ν : Measure X) [IsProbabilityMeasure ν] [BorelSpace X] (μ : Measure Y) [IsProbabilityMeasure μ]
    (f : X → Y) (hf : Measurable f) (hmap : Measure.map f ν = μ)
    (D : ℝ) (hD : 0 < D) (hdist : ∀ x y, dist (f x) (f y) ≤ D * dist x y)
    (ε : ℝ≥0) (hε : 0 < ε) :
    concentrationFunction μ ε ≤
      concentrationFunction ν ⟨(ε : ℝ) / D, div_nonneg ε.coe_nonneg hD.le⟩ := by
  let δ : ℝ≥0 := ⟨(ε : ℝ) / D, div_nonneg ε.coe_nonneg hD.le⟩
  have hδ : δ ≠ 0 := by
    apply ne_of_gt
    exact_mod_cast (div_pos (show (0 : ℝ) < ε from hε) hD)
  let Sν : Set ℝ := {t | ∃ E : Set X, MeasurableSet E ∧ (1 / 2 : ℝ) ≤ ν.real E ∧
    t = ν.real (openNeighborhood E δ)}
  let Sμ : Set ℝ := {t | ∃ E : Set Y, MeasurableSet E ∧ (1 / 2 : ℝ) ≤ μ.real E ∧
    t = μ.real (openNeighborhood E ε)}
  have hb : BddBelow Sν := by
    refine ⟨0, ?_⟩
    rintro t ⟨E, _, _, rfl⟩
    positivity
  have hn : Sμ.Nonempty := by
    refine ⟨μ.real (openNeighborhood Set.univ ε), Set.univ, MeasurableSet.univ, ?_, rfl⟩
    norm_num
  have hinf : sInf Sν ≤ sInf Sμ := by
    apply le_csInf hn
    rintro t ⟨E, hE, hhalf, rfl⟩
    have hpre : ν.real (f ⁻¹' E) = μ.real E := by
      rw [← hmap, map_measureReal_apply hf hE]
    have hmem : ν.real (openNeighborhood (f ⁻¹' E) δ) ∈ Sν := by
      refine ⟨f ⁻¹' E, ?_, ?_, rfl⟩
      · exact hE.preimage hf
      · rw [hpre]
        exact hhalf
    exact (csInf_le hb hmem).trans
      (measureReal_openNeighborhood_preimage_le ν μ f hf hmap D hD hdist E ε)
  change concentrationFunction μ ε ≤ concentrationFunction ν δ
  rw [concentrationFunction, if_neg (ne_of_gt hε), concentrationFunction, if_neg hδ]
  change 1 - sInf Sμ ≤ 1 - sInf Sν
  linarith

end Neighborhoods

end Papers.NiemiecUniversalGroups260925151v1
