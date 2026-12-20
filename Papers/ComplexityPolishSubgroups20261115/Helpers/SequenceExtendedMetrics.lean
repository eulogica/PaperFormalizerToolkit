module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceStageInvariantMetric

/-!
# Extended metrics for the sum and supremum sequence lengths

The two metrics are defined on the literal full sequence group. Their real-valued
restrictions use exactly the subgroups on which the corresponding length is finite.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open CofinalSystem Filter Topology
open scoped ENNReal OnePoint

/-- The two sequence-length indices in Section 9. -/
inductive SequenceLengthIndex
  | one
  | infinity

variable {G : Type*} [CommGroup G]

/-- The sum and supremum of the given length over every coordinate of a row. -/
-- @node: def:sequence-lengths
noncomputable def sequenceLength (L : GroupNorm G) (i : SequenceLengthIndex)
    (x : ℕ → G) : ℝ≥0∞ :=
  match i with
  | .one => ∑' n, extendedLength L (x n)
  | .infinity => ⨆ n, extendedLength L (x n)

variable (L : GroupNorm G) (i : SequenceLengthIndex)

@[simp] theorem sequenceLength_one : sequenceLength L i 1 = 0 := by
  cases i <;> simp [sequenceLength]

@[simp] theorem sequenceLength_inv (x : ℕ → G) :
    sequenceLength L i x⁻¹ = sequenceLength L i x := by
  cases i <;> simp [sequenceLength]

theorem sequenceLength_mul_le (x y : ℕ → G) :
    sequenceLength L i (x * y) ≤ sequenceLength L i x + sequenceLength L i y := by
  cases i with
  | one =>
    exact (ENNReal.tsum_le_tsum (fun n ↦ extendedLength_mul_le L (x n) (y n))).trans
      ENNReal.tsum_add.le
  | infinity =>
    exact iSup_le fun n ↦ (extendedLength_mul_le L (x n) (y n)).trans
      (add_le_add (le_iSup (fun k ↦ extendedLength L (x k)) n)
        (le_iSup (fun k ↦ extendedLength L (y k)) n))

theorem coordinateLength_le_sequenceLength (x : ℕ → G) (n : ℕ) :
    extendedLength L (x n) ≤ sequenceLength L i x := by
  cases i with
  | one => exact ENNReal.le_tsum n
  | infinity => exact le_iSup (fun k ↦ extendedLength L (x k)) n

theorem sequenceLength_eq_zero (x : ℕ → G) : sequenceLength L i x = 0 ↔ x = 1 := by
  constructor
  · intro h
    funext n
    have hn := (coordinateLength_le_sequenceLength L i x n).trans_eq h
    change ENNReal.ofReal (L (x n)) ≤ 0 at hn
    apply eq_one_of_map_eq_zero L
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hn bot_le)) (apply_nonneg L _)
  · rintro rfl
    exact sequenceLength_one L i

/-- The manuscript's extended distance on the full sequence group. -/
noncomputable def sequenceEDist (x y : ℕ → G) : ℝ≥0∞ := sequenceLength L i (x⁻¹ * y)

theorem sequenceEDist_eq_zero (x y : ℕ → G) : sequenceEDist L i x y = 0 ↔ x = y :=
  (sequenceLength_eq_zero L i (x⁻¹ * y)).trans inv_mul_eq_one

theorem sequenceEDist_comm (x y : ℕ → G) :
    sequenceEDist L i x y = sequenceEDist L i y x := by
  simpa only [sequenceEDist, mul_inv_rev, inv_inv] using
    (sequenceLength_inv L i (x⁻¹ * y)).symm

theorem sequenceEDist_triangle (x y z : ℕ → G) :
    sequenceEDist L i x z ≤ sequenceEDist L i x y + sequenceEDist L i y z := by
  simpa [sequenceEDist, mul_assoc] using sequenceLength_mul_le L i (x⁻¹ * y) (y⁻¹ * z)

theorem sequenceEDist_mul_left (a x y : ℕ → G) :
    sequenceEDist L i (a * x) (a * y) = sequenceEDist L i x y := by
  simp [sequenceEDist, mul_inv_rev, mul_assoc]

/-- The full product carries the extended metric given by its sum or supremum. -/
@[instance_reducible]
noncomputable def sequenceEMetric : EMetricSpace (ℕ → G) where
  toPseudoEMetricSpace := PseudoEMetricSpace.ofEDist (sequenceEDist L i)
    (fun x ↦ (sequenceEDist_eq_zero L i x x).2 rfl)
    (sequenceEDist_comm L i) (sequenceEDist_triangle L i)
  eq_of_edist_eq_zero := (sequenceEDist_eq_zero L i _ _).1

/-- The literal subgroup of sequences having finite length at the chosen index. -/
noncomputable def finiteSequenceLength : Subgroup (ℕ → G) where
  carrier := {x | sequenceLength L i x < ⊤}
  one_mem' := by simp
  mul_mem' {x y} hx hy :=
    (sequenceLength_mul_le L i x y).trans_lt (ENNReal.add_lt_top.2 ⟨hx, hy⟩)
  inv_mem' {x} hx := by simpa only [Set.mem_ofPred_eq, sequenceLength_inv] using hx

theorem finiteSequenceLength_one : finiteSequenceLength L .one = finiteLengthRows L := by
  ext x
  rfl

theorem sequenceEDist_ne_top (x y : finiteSequenceLength L i) :
    sequenceEDist L i x.val y.val ≠ ⊤ :=
  (show sequenceLength L i (x⁻¹ * y : finiteSequenceLength L i).val < ⊤ from
    (x⁻¹ * y).property).ne

/-- The restriction of the extended length is a real-valued group length. -/
noncomputable def finiteSequenceGroupNorm : GroupNorm (finiteSequenceLength L i) where
  toFun x := (sequenceLength L i x.val).toReal
  map_one' := by simp
  mul_le' x y := by
    rw [← ENNReal.toReal_add x.property.ne y.property.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨x.property.ne, y.property.ne⟩)
      (sequenceLength_mul_le L i x.val y.val)
  inv' x := by simp
  eq_one_of_map_eq_zero' x hx := by
    apply Subtype.ext
    exact (sequenceLength_eq_zero L i x.val).1
      (((sequenceLength L i x.val).toReal_eq_zero_iff.1 hx).resolve_right x.property.ne)

theorem finiteSequenceGroupNorm_ofReal (x : finiteSequenceLength L i) :
    ENNReal.ofReal (finiteSequenceGroupNorm L i x) = sequenceLength L i x.val :=
  ENNReal.ofReal_toReal x.property.ne

/-- The restriction of the extended metric is the ordinary real-valued metric. -/
@[instance_reducible]
noncomputable def finiteSequenceMetric : MetricSpace (finiteSequenceLength L i) := by
  letI := sequenceEMetric L i
  exact EMetricSpace.toMetricSpace (sequenceEDist_ne_top L i)

theorem finiteSequenceMetric_dist (x y : finiteSequenceLength L i) :
    @dist _ (finiteSequenceMetric L i).toDist x y = finiteSequenceGroupNorm L i (x⁻¹ * y) := rfl

theorem finiteSequenceMetric_edist (x y : finiteSequenceLength L i) :
    @edist _ (finiteSequenceMetric L i).toEDist x y = sequenceEDist L i x.val y.val := rfl

section RowModels

variable [TopologicalSpace G]

/-- The fixed-length l1 model uses exactly the sum distance. -/
theorem sequenceEDist_lengthL1RowHom (h : CompatibleCompleteGroupNorm L)
    (f g : LengthL1Rows G L h) :
    sequenceEDist L .one (lengthL1RowHom G L h f) (lengthL1RowHom G L h g) =
      ENNReal.ofReal (dist f g) := by
  let := lengthNormedGroup G L h
  rw [dist_eq_norm_inv_mul, ← l1_extended_norm_sum G (f⁻¹ * g)]
  simp only [sequenceEDist, sequenceLength, extendedLength, ← map_inv, ← map_mul]
  exact tsum_congr fun n ↦ congrArg ENNReal.ofReal (lengthNormedGroup_norm G L h _).symm

variable [IsTopologicalGroup G]

/-- Restriction to the natural coordinates of the compact convergent-row model. -/
def convergentRowHom : C(OnePoint ℕ, G) →* (ℕ → G) where
  toFun f n := f n
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_convergentRowHom : Continuous (convergentRowHom (G := G)) :=
  continuous_pi fun n ↦ continuous_eval_const (n : OnePoint ℕ)

theorem convergentRowHom_range :
    Set.range (convergentRowHom (G := G)) = {r | ∃ a, Tendsto r atTop (𝓝 a)} := by
  ext r
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f ∞, (OnePoint.continuous_iff_from_nat f).1 f.continuous⟩
  · rintro ⟨a, ha⟩
    exact ⟨OnePoint.continuousMapMkNat r a ha, rfl⟩

end RowModels

section SupremumDistance

variable {H : Type*} [NormedCommGroup H]

theorem convergentRowHom_injective : Function.Injective (convergentRowHom (G := H)) := by
  intro f g h
  exact rowRestriction_injective (congrArg UniformFun.ofFun h)

/-- On convergent rows the compact model uses exactly the full-product supremum distance. -/
theorem sequenceEDist_convergentRowHom (L : GroupNorm H) (hL : ∀ x : H, ‖x‖ = L x)
    (f g : C(OnePoint ℕ, H)) :
    sequenceEDist L .infinity (convergentRowHom f) (convergentRowHom g) =
      ENNReal.ofReal (dist f g) := by
  change (⨆ n : ℕ, ENNReal.ofReal (L ((f n)⁻¹ * g n))) = ENNReal.ofReal (dist f g)
  simp only [← hL, ← dist_eq_norm_inv_mul]
  have hu : (⨆ n : ℕ, ENNReal.ofReal (dist (f n) (g n))) ≤ ENNReal.ofReal (dist f g) :=
    iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (ContinuousMap.dist_apply_le_dist (n : OnePoint ℕ))
  have hfin : (⨆ n : ℕ, ENNReal.ofReal (dist (f n) (g n))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  refine le_antisymm hu ((ENNReal.ofReal_le_iff_le_toReal hfin).2 ?_)
  exact (convergentRow_dist_le_iff f g _).2 fun n ↦
    (ENNReal.ofReal_le_iff_le_toReal hfin).1
      (le_iSup (fun k : ℕ ↦ ENNReal.ofReal (dist (f k) (g k))) n)

end SupremumDistance

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
