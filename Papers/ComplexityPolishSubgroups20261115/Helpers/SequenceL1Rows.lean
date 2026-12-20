module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootSubgroups
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Actual vector-free l1 root rows

The source group is only a NormedCommGroup. Additive/Multiplicative are type tags,
not a scalar/vector-space structure. The model is the genuine Mathlib lp at p=1;
its row map has exactly the finite extended norm-sum image and converges to 1.
Completeness is inherited from lp. Separability and the fixed GroupNorm metric
wrapper are separate next obligations.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Filter Topology
open scoped ENNReal OnePoint

variable (G : Type*) [NormedCommGroup G]

abbrev L1Add := lp (fun _ : ℕ ↦ Additive G) (1 : ℝ≥0∞)
abbrev L1Rows := Multiplicative (L1Add G)

/-- The actual row values, with the original multiplicative group operation. -/
def l1RowHom : L1Rows G →* (ℕ → G) where
  toFun f n := Additive.toMul (Multiplicative.toAdd f n)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem l1RowHom_injective : Function.Injective (l1RowHom G) := by
  intro f g h
  change Multiplicative.toAdd f = Multiplicative.toAdd g
  apply lp.ext
  funext n
  exact congrArg Additive.ofMul (congrArg (fun r : ℕ → G ↦ r n) h)

theorem l1_norm_summable (f : L1Rows G) :
    Summable (fun n : ℕ ↦ ‖l1RowHom G f n‖) := by
  change Summable (fun n : ℕ ↦ ‖Multiplicative.toAdd f n‖)
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    (lp.memℓp (Multiplicative.toAdd f)).summable
      (by norm_num : 0 < (1 : ℝ≥0∞).toReal)

theorem l1_norm_eq_tsum (f : L1Rows G) :
    ‖f‖ = ∑' n : ℕ, ‖l1RowHom G f n‖ := by
  change ‖Multiplicative.toAdd f‖ = ∑' n : ℕ, ‖Multiplicative.toAdd f n‖
  simpa only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one] using
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
      (Multiplicative.toAdd f)

theorem l1_extended_norm_sum (f : L1Rows G) :
    (∑' n : ℕ, ENNReal.ofReal ‖l1RowHom G f n‖) = ENNReal.ofReal ‖f‖ := by
  rw [l1_norm_eq_tsum G f]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg' _) (l1_norm_summable G f)).symm

theorem l1RowHom_range :
    Set.range (l1RowHom G) =
      {r : ℕ → G | (∑' n : ℕ, ENNReal.ofReal ‖r n‖) < ⊤} := by
  ext r
  constructor
  · rintro ⟨f, rfl⟩
    exact (l1_norm_summable G f).tsum_ofReal_lt_top
  · intro hr
    have hs : Summable (fun n : ℕ ↦ ‖r n‖) := by
      simpa only [ENNReal.toReal_ofReal (norm_nonneg' _)] using
        ENNReal.summable_toReal hr.ne
    have hm : Memℓp (fun n : ℕ ↦ Additive.ofMul (r n)) (1 : ℝ≥0∞) := by
      simpa [Memℓp] using hs
    exact ⟨Multiplicative.ofAdd ⟨(fun n ↦ Additive.ofMul (r n)), hm⟩, rfl⟩

theorem l1RowHom_range_fixedLength (L : GroupNorm G) (hL : ∀ g : G, ‖g‖ = L g) :
    Set.range (l1RowHom G) = (CofinalSystem.finiteLengthRows L : Set (ℕ → G)) := by
  rw [l1RowHom_range]
  ext r
  change (∑' n : ℕ, ENNReal.ofReal ‖r n‖) < ⊤ ↔
    (∑' n : ℕ, ENNReal.ofReal (L (r n))) < ⊤
  simp only [hL]

theorem l1Row_lipschitz_eval (n : ℕ) :
    LipschitzWith 1 (fun f : L1Rows G ↦ l1RowHom G f n) := by
  intro f g
  exact (lp.lipschitzWith_one_eval (E := fun _ : ℕ ↦ Additive G) 1 n)
    (Multiplicative.toAdd f) (Multiplicative.toAdd g)

theorem continuous_l1RowHom : Continuous (l1RowHom G) :=
  continuous_pi fun n ↦ (l1Row_lipschitz_eval G n).continuous

theorem l1Row_tendsto_one (f : L1Rows G) : Tendsto (l1RowHom G f) atTop (𝓝 1) :=
  tendsto_one_iff_norm_tendsto_zero.2
    ((l1_norm_summable G f).tendsto_cofinite_zero.mono_left atTop_le_cofinite)

instance l1RowsComplete [CompleteSpace G] : CompleteSpace (L1Rows G) := by
  have : CompleteSpace (Additive G) := by
    change CompleteSpace G
    infer_instance
  change CompleteSpace (L1Add G)
  infer_instance

/-- The actual l1 norm metric is invariant under the row group's left translations. -/
theorem l1Rows_leftIsometric : IsIsometricSMul (L1Rows G) (L1Rows G) := inferInstance

/-- The actual convergent root row, including its identity value at infinity. -/
noncomputable def l1ToConvergentRow (f : L1Rows G) : C(OnePoint ℕ, G) :=
  OnePoint.continuousMapMkNat (l1RowHom G f) 1 (l1Row_tendsto_one G f)

theorem l1ToConvergentRow_lipschitz : LipschitzWith 1 (l1ToConvergentRow G) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul]
  apply ContinuousMap.dist_le_iff_of_nonempty.2
  intro a
  refine OnePoint.rec ?_ (fun n ↦ ?_) a
  · change dist (1 : G) 1 ≤ dist f g
    simpa only [dist_self] using (dist_nonneg : 0 ≤ dist f g)
  · exact (l1Row_lipschitz_eval G n).dist_le_mul f g |>.trans_eq (one_mul _)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
