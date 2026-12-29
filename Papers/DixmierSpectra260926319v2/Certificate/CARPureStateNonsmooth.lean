module

public import Papers.DixmierSpectra260926319v2.Certificate.CARSubquotientReduction
public import Papers.DixmierSpectra260926319v2.Certificate.EventualEqualityNonsmooth
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PrimitiveSpectrumBaire

/-!
# Product pure states of the CAR algebra

A sequence x of zeros and ones determines a decreasing sequence of minimal projections of the matrix
stages of the CAR algebra, and there is exactly one state which is one at all of them. It is pure
and depends continuously on x. Two such states are equivalent if and only if the sequences are
eventually equal, so the equivalence of the pure states of the CAR algebra has no Borel classifier.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace
open Toolkit.Tricks.Analysis.Normed Toolkit.Staging.GlimmTower
open scoped Matrix.Norms.L2Operator

local notation "Cantor" => (ℕ → Bool)
local notation "PureCAR" => {f : WeakDual ℂ CARAlgebra // IsPureState f}

/-- The index of the new coordinate of a bit. -/
def bitIndex (b : Bool) : Fin 2 := if b then 1 else 0

theorem bitIndex_injective : Function.Injective bitIndex := by decide

/-- The index of the first n terms of a sequence among the basis vectors of the stage n. -/
def cantorIndex (x : Cantor) : ∀ n : ℕ, Fin (2 ^ n)
  | 0 => ⟨0, by norm_num⟩
  | n + 1 => carStepIndex n (cantorIndex x n, bitIndex (x n))

theorem continuous_cantorIndex (n : ℕ) : Continuous fun x : Cantor => cantorIndex x n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (continuous_of_discreteTopology (f := fun p : Fin (2 ^ n) × Bool =>
      carStepIndex n (p.1, bitIndex p.2))).comp (ih.prodMk (continuous_apply n))

/-- The connecting maps on the entries of the columns of a sequence. -/
theorem carStageMap_apply_cantorIndex (x : Cantor) {n m : ℕ} (h : n ≤ m) (M : CARMatrix n) :
    carStageMap n m h M (cantorIndex x m) (cantorIndex x m) =
      M (cantorIndex x n) (cantorIndex x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [carStageMap_self]; rfl
  | succ m h ih =>
    rw [carStageMap_succ h]
    change carMatrixStep m (carStageMap n m h M) (carStepIndex m _) (carStepIndex m _) = _
    rw [isStep_carMatrixStep, if_pos rfl, ih]

/-- The matrix unit between the first n terms of two sequences which agree from n on is mapped to
the matrix unit of a later stage, on the column of the second sequence. -/
theorem carStageMap_single_apply {x y : Cantor} {n m : ℕ} (h : n ≤ m)
    (hxy : ∀ k, n ≤ k → x k = y k) (i : Fin (2 ^ m)) :
    carStageMap n m h (Matrix.single (cantorIndex x n) (cantorIndex y n) 1) i (cantorIndex y m) =
      if i = cantorIndex x m then 1 else 0 := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [carStageMap_self]
    change Matrix.single (cantorIndex x n) (cantorIndex y n) (1 : ℂ) i (cantorIndex y n) = _
    rw [Matrix.single_apply]
    simp only [and_true, eq_comm]
  | succ m h ih =>
    obtain ⟨⟨s, j⟩, rfl⟩ := (carStepIndex m).surjective i
    rw [carStageMap_succ h]
    change carMatrixStep m (carStageMap n m h _) (carStepIndex m (s, j)) (carStepIndex m _) = _
    rw [isStep_carMatrixStep, ih s]
    simp only [cantorIndex, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, hxy m h]
    by_cases h1 : j = bitIndex (y m) <;> simp [h1]

/-- The minimal projection of the stage n of a sequence. -/
noncomputable def cantorProjection (x : Cantor) (n : ℕ) : CARAlgebra :=
  carInclusion n (Matrix.single (cantorIndex x n) (cantorIndex x n) 1)

theorem star_cantorProjection (x : Cantor) (n : ℕ) :
    star (cantorProjection x n) = cantorProjection x n := by
  rw [cantorProjection, ← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single,
    star_one]

/-- The compression of a matrix by the minimal projection is a multiple of the projection. -/
theorem cantorProjection_mul_mul (x : Cantor) (n : ℕ) (M : CARMatrix n) :
    cantorProjection x n * carInclusion n M * cantorProjection x n =
      M (cantorIndex x n) (cantorIndex x n) • cantorProjection x n := by
  rw [cantorProjection, ← map_mul, ← map_mul, ← map_smul]
  congr 1
  rw [Matrix.single_mul_mul_single, Matrix.smul_single, one_mul, mul_one, smul_eq_mul, mul_one]

theorem cantorProjection_mul_self (x : Cantor) (n : ℕ) :
    cantorProjection x n * cantorProjection x n = cantorProjection x n := by
  rw [cantorProjection, ← map_mul, Matrix.single_mul_single_same, one_mul]

theorem norm_cantorProjection (x : Cantor) (n : ℕ) : ‖cantorProjection x n‖ = 1 := by
  have h1 : ‖cantorProjection x n‖ * ‖cantorProjection x n‖ = ‖cantorProjection x n‖ := by
    rw [← CStarRing.norm_star_mul_self, star_cantorProjection, cantorProjection_mul_self]
  have h0 : ‖cantorProjection x n‖ ≠ 0 := by
    rw [norm_ne_zero_iff, cantorProjection]
    intro h
    have h2 := (carInclusion_isometry n).injective (h.trans (map_zero _).symm)
    have h3 := congrFun (congrFun h2 (cantorIndex x n)) (cantorIndex x n)
    rw [Matrix.single_apply_same] at h3
    exact one_ne_zero h3
  exact mul_right_cancel₀ h0 (h1.trans (one_mul _).symm)

/-- A quasi-state which is one at the projection of the stage n has the diagonal entry of the
sequence as its value on the matrices of that stage. -/
theorem apply_carInclusion_of_eq_one {f : WeakDual ℂ CARAlgebra}
    (hf : f ∈ quasiStateSpace CARAlgebra) (x : Cantor) (n : ℕ)
    (h : f (cantorProjection x n) = 1) (M : CARMatrix n) :
    f (carInclusion n M) = M (cantorIndex x n) (cantorIndex x n) := by
  have h1 := quasiState_conj_eq hf (norm_cantorProjection x n).le h (carInclusion n M)
  rw [star_cantorProjection, cantorProjection_mul_mul, map_smul, h, smul_eq_mul, mul_one] at h1
  exact h1.symm

/-- There is a pure state which is one at all projections of a sequence. -/
theorem exists_cantorPureState (x : Cantor) :
    ∃ f : PureCAR, ∀ (n : ℕ) (M : CARMatrix n),
      f.val (carInclusion n M) = M (cantorIndex x n) (cantorIndex x n) := by
  obtain ⟨f, hf, h⟩ := exists_isPureState_forall_eq_one (cantorProjection x)
    (fun n => (norm_cantorProjection x n).le) fun N => by
      obtain ⟨f, hf, h⟩ := exists_quasiState_apply_star_mul_self_eq_sq_norm (cantorProjection x N)
      rw [star_cantorProjection, cantorProjection_mul_self, norm_cantorProjection] at h
      have h1 : f (cantorProjection x N) = 1 := by rw [h]; norm_num
      refine ⟨f, hf, fun n hn => ?_⟩
      have h2 := DFunLike.congr_fun (carInclusion_comp hn.le)
        (Matrix.single (cantorIndex x n) (cantorIndex x n) 1)
      rw [cantorProjection, ← h2, StarAlgHom.comp_apply,
        apply_carInclusion_of_eq_one hf x N h1, carStageMap_apply_cantorIndex,
        Matrix.single_apply_same]
  exact ⟨⟨f, hf⟩, fun n M => apply_carInclusion_of_eq_one hf.2.1 x n (h n) M⟩

/-- The product pure state of a sequence. -/
noncomputable def cantorPureState (x : Cantor) : PureCAR := (exists_cantorPureState x).choose

theorem cantorPureState_apply (x : Cantor) (n : ℕ) (M : CARMatrix n) :
    (cantorPureState x).val (carInclusion n M) = M (cantorIndex x n) (cantorIndex x n) :=
  (exists_cantorPureState x).choose_spec n M

/-- Each element of the CAR algebra is close to a matrix of some stage. -/
theorem exists_norm_sub_carInclusion_lt (a : CARAlgebra) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∃ M : CARMatrix n, ‖a - carInclusion n M‖ < ε := by
  obtain ⟨b, hb, h⟩ := Metric.mem_closure_iff.mp (dense_iUnion_carInclusion a) ε hε
  obtain ⟨n, M, rfl⟩ := Set.mem_iUnion.mp hb
  exact ⟨n, M, by rwa [dist_eq_norm] at h⟩

theorem continuous_cantorPureState : Continuous cantorPureState := by
  apply continuous_induced_rng.mpr
  apply WeakDual.continuous_of_continuous_eval
  intro a
  refine continuous_of_uniform_approx_of_continuous fun V hV => ?_
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
  obtain ⟨n, M, hM⟩ := exists_norm_sub_carInclusion_lt a hε
  refine ⟨fun x => M (cantorIndex x n) (cantorIndex x n),
    (continuous_of_discreteTopology (f := fun i => M i i)).comp (continuous_cantorIndex n),
    fun x => hεV ?_⟩
  change dist ((cantorPureState x).val a) _ < ε
  rw [dist_eq_norm]
  change ‖(cantorPureState x).val a - M (cantorIndex x n) (cantorIndex x n)‖ < ε
  rw [← cantorPureState_apply x n M, ← map_sub]
  exact (norm_quasiState_apply_le _ (cantorPureState x).property.2.1 _).trans_lt hM

/-- The product states of eventually equal sequences are equivalent. -/
theorem pureStateGNSEquivalent_of_eventuallyEqual {x y : Cantor} (h : beckerKechrisE0 x y) :
    pureStateGNSEquivalent (cantorPureState x) (cantorPureState y) := by
  obtain ⟨N, hN⟩ := h
  rw [pureStateGNSEquivalent_iff_exists_conj]
  let c := carInclusion N (Matrix.single (cantorIndex x N) (cantorIndex y N) 1)
  refine ⟨c, fun a => ?_⟩
  have hcont : Continuous fun a : CARAlgebra => star c * a * c := by fun_prop
  refine (isClosed_eq (cantorPureState x).val.toStrongDual.continuous
    ((cantorPureState y).val.toStrongDual.continuous.comp hcont)).closure_subset_iff.mpr ?_
    (dense_iUnion_carInclusion a)
  refine Set.iUnion_subset fun n => ?_
  rintro _ ⟨M₀, rfl⟩
  -- Pass to a common stage.
  let m := max n N
  let M : CARMatrix m := carStageMap n m (le_max_left _ _) M₀
  let D : CARMatrix m := carStageMap N m (le_max_right _ _)
    (Matrix.single (cantorIndex x N) (cantorIndex y N) 1)
  have hM : carInclusion n M₀ = carInclusion m M :=
    (DFunLike.congr_fun (carInclusion_comp (le_max_left n N)) M₀).symm
  have hD : c = carInclusion m D :=
    (DFunLike.congr_fun (carInclusion_comp (le_max_right n N)) _).symm
  change (cantorPureState x).val (carInclusion n M₀) =
    (cantorPureState y).val (star c * carInclusion n M₀ * c)
  rw [hM, hD, ← map_star, ← map_mul, ← map_mul, cantorPureState_apply, cantorPureState_apply]
  have hDe (i : Fin (2 ^ m)) : D i (cantorIndex y m) = if i = cantorIndex x m then 1 else 0 :=
    carStageMap_single_apply (le_max_right _ _) hN i
  rw [Matrix.mul_apply]
  simp_rw [hDe, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Matrix.mul_apply]
  simp_rw [Matrix.star_apply, hDe, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

/-- The diagonal projection of the stage n + 1 onto a value of the last coordinate. -/
def bitProjection (n : ℕ) (b : Bool) : CARMatrix (n + 1) :=
  Matrix.diagonal fun k => if ((carStepIndex n).symm k).2 = bitIndex b then 1 else 0

theorem bitProjection_apply_cantorIndex (x : Cantor) (n : ℕ) (b : Bool) :
    bitProjection n b (cantorIndex x (n + 1)) (cantorIndex x (n + 1)) =
      if x n = b then 1 else 0 := by
  rw [bitProjection, Matrix.diagonal_apply_eq, cantorIndex, Equiv.symm_apply_apply]
  simp only [bitIndex_injective.eq_iff]

theorem norm_bitProjection_le (n : ℕ) (b : Bool) : ‖bitProjection n b‖ ≤ 1 := by
  rw [bitProjection, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  split_ifs
  · rw [norm_one]
  · rw [norm_zero]; exact zero_le_one

/-- The projection commutes with the matrices of the previous stage. -/
theorem bitProjection_mul (n : ℕ) (b : Bool) (M : CARMatrix n) :
    bitProjection n b * carMatrixStep n M = carMatrixStep n M * bitProjection n b := by
  ext i k
  obtain ⟨⟨s, i⟩, rfl⟩ := (carStepIndex n).surjective i
  obtain ⟨⟨t, k⟩, rfl⟩ := (carStepIndex n).surjective k
  rw [bitProjection, Matrix.diagonal_mul, Matrix.mul_diagonal, isStep_carMatrixStep,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  by_cases h : i = k
  · subst h; rw [mul_comm]
  · rw [if_neg h, mul_zero, zero_mul]

/-- Sequences with equivalent product states are eventually equal. -/
theorem eventuallyEqual_of_pureStateGNSEquivalent {x y : Cantor}
    (h : pureStateGNSEquivalent (cantorPureState x) (cantorPureState y)) :
    beckerKechrisE0 x y := by
  obtain ⟨c, hc⟩ := (pureStateGNSEquivalent_iff_exists_conj _ _).mp h
  let δ : ℝ := 1 / (2 * (‖c‖ + 1))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ * (2 * (‖c‖ + 1)) = 1 := by
    rw [div_mul_cancel₀]; positivity
  obtain ⟨N, D₀, hD₀⟩ := exists_norm_sub_carInclusion_lt c hδ
  refine ⟨N, fun n hn => ?_⟩
  by_contra hxy
  let D : CARMatrix (n + 1) := carMatrixStep n (carStageMap N n hn D₀)
  let Q := bitProjection n (x n)
  let d := carInclusion (n + 1) D
  let q := carInclusion (n + 1) Q
  have hd : d = carInclusion N D₀ := by
    have h1 := DFunLike.congr_fun (carInclusion_comp (hn.trans (Nat.le_succ n))) D₀
    rw [carStageMap_succ hn] at h1
    exact h1
  have hq : ‖q‖ ≤ 1 :=
    ((carInclusion_isometry (n + 1)).norm_map_of_map_zero (map_zero _) Q).trans_le
      (norm_bitProjection_le _ _)
  have h1 : (cantorPureState x).val q = 1 :=
    (cantorPureState_apply x (n + 1) Q).trans
      ((bitProjection_apply_cantorIndex x n (x n)).trans (if_pos rfl))
  have h2 : (cantorPureState y).val (star d * q * d) = 0 := by
    have h3 : star d * q * d = carInclusion (n + 1) (star D * D * Q) := by
      rw [map_mul, map_mul, map_star, mul_assoc, mul_assoc]
      congr 1
      rw [← map_mul, ← map_mul]
      exact congrArg _ (bitProjection_mul n (x n) _)
    rw [h3]
    refine (cantorPureState_apply y (n + 1) (star D * D * Q)).trans
      ((Matrix.mul_diagonal _ (star D * D) _ _).trans ?_)
    rw [cantorIndex, Equiv.symm_apply_apply, if_neg, mul_zero]
    exact fun h4 => hxy (bitIndex_injective h4).symm
  have hcd : ‖c - d‖ ≤ δ := by rw [hd]; exact hD₀.le
  have hdn : ‖d‖ ≤ ‖c‖ + δ := by
    rw [show d = c - (c - d) by abel]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hcd)
  have h3 : (1 : ℝ) ≤ δ * ‖c‖ + (‖c‖ + δ) * δ := by
    have h4 : (1 : ℂ) = (cantorPureState y).val (star (c - d) * q * c + star d * q * (c - d)) := by
      have h5 : star (c - d) * q * c + star d * q * (c - d) = star c * q * c - star d * q * d := by
        rw [star_sub]
        simp only [sub_mul, mul_sub]
        abel
      rw [h5, map_sub, ← hc, h1, h2, sub_zero]
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ ≤ ‖star (c - d) * q * c + star d * q * (c - d)‖ := by
          rw [h4]
          exact norm_quasiState_apply_le _ (cantorPureState y).property.2.1 _
      _ ≤ ‖star (c - d) * q * c‖ + ‖star d * q * (c - d)‖ := norm_add_le _ _
      _ ≤ δ * 1 * ‖c‖ + (‖c‖ + δ) * 1 * δ := by
          refine add_le_add ?_ ?_
          · refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              ((norm_mul_le _ _).trans ?_) (norm_nonneg _))
            rw [norm_star]
            exact mul_le_mul hcd hq (norm_nonneg _) hδ.le
          · refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) hcd
              (norm_nonneg _) (by positivity))
            rw [norm_star]
            exact mul_le_mul hdn hq (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hδ2 : δ ≤ 1 / 2 := by
    have := norm_nonneg c
    nlinarith [mul_nonneg hδ.le (norm_nonneg c)]
  nlinarith [norm_nonneg c]

/-- Eventual equality reduces to the equivalence of the pure states of the CAR algebra. -/
theorem borelReduces_eventualEquality_car
    [MeasurableSpace (WeakDual ℂ CARAlgebra)] [BorelSpace (WeakDual ℂ CARAlgebra)] :
    BorelReduces beckerKechrisE0 (pureStateGNSEquivalent (A := CARAlgebra)) :=
  ⟨cantorPureState, continuous_cantorPureState.measurable, fun _ _ =>
    ⟨pureStateGNSEquivalent_of_eventuallyEqual, eventuallyEqual_of_pureStateGNSEquivalent⟩⟩

/-- **The CAR algebra isn't smooth**: the equivalence of its pure states is not Borel reducible to
equality on the Cantor space. -/
theorem not_borelReduces_car_eq
    [MeasurableSpace (WeakDual ℂ CARAlgebra)] [BorelSpace (WeakDual ℂ CARAlgebra)] :
    ¬ BorelReduces (pureStateGNSEquivalent (A := CARAlgebra)) (fun x y : Cantor => x = y) := by
  rintro ⟨g, hg, h⟩
  obtain ⟨f, hf, h'⟩ := borelReduces_eventualEquality_car
  exact not_quotientHasBorelClassifier_eventualEquality
    ⟨g ∘ f, hg.comp hf, fun x y => (h' x y).trans (h _ _)⟩

end Papers.DixmierSpectra260926319v2.Certificate
