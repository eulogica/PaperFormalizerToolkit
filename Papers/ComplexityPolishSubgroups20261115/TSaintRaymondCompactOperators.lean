module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SaintRaymondCompactBase
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Pointclasses
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceCofinalConvention
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

/-!
# Saint Raymond's operators are compact

The recursion of Théorème 21 of Saint Raymond, *Espaces à modèle séparable*,
constructs an injective operator `u_{α + 1}` for every countable ordinal `α`.
This file carries out the recursion and proves Lemma 13.8 of the paper: the
operators have norm at most one and are compact. Positive integers are shifted
to natural numbers, so that division by `n` becomes division by `n + 1`.
-/

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations

open Filter Function Set Topology
open scoped ZeroAtInfty

noncomputable section

/-- One stage of the recursion: a countable locally compact space `K` with a distinguished
point, and an operator from `C₀(K)` to the null families indexed by `K`. -/
structure RaymondStage where
  /-- The space `K_{α + 1}`. -/
  K : Type
  [topology : TopologicalSpace K]
  [hausdorff : T2Space K]
  [locallyCompact : LocallyCompactSpace K]
  [countable : Countable K]
  /-- The point `a_{α + 1}`. -/
  point : K
  /-- The operator `u_{α + 1}`. -/
  operator : C₀(K, ℝ) →L[ℝ] C₀(WithDiscreteTopology K, ℝ)
  norm_operator_le : ‖operator‖ ≤ 1

attribute [instance] RaymondStage.topology RaymondStage.hausdorff
  RaymondStage.locallyCompact RaymondStage.countable

/-- A coordinate of a null family is bounded by its norm. -/
theorem abs_apply_le_norm {J : Type*} [TopologicalSpace J] (f : C₀(J, ℝ)) (j : J) :
    |f j| ≤ ‖f‖ := f.toBCF.norm_coe_le_norm j

theorem norm_le_of_forall_abs_le {J : Type*} [TopologicalSpace J] (f : C₀(J, ℝ)) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ j, |f j| ≤ C) : ‖f‖ ≤ C := by
  change ‖f.toBCF‖ ≤ C
  exact (BoundedContinuousFunction.norm_le hC).mpr h

theorem RaymondStage.abs_operator_le (M : RaymondStage) (x : C₀(M.K, ℝ))
    (i : WithDiscreteTopology M.K) : |M.operator x i| ≤ ‖x‖ :=
  (abs_apply_le_norm _ i).trans ((M.operator.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) M.norm_operator_le))

/-- An operator into the null families on a discrete set, from coordinate formulas that are
additive, homogeneous and bounded by the norm, and whose large values are finite in number. -/
def operatorOfCoordinates {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace J] [DiscreteTopology J] (g : X → J → ℝ)
    (hAdd : ∀ x y j, g (x + y) j = g x j + g y j) (hSmul : ∀ (c : ℝ) x j, g (c • x) j = c * g x j)
    (hBound : ∀ x j, |g x j| ≤ ‖x‖) (hFinite : ∀ x (ε : ℝ), 0 < ε → {j | ε ≤ |g x j|}.Finite) :
    X →L[ℝ] C₀(J, ℝ) :=
  LinearMap.mkContinuous
    { toFun x :=
        { toFun := g x
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := by
            rw [cocompact_eq_cofinite, Metric.tendsto_nhds]
            intro ε hε
            refine eventually_cofinite.mpr ((hFinite x ε hε).subset fun j hj ↦ ?_)
            simpa [Real.dist_eq] using hj }
      map_add' x y := by
        ext j
        exact hAdd x y j
      map_smul' c x := by
        ext j
        exact hSmul c x j }
    1 (fun x ↦ by
      rw [one_mul]
      exact norm_le_of_forall_abs_le _ (norm_nonneg _) (hBound x))

section Coordinates

variable {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace J] [DiscreteTopology J] {g : X → J → ℝ}
  {hAdd : ∀ x y j, g (x + y) j = g x j + g y j} {hSmul : ∀ (c : ℝ) x j, g (c • x) j = c * g x j}
  {hBound : ∀ x j, |g x j| ≤ ‖x‖} {hFinite : ∀ x (ε : ℝ), 0 < ε → {j | ε ≤ |g x j|}.Finite}

@[simp] theorem operatorOfCoordinates_apply (x : X) (j : J) :
    operatorOfCoordinates g hAdd hSmul hBound hFinite x j = g x j := rfl

theorem norm_operatorOfCoordinates_le :
    ‖operatorOfCoordinates g hAdd hSmul hBound hFinite‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Coordinates

/-! ### The first stage -/

instance countableOnePointNat : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ))

/-- The coordinates of `u₁`: division by the index, and the value zero at infinity. -/
def firstCoordinates (x : C₀(OnePoint ℕ, ℝ)) (j : WithDiscreteTopology (OnePoint ℕ)) : ℝ :=
  j.ofTopology.elim 0 fun n : ℕ ↦ x (n : OnePoint ℕ) / ((n : ℝ) + 1)

theorem exists_nat_div_lt (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C / ((n : ℝ) + 1) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hp]
  have h : C < N * ε := (div_lt_iff₀ hε).mp hN
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- The first stage: the one-point compactification of the integers. -/
def firstStage : RaymondStage where
  K := OnePoint ℕ
  point := OnePoint.infty
  operator := operatorOfCoordinates firstCoordinates
    (by
      rintro x y ⟨j⟩
      induction j using OnePoint.rec with
      | infty => simp [firstCoordinates]
      | coe n => simp [firstCoordinates, add_div])
    (by
      rintro c x ⟨j⟩
      induction j using OnePoint.rec with
      | infty => simp [firstCoordinates]
      | coe n => simp [firstCoordinates, mul_div_assoc])
    (by
      rintro x ⟨j⟩
      induction j using OnePoint.rec with
      | infty => simp [firstCoordinates]
      | coe n =>
        have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        change |x (n : OnePoint ℕ) / ((n : ℝ) + 1)| ≤ ‖x‖
        rw [abs_div, abs_of_pos hp]
        exact (div_le_self (abs_nonneg _) (by simp)).trans (abs_apply_le_norm x _))
    (by
      intro x ε hε
      obtain ⟨N, hN⟩ := exists_nat_div_lt ‖x‖ hε
      refine (((Set.finite_lt_nat N).image
        fun n : ℕ ↦ WithTopology.toTopology ⊥ (n : OnePoint ℕ)).union
          (Set.finite_singleton (WithTopology.toTopology ⊥ OnePoint.infty))).subset ?_
      rintro ⟨j⟩ hj
      induction j using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe n =>
        refine Or.inl ⟨n, ?_, rfl⟩
        by_contra hn
        have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hj' : ε ≤ |x (n : OnePoint ℕ) / ((n : ℝ) + 1)| := hj
        rw [abs_div, abs_of_pos hp] at hj'
        exact absurd (hj'.trans (div_le_div_of_nonneg_right (abs_apply_le_norm x _) hp.le))
          (not_le.mpr (hN n (not_lt.mp hn))))
  norm_operator_le := norm_operatorOfCoordinates_le

/-! ### The recursive step -/

section Step

variable (M : ℕ → RaymondStage)

/-- The space of the next stage: the disjoint sum of the given blocks and of the
one-point compactification of the integers. -/
abbrev NextSpace : Type := (Σ n, (M n).K) ⊕ OnePoint ℕ

/-- The point of the next space given by the point `k` of the `n`-th block. -/
def blockPoint (n : ℕ) (k : (M n).K) : NextSpace M := Sum.inl ⟨n, k⟩

/-- The scalar coordinate with index `n` of the next space. -/
def scalarPoint (n : ℕ) : NextSpace M := Sum.inr (n : OnePoint ℕ)

/-- The new distinguished point, at infinity. -/
def infinityPoint : NextSpace M := Sum.inr OnePoint.infty

instance locallyCompactSpace_nextSpace : LocallyCompactSpace (NextSpace M) := by
  have hImage {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] {e : X → NextSpace M}
      (he : IsOpenEmbedding e) (p : X) : ∃ C : Set (NextSpace M), IsCompact C ∧ C ∈ 𝓝 (e p) := by
    obtain ⟨C, hC, hp⟩ := exists_compact_mem_nhds p
    exact ⟨e '' C, hC.image he.continuous, he.image_mem_nhds.mpr hp⟩
  have : WeaklyLocallyCompactSpace (NextSpace M) := by
    refine ⟨?_⟩
    rintro (⟨n, k⟩ | j)
    · exact hImage (IsOpenEmbedding.inl.comp IsOpenEmbedding.sigmaMk) k
    · exact hImage IsOpenEmbedding.inr j
  infer_instance

theorem isClosedEmbedding_blockPoint (n : ℕ) : IsClosedEmbedding (blockPoint M n) :=
  IsClosedEmbedding.inl.comp IsClosedEmbedding.sigmaMk

/-- The restriction of a function to the `n`-th block. -/
def restrictBlock (n : ℕ) : C₀(NextSpace M, ℝ) →L[ℝ] C₀((M n).K, ℝ) :=
  LinearMap.mkContinuous
    { toFun x :=
        { toFun k := x (blockPoint M n k)
          continuous_toFun := (map_continuous x).comp (isClosedEmbedding_blockPoint M n).continuous
          zero_at_infty' :=
            (zero_at_infty x).comp (isClosedEmbedding_blockPoint M n).tendsto_cocompact }
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 (fun x ↦ by
      rw [one_mul]
      exact norm_le_of_forall_abs_le _ (norm_nonneg _) fun k ↦ abs_apply_le_norm x _)

@[simp] theorem restrictBlock_apply (n : ℕ) (x : C₀(NextSpace M, ℝ)) (k : (M n).K) :
    restrictBlock M n x k = x (blockPoint M n k) := rfl

theorem norm_restrictBlock_apply_le (n : ℕ) (x : C₀(NextSpace M, ℝ)) :
    ‖restrictBlock M n x‖ ≤ ‖x‖ :=
  norm_le_of_forall_abs_le _ (norm_nonneg _) fun _ ↦ abs_apply_le_norm x _

/-- The values of the next operator at the points of the next space. -/
def nextValue (x : C₀(NextSpace M, ℝ)) : NextSpace M → ℝ
  | Sum.inl ⟨n, k⟩ =>
      (M n).operator (restrictBlock M n x) (WithTopology.toTopology ⊥ k) / ((n : ℝ) + 1)
  | Sum.inr j => j.elim 0 fun n : ℕ ↦
      1 / 2 * (x (scalarPoint M n) / ((n : ℝ) + 1) ^ 2 -
        x (blockPoint M n (M n).point) / ((n : ℝ) + 1))

/-- The coordinates of the next operator. -/
def nextCoordinates (x : C₀(NextSpace M, ℝ)) (j : WithDiscreteTopology (NextSpace M)) : ℝ :=
  nextValue M x j.ofTopology

theorem abs_nextCoordinates_block_le (x : C₀(NextSpace M, ℝ)) (n : ℕ) (k : (M n).K) :
    |nextCoordinates M x (WithTopology.toTopology ⊥ (blockPoint M n k))| ≤
      ‖x‖ / ((n : ℝ) + 1) := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  change |(M n).operator (restrictBlock M n x) (WithTopology.toTopology ⊥ k) / ((n : ℝ) + 1)| ≤ _
  rw [abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (((M n).abs_operator_le _ _).trans
    (norm_restrictBlock_apply_le M n x)) hp.le

theorem abs_nextCoordinates_scalar_le (x : C₀(NextSpace M, ℝ)) (n : ℕ) :
    |nextCoordinates M x (WithTopology.toTopology ⊥ (scalarPoint M n))| ≤
      ‖x‖ / ((n : ℝ) + 1) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  change |1 / 2 * (x (scalarPoint M n) / ((n : ℝ) + 1) ^ 2 -
    x (blockPoint M n (M n).point) / ((n : ℝ) + 1))| ≤ _
  have hR : |x (scalarPoint M n) / ((n : ℝ) + 1) ^ 2| ≤ ‖x‖ / ((n : ℝ) + 1) := by
    rw [abs_div, abs_of_pos (pow_pos hp 2)]
    exact (div_le_div_of_nonneg_right (abs_apply_le_norm x _) (pow_pos hp 2).le).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) hp (by nlinarith))
  have hS : |x (blockPoint M n (M n).point) / ((n : ℝ) + 1)| ≤ ‖x‖ / ((n : ℝ) + 1) := by
    rw [abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (abs_apply_le_norm x _) hp.le
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [abs_sub (x (scalarPoint M n) / ((n : ℝ) + 1) ^ 2)
    (x (blockPoint M n (M n).point) / ((n : ℝ) + 1))]

theorem forall_nextSpace {P : WithDiscreteTopology (NextSpace M) → Prop}
    (hBlock : ∀ n (k : (M n).K), P (WithTopology.toTopology ⊥ (blockPoint M n k)))
    (hScalar : ∀ n, P (WithTopology.toTopology ⊥ (scalarPoint M n)))
    (hInfinity : P (WithTopology.toTopology ⊥ (infinityPoint M))) (j) : P j := by
  obtain ⟨⟨n, k⟩ | j⟩ := j
  · exact hBlock n k
  · induction j using OnePoint.rec with
    | infty => exact hInfinity
    | coe n => exact hScalar n

theorem norm_div_succ_le (x : C₀(NextSpace M, ℝ)) (n : ℕ) : ‖x‖ / ((n : ℝ) + 1) ≤ ‖x‖ :=
  div_le_self (norm_nonneg _) (by simp)

/-- The next stage of the recursion, over a sequence of earlier stages. -/
def nextStage : RaymondStage where
  K := NextSpace M
  point := infinityPoint M
  operator := operatorOfCoordinates (nextCoordinates M)
    (fun x y ↦ forall_nextSpace M
      (fun n k ↦ by simp [nextCoordinates, nextValue, blockPoint, add_div])
      (fun n ↦ by simp [nextCoordinates, nextValue, scalarPoint]; ring)
      (by simp [nextCoordinates, nextValue, infinityPoint]))
    (fun c x ↦ forall_nextSpace M
      (fun n k ↦ by simp [nextCoordinates, nextValue, blockPoint, mul_div_assoc])
      (fun n ↦ by simp [nextCoordinates, nextValue, scalarPoint]; ring)
      (by simp [nextCoordinates, nextValue, infinityPoint]))
    (fun x ↦ forall_nextSpace M
      (fun n k ↦ (abs_nextCoordinates_block_le M x n k).trans (norm_div_succ_le M x n))
      (fun n ↦ (abs_nextCoordinates_scalar_le M x n).trans (norm_div_succ_le M x n))
      (by simp [nextCoordinates, nextValue, infinityPoint]))
    (by
      intro x ε hε
      obtain ⟨N, hN⟩ := exists_nat_div_lt ‖x‖ hε
      have hBlocks (n : ℕ) : {i | ε ≤ |(M n).operator (restrictBlock M n x) i|}.Finite := by
        have h := zero_at_infty ((M n).operator (restrictBlock M n x))
        rw [cocompact_eq_cofinite, Metric.tendsto_nhds] at h
        refine (eventually_cofinite.mp (h ε hε)).subset fun i hi ↦ ?_
        simpa [Real.dist_eq] using hi
      have hUnion : (⋃ n ∈ Set.Iio N, (fun i : WithDiscreteTopology (M n).K ↦
          WithTopology.toTopology ⊥ (blockPoint M n i.ofTopology)) ''
            {i | ε ≤ |(M n).operator (restrictBlock M n x) i|}).Finite :=
        (Set.finite_Iio N).biUnion fun n _ ↦ (hBlocks n).image _
      refine ((hUnion.union ((Set.finite_Iio N).image
        fun n ↦ WithTopology.toTopology ⊥ (scalarPoint M n))).union
          (Set.finite_singleton (WithTopology.toTopology ⊥ (infinityPoint M)))).subset ?_
      refine forall_nextSpace M (fun n k hj ↦ ?_) (fun n hj ↦ ?_) (fun _ ↦ Or.inr rfl)
      · have hn : n < N := by
          by_contra hn
          exact absurd (le_trans hj (abs_nextCoordinates_block_le M x n k))
            (not_le.mpr (hN n (not_lt.mp hn)))
        refine Or.inl (Or.inl (mem_biUnion (show n ∈ Set.Iio N from hn)
          ⟨WithTopology.toTopology ⊥ k, ?_, rfl⟩))
        have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hj' : ε ≤ |(M n).operator (restrictBlock M n x) (WithTopology.toTopology ⊥ k) /
          ((n : ℝ) + 1)| := hj
        rw [abs_div, abs_of_pos hp] at hj'
        exact hj'.trans (div_le_self (abs_nonneg _) (by simp))
      · refine Or.inl (Or.inr ⟨n, ?_, rfl⟩)
        by_contra hn
        exact absurd (le_trans hj (abs_nextCoordinates_scalar_le M x n))
          (not_le.mpr (hN n (not_lt.mp hn))))
  norm_operator_le := norm_operatorOfCoordinates_le

/-- On the `n`-th block the next operator is the earlier one, divided by the index. -/
theorem nextStage_block (x : C₀(NextSpace M, ℝ)) (n : ℕ) (k : (M n).K) :
    (nextStage M).operator x (WithTopology.toTopology ⊥ (blockPoint M n k)) =
      (M n).operator (restrictBlock M n x) (WithTopology.toTopology ⊥ k) / ((n : ℝ) + 1) := rfl

/-- The scalar coordinates of the next operator. -/
theorem nextStage_scalar (x : C₀(NextSpace M, ℝ)) (n : ℕ) :
    (nextStage M).operator x (WithTopology.toTopology ⊥ (scalarPoint M n)) =
      1 / 2 * (x (scalarPoint M n) / ((n : ℝ) + 1) ^ 2 -
        x (blockPoint M n (M n).point) / ((n : ℝ) + 1)) := rfl

theorem nextStage_infinity (x : C₀(NextSpace M, ℝ)) :
    (nextStage M).operator x (WithTopology.toTopology ⊥ (nextStage M).point) = 0 := rfl

end Step

theorem firstStage_apply (x : C₀(OnePoint ℕ, ℝ)) (n : ℕ) :
    firstStage.operator x (WithTopology.toTopology ⊥ (n : OnePoint ℕ)) =
      x (n : OnePoint ℕ) / ((n : ℝ) + 1) := rfl

theorem firstStage_infinity (x : C₀(OnePoint ℕ, ℝ)) :
    firstStage.operator x (WithTopology.toTopology ⊥ firstStage.point) = 0 := rfl

/-! ### Injectivity and compactness -/

/-- A continuous function on the one-point compactification that vanishes on the integers
vanishes at infinity. -/
theorem eq_zero_at_infty_of_nat {f : OnePoint ℕ → ℝ} (hf : Continuous f)
    (h : ∀ n : ℕ, f (n : OnePoint ℕ) = 0) : f OnePoint.infty = 0 := by
  have hDense : DenseRange ((↑) : ℕ → OnePoint ℕ) := OnePoint.denseRange_coe
  have hEq := hDense.equalizer hf (continuous_const (y := (0 : ℝ))) (funext h)
  exact congrFun hEq _

theorem injective_firstStage : Injective firstStage.operator := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have hNat (n : ℕ) : x (n : OnePoint ℕ) = 0 := by
    have h : x (n : OnePoint ℕ) / ((n : ℝ) + 1) = 0 :=
      DFunLike.congr_fun hx (WithTopology.toTopology ⊥ (n : OnePoint ℕ))
    exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
  ext j
  induction j using OnePoint.rec with
  | infty => exact eq_zero_at_infty_of_nat (map_continuous x) hNat
  | coe n => exact hNat n

theorem injective_nextStage {M : ℕ → RaymondStage} (hM : ∀ n, Injective (M n).operator) :
    Injective (nextStage M).operator := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have hBlock (n : ℕ) : restrictBlock M n x = 0 := by
    refine (injective_iff_map_eq_zero _).mp (hM n) _ ?_
    ext ⟨k⟩
    have h : (M n).operator (restrictBlock M n x) (WithTopology.toTopology ⊥ k) /
        ((n : ℝ) + 1) = 0 :=
      DFunLike.congr_fun hx (WithTopology.toTopology ⊥ (blockPoint M n k))
    exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
  have hBlockPoint (n : ℕ) (k : (M n).K) : x (blockPoint M n k) = 0 :=
    DFunLike.congr_fun (hBlock n) k
  have hScalar (n : ℕ) : x (scalarPoint M n) = 0 := by
    have h : 1 / 2 * (x (scalarPoint M n) / ((n : ℝ) + 1) ^ 2 -
        x (blockPoint M n (M n).point) / ((n : ℝ) + 1)) = 0 :=
      DFunLike.congr_fun hx (WithTopology.toTopology ⊥ (scalarPoint M n))
    rw [hBlockPoint, zero_div, sub_zero] at h
    have h' := (mul_eq_zero.mp h).resolve_left (by norm_num)
    exact (div_eq_zero_iff.mp h').resolve_right (by positivity)
  ext p
  obtain ⟨n, k⟩ | j := p
  · exact hBlockPoint n k
  · induction j using OnePoint.rec with
    | infty =>
      exact eq_zero_at_infty_of_nat (f := fun j ↦ x (Sum.inr j))
        ((map_continuous x).comp continuous_inr) hScalar
    | coe n => exact hScalar n

theorem compact_firstStage : IsCompactOperator firstStage.operator := by
  let q : ℕ ↪ WithDiscreteTopology firstStage.K :=
    ⟨fun n ↦ WithTopology.toTopology ⊥ (n : OnePoint ℕ), fun m n h ↦
      OnePoint.coe_injective (congrArg WithTopology.ofTopology h)⟩
  refine compact_of_scalarBaseFormulas q (WithTopology.toTopology ⊥ firstStage.point) ?_ ?_
    firstStage.operator firstStage_infinity ?_
  · rintro ⟨n, hn⟩
    exact OnePoint.coe_ne_infty n (congrArg WithTopology.ofTopology hn)
  · rintro ⟨j⟩
    induction j using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe n => exact Or.inr ⟨n, rfl⟩
  · intro x n
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    change |x (n : OnePoint ℕ) / ((n : ℝ) + 1)| ≤ _
    rw [abs_div, abs_of_pos hp, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((abs_apply_le_norm x _).trans ?_) hp.le
    linarith [norm_nonneg x]

/-- The discrete coordinates of the next space, sorted into blocks and scalar coordinates. -/
def nextIndex (M : ℕ → RaymondStage) :
    NextSpace M → RecursiveCoordinates fun n ↦ WithDiscreteTopology (M n).K
  | Sum.inl ⟨n, k⟩ => Sum.inl ⟨n, WithTopology.toTopology ⊥ k⟩
  | Sum.inr j => Sum.inr (j.elim (Sum.inr PUnit.unit) Sum.inl)

/-- The points of the next space are its block points, its scalar points and infinity. -/
def nextCoordinatesEquiv (M : ℕ → RaymondStage) :
    WithDiscreteTopology (nextStage M).K ≃
      RecursiveCoordinates fun n ↦ WithDiscreteTopology (M n).K where
  toFun j := nextIndex M j.ofTopology
  invFun
    | Sum.inl ⟨n, k⟩ => WithTopology.toTopology ⊥ (blockPoint M n k.ofTopology)
    | Sum.inr (Sum.inl n) => WithTopology.toTopology ⊥ (scalarPoint M n)
    | Sum.inr (Sum.inr _) => WithTopology.toTopology ⊥ (infinityPoint M)
  left_inv := forall_nextSpace M (fun _ _ ↦ rfl) (fun _ ↦ rfl) rfl
  right_inv := by
    rintro (⟨n, k⟩ | n | ⟨⟩) <;> rfl

theorem compact_nextStage {M : ℕ → RaymondStage} (hM : ∀ n, IsCompactOperator (M n).operator) :
    IsCompactOperator (nextStage M).operator := by
  let e := nextCoordinatesEquiv M
  let A (n : ℕ) := (((n : ℝ) + 1)⁻¹) • ((M n).operator.comp (restrictBlock M n))
  let p (n : ℕ) : WithDiscreteTopology (nextStage M).K :=
    WithTopology.toTopology ⊥ (scalarPoint M n)
  let s (n : ℕ) := (coordinateEval (p n)).comp (nextStage M).operator
  refine (isCompactOperator_relabelCoordinates_iff e (nextStage M).operator).mp ?_
  have hWeak (n : ℕ) (x : C₀(NextSpace M, ℝ)) :
      ‖x‖ / ((n : ℝ) + 1) ≤ 2 / ((n : ℝ) + 1) * ‖x‖ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [norm_nonneg x]) (by positivity)
  have hA (n : ℕ) (x : C₀(NextSpace M, ℝ)) (i : WithDiscreteTopology (M n).K) :
      A n x i = (nextStage M).operator x (e.symm (blockCoordinate n i)) := by
    change ((n : ℝ) + 1)⁻¹ * (M n).operator (restrictBlock M n x) i = _
    exact (div_eq_inv_mul _ _).symm
  refine compact_of_recursiveCoordinateFormulas A s _ (fun n ↦ ?_) (fun x n i ↦ ?_)
    (fun x n ↦ ?_) (fun x ↦ ?_) (fun n x i ↦ ?_) (fun n x ↦ ?_)
  · exact ((hM n).comp_clm (restrictBlock M n)).smul (((n : ℝ) + 1)⁻¹)
  · change insertCoordinatesCLM e.toEmbedding ((nextStage M).operator x) (blockCoordinate n i) = _
    rw [insertCoordinatesCLM_apply_equiv, hA]
  · change insertCoordinatesCLM e.toEmbedding ((nextStage M).operator x) (scalarCoordinate n) = _
    rw [insertCoordinatesCLM_apply_equiv]
    rfl
  · change insertCoordinatesCLM e.toEmbedding ((nextStage M).operator x) infinityCoordinate = 0
    rw [insertCoordinatesCLM_apply_equiv]
    rfl
  · rw [hA]
    exact (abs_nextCoordinates_block_le M x n i.ofTopology).trans (hWeak n x)
  · exact (abs_nextCoordinates_scalar_le M x n).trans (hWeak n x)

/-! ### The recursion over the countable ordinals -/

/-- The sequences used in the recursion: the constant sequence with value `β` at `β + 1`, and
a strictly increasing cofinal sequence at each limit ordinal. -/
structure FundamentalSequences where
  index : CountableOrdinal → ℕ → CountableOrdinal
  index_succ : ∀ β n, index β.succ n = β
  strictMono_index : ∀ a : CountableOrdinal, Order.IsSuccLimit a.val → StrictMono (index a)
  index_lt : ∀ a : CountableOrdinal, Order.IsSuccLimit a.val → ∀ n, index a n < a
  exists_le_index : ∀ a : CountableOrdinal, Order.IsSuccLimit a.val →
    ∀ β < a, ∃ n, β ≤ index a n

theorem nonempty_fundamentalSequences : Nonempty FundamentalSequences := by
  classical
  have hSucc {b b' : CountableOrdinal} (h : b.succ = b'.succ) : b = b' :=
    Subtype.ext (Order.succ_injective (congrArg Subtype.val h))
  have hLimit {a : CountableOrdinal} (ha : Order.IsSuccLimit a.val) :
      ¬ ∃ b : CountableOrdinal, b.succ = a := by
    rintro ⟨b, rfl⟩
    exact ha.2 b.val (Order.covBy_add_one b.val)
  let f (a : CountableOrdinal) : ℕ → CountableOrdinal :=
    if h : ∃ b : CountableOrdinal, b.succ = a then fun _ ↦ h.choose
    else if hL : Order.IsSuccLimit a.val then (SequenceGroups.exists_limit_sequence a hL).choose
    else fun _ ↦ CountableOrdinal.zero
  have hf {a : CountableOrdinal} (ha : Order.IsSuccLimit a.val) :
      f a = (SequenceGroups.exists_limit_sequence a ha).choose := by
    simp only [f, dif_neg (hLimit ha), dif_pos ha]
  have hSpec {a : CountableOrdinal} (ha : Order.IsSuccLimit a.val) :=
    (SequenceGroups.exists_limit_sequence a ha).choose_spec
  refine ⟨⟨f, fun b n ↦ ?_, fun a ha ↦ ?_, fun a ha n ↦ ?_, fun a ha b hb ↦ ?_⟩⟩
  · have h : ∃ b' : CountableOrdinal, b'.succ = b.succ := ⟨b, rfl⟩
    simp only [f, dif_pos h]
    exact hSucc h.choose_spec
  · rw [hf ha]
    exact (hSpec ha).1
  · rw [hf ha]
    exact (hSpec ha).2.1 n
  · rw [hf ha]
    exact (hSpec ha).2.2 b.val hb

/-- The stage with index `a`: the space `K_{a + 1}`, the point `a_{a + 1}` and the operator
`u_{a + 1}` of Saint Raymond's recursion. -/
def raymondStage (c : FundamentalSequences) (a : CountableOrdinal) : RaymondStage :=
  if a = CountableOrdinal.zero then firstStage
  else nextStage fun n ↦ if _h : c.index a n < a then raymondStage c (c.index a n) else firstStage
termination_by wellFounded_lt.wrap a
decreasing_by exact _h

theorem raymondStage_zero (c : FundamentalSequences) :
    raymondStage c CountableOrdinal.zero = firstStage := by
  rw [raymondStage, if_pos rfl]

theorem raymondStage_succ (c : FundamentalSequences) (b : CountableOrdinal) :
    raymondStage c b.succ = nextStage fun _ ↦ raymondStage c b := by
  have hLt : b < b.succ := by
    change b.val < b.val + 1
    exact lt_add_one _
  have hNe : b.succ ≠ CountableOrdinal.zero := by
    intro h
    rw [h] at hLt
    exact absurd hLt (not_lt.mpr (show (0 : Ordinal) ≤ b.val from zero_le))
  rw [raymondStage, if_neg hNe]
  congr 1
  funext n
  rw [dif_pos (by rw [c.index_succ]; exact hLt), c.index_succ]

theorem raymondStage_limit (c : FundamentalSequences) (a : CountableOrdinal)
    (ha : Order.IsSuccLimit a.val) :
    raymondStage c a = nextStage fun n ↦ raymondStage c (c.index a n) := by
  have hNe : a ≠ CountableOrdinal.zero := by
    rintro rfl
    exact ha.1 isMin_bot
  rw [raymondStage, if_neg hNe]
  congr 1
  funext n
  rw [dif_pos (c.index_lt a ha n)]

/-- A property of the first stage that passes from earlier stages to the next one holds at
every stage. -/
theorem raymondStage_induction (c : FundamentalSequences) {P : RaymondStage → Prop}
    (hFirst : P firstStage) (hNext : ∀ M : ℕ → RaymondStage, (∀ n, P (M n)) → P (nextStage M))
    (a : CountableOrdinal) : P (raymondStage c a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases h : a = CountableOrdinal.zero
    · rw [raymondStage, if_pos h]
      exact hFirst
    · rw [raymondStage, if_neg h]
      refine hNext _ fun n ↦ ?_
      by_cases hn : c.index a n < a
      · rw [dif_pos hn]
        exact ih _ hn
      · rw [dif_neg hn]
        exact hFirst

-- @node: lem:lim-lem-sr-compact
/-- **Lemma 13.8.** For every countable ordinal `a`, the injective operator `u_{a + 1}` of
Saint Raymond's Théorème 21 has norm at most one and is compact. -/
theorem lim_lem_SR_compact (c : FundamentalSequences) (a : CountableOrdinal) :
    Injective (raymondStage c a).operator ∧ ‖(raymondStage c a).operator‖ ≤ 1 ∧
      IsCompactOperator (raymondStage c a).operator :=
  ⟨raymondStage_induction c (P := fun M ↦ Injective M.operator) injective_firstStage
      (fun _ ↦ injective_nextStage) a,
    (raymondStage c a).norm_operator_le,
    raymondStage_induction c (P := fun M ↦ IsCompactOperator M.operator) compact_firstStage
      (fun _ ↦ compact_nextStage) a⟩

end

end Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations
