module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Gram–Schmidt in scalar coordinates

The rows are expressed through the Gram matrix of the input sequence. This
keeps the coefficients in a fixed measurable space even when the Hilbert
spaces realizing the Gram matrix vary with the parameter. A zero residual
contributes zero to every later projection.
-/

@[expose] public section

open scoped BigOperators
open InnerProductSpace

namespace Papers.DixmierSpectra260926319v2.Certificate

/-- Pair finitely truncated rows against a matrix of inner products. -/
def gramRowPair (K : ℕ → ℕ → ℂ) (m n : ℕ) (c d : ℕ → ℂ) : ℂ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, star (c i) * (d j * K i j)

/-- The original coordinate at position `n`. -/
def gramCoordinateRow (n : ℕ) : ℕ → ℂ := fun k => if k = n then 1 else 0

/-- The triangular coefficient row of the unnormalized residual at position
`n`. A zero squared norm gives projection scalar zero. -/
noncomputable def gramSchmidtRow (K : ℕ → ℕ → ℂ) (n : ℕ) : ℕ → ℂ :=
  gramCoordinateRow n - ∑ i : Fin n,
    (gramRowPair K (i.val + 1) (n + 1) (gramSchmidtRow K i.val) (gramCoordinateRow n) /
      gramRowPair K (i.val + 1) (i.val + 1) (gramSchmidtRow K i.val)
        (gramSchmidtRow K i.val)) • gramSchmidtRow K i.val
termination_by n
decreasing_by all_goals exact i.isLt

/-- Rows use only the coordinates through their own index. -/
theorem gramSchmidtRow_eq_zero_of_lt (K : ℕ → ℕ → ℂ) (n k : ℕ) (h : n < k) :
    gramSchmidtRow K n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rw [gramSchmidtRow]
    simp only [Pi.sub_apply, gramCoordinateRow, if_neg (ne_of_gt h), Finset.sum_apply]
    rw [Finset.sum_eq_zero]
    · exact sub_zero 0
    · intro i _
      simp only [Pi.smul_apply, ih i.val i.isLt k (i.isLt.trans h), smul_zero]

/-- The finite pairing is Borel whenever its matrix entries and rows are Borel. -/
theorem measurable_gramRowPair {X : Type*} [MeasurableSpace X]
    {K : X → ℕ → ℕ → ℂ} {c d : X → ℕ → ℂ}
    (hK : ∀ i j, Measurable (fun x => K x i j))
    (hc : ∀ i, Measurable (fun x => c x i))
    (hd : ∀ i, Measurable (fun x => d x i)) (m n : ℕ) :
    Measurable (fun x => gramRowPair (K x) m n (c x) (d x)) := by
  unfold gramRowPair
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro j _
  exact ((continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp (hc i)).mul
    ((hd j).mul (hK i j))

set_option maxHeartbeats 1000000 in
/-- Every residual coefficient is Borel in the matrix parameter. -/
theorem measurable_gramSchmidtRow {X : Type*} [MeasurableSpace X]
    {K : X → ℕ → ℕ → ℂ} (hK : ∀ i j, Measurable (fun x => K x i j)) (n k : ℕ) :
    Measurable (fun x => gramSchmidtRow (K x) n k) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    let row (i : Fin n) (x : X) : ℕ → ℂ := gramSchmidtRow (K x) i.val
    let project (i : Fin n) (x : X) : ℂ :=
      gramRowPair (K x) (i.val + 1) (n + 1) (row i x) (gramCoordinateRow n) /
        gramRowPair (K x) (i.val + 1) (i.val + 1) (row i x) (row i x)
    have hRowCoord (i : Fin n) (j : ℕ) : Measurable (fun x => row i x j) :=
      ih i.val i.isLt j
    have hProject (i : Fin n) : Measurable (project i) := by
      have hTop : Measurable (fun x =>
          gramRowPair (K x) (i.val + 1) (n + 1) (row i x) (gramCoordinateRow n)) :=
        measurable_gramRowPair (K := K) (c := row i) (d := fun _ => gramCoordinateRow n)
          hK (hRowCoord i) (fun _ => measurable_const) (i.val + 1) (n + 1)
      have hBottom : Measurable (fun x =>
          gramRowPair (K x) (i.val + 1) (i.val + 1) (row i x) (row i x)) :=
        measurable_gramRowPair (K := K) (c := row i) (d := row i)
          hK (hRowCoord i) (hRowCoord i) (i.val + 1) (i.val + 1)
      exact hTop.div hBottom
    have hRow : (fun x => gramSchmidtRow (K x) n k) =
        (fun x => gramCoordinateRow n k - ∑ i : Fin n, project i x * row i x k) := by
      funext x
      rw [gramSchmidtRow]
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, project, row]
    rw [hRow]
    exact measurable_const.sub
      (Finset.measurable_fun_sum Finset.univ fun i _ => (hProject i).mul (hRowCoord i k))

/-- The diagonal pairing that tests whether a residual is nonzero. -/
noncomputable def gramSchmidtRowNormSq (K : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  gramRowPair K (n + 1) (n + 1) (gramSchmidtRow K n) (gramSchmidtRow K n)

/-- At each index the diagonal Gram entry of the residual is Borel. -/
theorem measurable_gramSchmidtRowNormSq {X : Type*} [MeasurableSpace X]
    {K : X → ℕ → ℕ → ℂ} (hK : ∀ i j, Measurable (fun x => K x i j)) (n : ℕ) :
    Measurable (fun x => gramSchmidtRowNormSq (K x) n) :=
  measurable_gramRowPair hK (measurable_gramSchmidtRow hK n)
    (measurable_gramSchmidtRow hK n) _ _

/-- Normalize a Gram row by the norm read from its diagonal pairing. The
zero row stays zero under the same formula. -/
noncomputable def gramSchmidtNormalizedRow (K : ℕ → ℕ → ℂ) (n : ℕ) : ℕ → ℂ :=
  ((Real.sqrt (gramSchmidtRowNormSq K n).re : ℂ)⁻¹) • gramSchmidtRow K n

/-- Normalization preserves Borel measurability of every scalar coordinate. -/
theorem measurable_gramSchmidtNormalizedRow {X : Type*} [MeasurableSpace X]
    {K : X → ℕ → ℕ → ℂ} (hK : ∀ i j, Measurable (fun x => K x i j)) (n k : ℕ) :
    Measurable (fun x => gramSchmidtNormalizedRow (K x) n k) := by
  have hReal : Measurable (fun x => (gramSchmidtRowNormSq (K x) n).re) :=
    Complex.continuous_re.measurable.comp (measurable_gramSchmidtRowNormSq hK n)
  have hScale : Measurable (fun x => (Real.sqrt (gramSchmidtRowNormSq (K x) n).re : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hReal)).inv
  exact hScale.mul (measurable_gramSchmidtRow hK n k)

section Realization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Evaluate a finite row as a linear combination of the original vectors. -/
noncomputable def gramRowEval (v : ℕ → H) (m : ℕ) : (ℕ → ℂ) →ₗ[ℂ] H where
  toFun c := ∑ k ∈ Finset.range m, c k • v k
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z c := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Evaluate using the stated finite cutoff. -/
theorem gramRowEval_apply (v : ℕ → H) (m : ℕ) (c : ℕ → ℂ) :
    gramRowEval v m c = ∑ k ∈ Finset.range m, c k • v k := rfl

/-- The original coordinate row evaluates to the original vector. -/
theorem gramRowEval_coordinate (v : ℕ → H) (n : ℕ) :
    gramRowEval v (n + 1) (gramCoordinateRow n) = v n := by
  rw [gramRowEval_apply, Finset.sum_eq_single n]
  · simp [gramCoordinateRow]
  · intro k _ hkn
    simp [gramCoordinateRow, hkn]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-- Extending the sum across zero coefficients does not change its value. -/
theorem gramRowEval_eq_of_tail_zero (v : ℕ → H) (c : ℕ → ℂ) {m n : ℕ}
    (hmn : m ≤ n) (hzero : ∀ k, m ≤ k → c k = 0) :
    gramRowEval v m c = gramRowEval v n c := by
  simp only [gramRowEval_apply]
  refine Finset.sum_subset (Finset.range_subset_range.mpr hmn) ?_
  intro k _ hk
  have hmk : m ≤ k := Nat.le_of_not_gt (fun hh => hk (Finset.mem_range.mpr hh))
  simp only [hzero k hmk, zero_smul]

/-- The corresponding matrix pairing is the Hilbert-space inner product of
the two evaluated rows. -/
theorem gramRowPair_eq_inner (v w : ℕ → H) {K : ℕ → ℕ → ℂ}
    (hK : ∀ i j, K i j = inner ℂ (v i) (w j)) (m n : ℕ) (c d : ℕ → ℂ) :
    gramRowPair K m n c d = inner ℂ (gramRowEval v m c) (gramRowEval w n d) := by
  simp only [gramRowPair, gramRowEval_apply, hK, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact mul_left_comm (star (c i)) (d j) (inner ℂ (v i) (w j))

/-- Evaluating the triangular row gives exactly Mathlib's unnormalized
Gram–Schmidt residual. In particular this also matches the zero rows. -/
theorem gramRowEval_gramSchmidtRow (v : ℕ → H) {K : ℕ → ℕ → ℂ}
    (hK : ∀ i j, K i j = inner ℂ (v i) (v j)) (n : ℕ) :
    gramRowEval v (n + 1) (gramSchmidtRow K n) = gramSchmidt ℂ v n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hCutoff (i : Fin n) :
        gramRowEval v (n + 1) (gramSchmidtRow K i.val) = gramSchmidt ℂ v i.val := by
      rw [← gramRowEval_eq_of_tail_zero v (gramSchmidtRow K i.val)
        (Nat.succ_le_succ i.isLt.le)
        (fun k hk => gramSchmidtRow_eq_zero_of_lt K i.val k hk)]
      exact ih i.val i.isLt
    have hStep : gramSchmidt ℂ v n = v n - ∑ i : Fin n,
        (inner ℂ (gramSchmidt ℂ v i.val) (v n) / (‖gramSchmidt ℂ v i.val‖ : ℂ) ^ 2) •
          gramSchmidt ℂ v i.val := by
      apply eq_sub_of_add_eq
      let term (i : ℕ) :=
        (inner ℂ (gramSchmidt ℂ v i) (v n) / (‖gramSchmidt ℂ v i‖ : ℂ) ^ 2) •
          gramSchmidt ℂ v i
      change gramSchmidt ℂ v n + (∑ i : Fin n, term i.val) = v n
      rw [Fin.sum_univ_eq_sum_range term, ← Nat.Iio_eq_range]
      exact (gramSchmidt_def'' ℂ v n).symm
    rw [gramSchmidtRow, map_sub, map_sum, gramRowEval_coordinate, hStep]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, hCutoff,
      gramRowPair_eq_inner v v hK, gramRowPair_eq_inner v v hK, gramRowEval_coordinate,
      ih i.val i.isLt, inner_self_eq_norm_sq_to_K] <;> rfl

/-- The diagonal coordinate test is the squared norm of the actual residual. -/
theorem gramSchmidtRowNormSq_eq_norm_sq (v : ℕ → H) {K : ℕ → ℕ → ℂ}
    (hK : ∀ i j, K i j = inner ℂ (v i) (v j)) (n : ℕ) :
    gramSchmidtRowNormSq K n = (‖gramSchmidt ℂ v n‖ : ℂ) ^ 2 := by
  rw [gramSchmidtRowNormSq, gramRowPair_eq_inner v v hK, gramRowEval_gramSchmidtRow v hK,
    inner_self_eq_norm_sq_to_K] <;> rfl

/-- Evaluating normalized coefficients gives the normalized Mathlib residual. -/
theorem gramRowEval_gramSchmidtNormalizedRow (v : ℕ → H) {K : ℕ → ℕ → ℂ}
    (hK : ∀ i j, K i j = inner ℂ (v i) (v j)) (n : ℕ) :
    gramRowEval v (n + 1) (gramSchmidtNormalizedRow K n) = gramSchmidtNormed ℂ v n := by
  have hReal : (gramSchmidtRowNormSq K n).re = ‖gramSchmidt ℂ v n‖ ^ 2 := by
    rw [gramSchmidtRowNormSq_eq_norm_sq v hK, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [gramSchmidtNormalizedRow, map_smul, gramRowEval_gramSchmidtRow v hK,
    gramSchmidtNormed, hReal, Real.sqrt_sq (norm_nonneg _)] <;> rfl

end Realization

end Papers.DixmierSpectra260926319v2.Certificate
