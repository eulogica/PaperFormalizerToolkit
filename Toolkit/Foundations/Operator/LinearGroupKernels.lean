module

public import Toolkit.Foundations.Operator.LocalKernels
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Kernels of positive type on discrete linear groups

The invertible real matrices have local kernels of positive type. By the Gram–Schmidt process, each
invertible matrix is the product of an upper triangular matrix with positive diagonal and an
orthogonal matrix, and the entries of the latter are bounded. The group of these triangular matrices
is reduced to the trivial group by the logarithms of the diagonal entries and then by the entries of
the successive diagonals, which are homomorphisms to ℝ. So the groups SL(n, ℤ) have finite kernels.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator

open Matrix

variable {n : ℕ}

local notation "GLn" => GL (Fin n) ℝ

/-- [The size of an invertible matrix](goal): the sum of the absolute values of the entries of the
matrix and of its inverse. -/
noncomputable def matrixSize (g : GLn) : ℝ := ∑ i, ∑ j, (|g.val i j| + |(g⁻¹).val i j|)

lemma add_abs_le_matrixSize (g : GLn) (i j : Fin n) :
    |g.val i j| + |(g⁻¹).val i j| ≤ matrixSize g := by
  have h1 (i : Fin n) : 0 ≤ ∑ j, (|g.val i j| + |(g⁻¹).val i j|) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  exact (Finset.single_le_sum (f := fun j ↦ |g.val i j| + |(g⁻¹).val i j|)
    (fun _ _ ↦ by positivity) (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun i ↦ ∑ j, (|g.val i j| + |(g⁻¹).val i j|)) (fun i _ ↦ h1 i) (Finset.mem_univ i))

lemma abs_le_matrixSize (g : GLn) (i j : Fin n) : |g.val i j| ≤ matrixSize g := by
  linarith [add_abs_le_matrixSize g i j, abs_nonneg ((g⁻¹).val i j)]

lemma abs_inv_le_matrixSize (g : GLn) (i j : Fin n) : |(g⁻¹).val i j| ≤ matrixSize g := by
  linarith [add_abs_le_matrixSize g i j, abs_nonneg (g.val i j)]

lemma matrixSize_nonneg (g : GLn) : 0 ≤ matrixSize g :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

lemma matrixSize_le {g : GLn} {a : ℝ} (h : ∀ i j, |g.val i j| ≤ a)
    (h' : ∀ i j, |(g⁻¹).val i j| ≤ a) :
    matrixSize g ≤ n * (n * (a + a)) := by
  calc matrixSize g ≤ ∑ _i : Fin n, ∑ _j : Fin n, (a + a) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ add_le_add (h i j) (h' i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma abs_mul_apply_le {M N : Matrix (Fin n) (Fin n) ℝ} {r s : ℝ} (hr : 0 ≤ r)
    (hM : ∀ i j, |M i j| ≤ r) (hN : ∀ i j, |N i j| ≤ s) (i j : Fin n) :
    |(M * N) i j| ≤ n * (r * s) := by
  rw [Matrix.mul_apply]
  calc |∑ k, M i k * N k j| ≤ ∑ k, |M i k * N k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, r * s := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hM _ _) (hN _ _) (abs_nonneg _) hr
    _ = _ := by simp

/-- [Products of matrices of bounded size have bounded size](goal). -/
lemma exists_matrixSize_mul_le (r s : ℝ) : ∃ u : ℝ, ∀ g h : GLn, matrixSize g ≤ r →
    matrixSize h ≤ s → matrixSize (g * h) ≤ u := by
  refine ⟨n * (n * (n * (r * s) + n * (r * s))), fun g h hg hh ↦ ?_⟩
  have hr := (matrixSize_nonneg g).trans hg
  have hs := (matrixSize_nonneg h).trans hh
  refine matrixSize_le (fun i j ↦ ?_) fun i j ↦ ?_
  · exact abs_mul_apply_le hr (fun i j ↦ (abs_le_matrixSize g i j).trans hg)
      (fun i j ↦ (abs_le_matrixSize h i j).trans hh) i j
  · rw [_root_.mul_inv_rev, mul_comm r s]
    exact abs_mul_apply_le hs (fun i j ↦ (abs_inv_le_matrixSize h i j).trans hh)
      (fun i j ↦ (abs_inv_le_matrixSize g i j).trans hg) i j

section Triangular

/-- [The upper triangular matrices with positive diagonal](goal). -/
def upperPositive (n : ℕ) : Set (GL (Fin n) ℝ) :=
  {g | (∀ i j, j < i → g.val i j = 0) ∧ ∀ i, 0 < g.val i i}

/-- [The matrices whose entries at (i, j) with j < i + d are those of the identity](goal). -/
def upperUnipotent (n d : ℕ) : Set (GL (Fin n) ℝ) :=
  {g | ∀ i j : Fin n, (j : ℕ) < i + d → g.val i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j}

lemma upperTriangular_inv {g : GLn} (h : ∀ i j, j < i → g.val i j = 0) (i j : Fin n)
    (hij : j < i) : (g⁻¹).val i j = 0 := by
  let _ : Invertible g.val := g.invertible
  have h1 : BlockTriangular g.val id := fun i j hij ↦ h i j hij
  have h2 := blockTriangular_inv_of_blockTriangular h1 hij
  rwa [← Matrix.coe_units_inv] at h2

lemma mul_apply_diag {M N : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, j < i → M i j = 0)
    (hN : ∀ i j, j < i → N i j = 0) (i : Fin n) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk ↦ ?_
  rcases lt_or_gt_of_ne hk with h | h
  · rw [hM _ _ h, zero_mul]
  · rw [hN _ _ h, mul_zero]

lemma upperPositive_mul {g h : GLn} (hg : g ∈ upperPositive n) (hh : h ∈ upperPositive n) :
    g * h ∈ upperPositive n := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · exact BlockTriangular.mul (b := id) (fun i j h ↦ hg.1 i j h) (fun i j h' ↦ hh.1 i j h') hij
  · rw [Units.val_mul, mul_apply_diag hg.1 hh.1]
    exact mul_pos (hg.2 i) (hh.2 i)

lemma inv_apply_diag {g : GLn} (hg : ∀ i j, j < i → g.val i j = 0) (i : Fin n) :
    g.val i i * (g⁻¹).val i i = 1 := by
  rw [← mul_apply_diag hg (upperTriangular_inv hg), ← Units.val_mul, mul_inv_cancel, Units.val_one,
    one_apply_eq]

lemma upperPositive_inv {g : GLn} (hg : g ∈ upperPositive n) : g⁻¹ ∈ upperPositive n :=
  ⟨upperTriangular_inv hg.1, fun i ↦
    (mul_pos_iff_of_pos_left (hg.2 i)).mp (by rw [inv_apply_diag hg.1]; exact one_pos)⟩

lemma upper_of_unipotent {d : ℕ} (hd : 1 ≤ d) {g : GLn} (hg : g ∈ upperUnipotent n d) (i j : Fin n)
    (hij : j < i) : g.val i j = 0 := by
  rw [hg i j (by omega), one_apply_ne hij.ne']

lemma upperUnipotent_mul {d : ℕ} (hd : 1 ≤ d) {g h : GLn} (hg : g ∈ upperUnipotent n d)
    (hh : h ∈ upperUnipotent n d) : g * h ∈ upperUnipotent n d := by
  intro i j hij
  rw [Units.val_mul, Matrix.mul_apply, ← hh i j hij]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), hg i i (by omega), one_apply_eq, one_mul]
  intro k _ hk
  by_cases h1 : (k : ℕ) < i + d
  · rw [hg i k h1, one_apply_ne hk.symm, zero_mul]
  · rw [upper_of_unipotent hd hh k j (by omega), mul_zero]

lemma upperUnipotent_inv {d : ℕ} (hd : 1 ≤ d) {g : GLn} (hg : g ∈ upperUnipotent n d) :
    g⁻¹ ∈ upperUnipotent n d := by
  intro i j hij
  have h1 : (g.val * (g⁻¹).val) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [← h1, Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    hg i i (by omega), one_apply_eq, one_mul]
  intro k _ hk
  by_cases h2 : (k : ℕ) < i + d
  · rw [hg i k h2, one_apply_ne hk.symm, zero_mul]
  · rw [upperTriangular_inv (upper_of_unipotent hd hg) k j (by omega), mul_zero]

/-- On [unipotent matrices which vanish on the first d - 1 upper diagonals](hyp:hg,hh), [the entries
of the next diagonal are additive](goal). -/
lemma mul_apply_diagonal {d : ℕ} (hd : 1 ≤ d) {g h : GLn} (hg : g ∈ upperUnipotent n d)
    (hh : h ∈ upperUnipotent n d) {i j : Fin n} (hij : (i : ℕ) + d = j) :
    (g * h).val i j = g.val i j + h.val i j := by
  have h1 (k : Fin n) : g.val i k * h.val k j =
      (if k = j then g.val i j else 0) + if k = i then h.val i j else 0 := by
    by_cases hk : (k : ℕ) < i + d
    · rw [hg i k hk, if_neg (by rintro rfl; omega), zero_add]
      by_cases hki : k = i
      · rw [if_pos hki, hki, one_apply_eq, one_mul]
      · rw [if_neg hki, one_apply_ne (Ne.symm hki), zero_mul]
    · have hki : k ≠ i := by
        rintro rfl
        omega
      rw [hh k j (by omega), if_neg hki, add_zero]
      by_cases hkj : k = j
      · rw [if_pos hkj, hkj, one_apply_eq, mul_one]
      · rw [if_neg hkj, one_apply_ne hkj, mul_zero]
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_congr rfl fun k _ ↦ h1 k,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, Finset.sum_ite_eq' Finset.univ i,
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]

end Triangular

section Sections

/-- [The elementary unipotent matrix with entry x at (i, j)](goal). -/
noncomputable def unipotentUnit {i j : Fin n} (hij : i ≠ j) (x : ℝ) : GLn where
  val := transvection i j x
  inv := transvection i j (-x)
  val_inv := by rw [transvection_mul_transvection_same _ _ hij, add_neg_cancel, transvection_zero]
  inv_val := by rw [transvection_mul_transvection_same _ _ hij, neg_add_cancel, transvection_zero]

lemma unipotentUnit_add {i j : Fin n} (hij : i ≠ j) (x y : ℝ) :
    unipotentUnit hij (x + y) = unipotentUnit hij x * unipotentUnit hij y :=
  Units.ext (transvection_mul_transvection_same _ _ hij x y).symm

lemma transvection_apply' (i j : Fin n) (x : ℝ) (a b : Fin n) :
    transvection i j x a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b +
      if i = a ∧ j = b then x else 0 := by
  rw [transvection, Matrix.add_apply, Matrix.single_apply]

lemma matrixSize_unipotentUnit {i j : Fin n} (hij : i ≠ j) (c : ℝ) :
    ∃ u : ℝ, ∀ x, |x| ≤ c → matrixSize (unipotentUnit hij x) ≤ u := by
  have h1 (x : ℝ) (hx : |x| ≤ c) (a b : Fin n) : |transvection i j x a b| ≤ 1 + c := by
    rw [transvection_apply']
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [one_apply]
      split_ifs <;> simp
    · split_ifs
      · exact hx
      · rw [abs_zero]
        exact (abs_nonneg x).trans hx
  exact ⟨_, fun x hx ↦ matrixSize_le (h1 x hx) (h1 (-x) (by rwa [abs_neg]))⟩

/-- [The diagonal matrix with entry exp(x) at i and 1 elsewhere](goal). -/
noncomputable def diagonalUnit (i : Fin n) (x : ℝ) : GLn where
  val := diagonal fun a ↦ if a = i then Real.exp x else 1
  inv := diagonal fun a ↦ if a = i then Real.exp (-x) else 1
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    split_ifs
    · rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · rw [one_mul]
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    split_ifs
    · rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    · rw [one_mul]

lemma diagonalUnit_add (i : Fin n) (x y : ℝ) :
    diagonalUnit i (x + y) = diagonalUnit i x * diagonalUnit i y := by
  refine Units.ext ?_
  change diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal]
  congr 1
  funext a
  split_ifs
  · rw [Real.exp_add]
  · rw [one_mul]

lemma diagonalUnit_apply (i : Fin n) (x : ℝ) (a : Fin n) :
    (diagonalUnit i x).val a a = if a = i then Real.exp x else 1 := diagonal_apply_eq _ a

lemma matrixSize_diagonalUnit (i : Fin n) (c : ℝ) :
    ∃ u : ℝ, ∀ x, |x| ≤ c → matrixSize (diagonalUnit i x) ≤ u := by
  have h1 (x : ℝ) (hx : |x| ≤ c) (a b : Fin n) :
      |diagonal (fun a ↦ if a = i then Real.exp x else 1) a b| ≤ Real.exp c := by
    have hc := (abs_nonneg x).trans hx
    rw [diagonal_apply]
    split_ifs
    · rw [Real.abs_exp]
      exact Real.exp_le_exp.mpr ((le_abs_self x).trans hx)
    · rw [abs_one]
      exact Real.one_le_exp hc
    · rw [abs_zero]
      exact (Real.exp_pos c).le
  exact ⟨_, fun x hx ↦ matrixSize_le (h1 x hx) (h1 (-x) (by rwa [abs_neg]))⟩

end Sections

section Kernels

/-- [Groups of unipotent upper triangular matrices have local kernels](goal). -/
theorem hasLocalKernels_upperUnipotent (m : ℕ) : ∀ d : ℕ, 1 ≤ d → n ≤ d + m →
    HasLocalKernels matrixSize (upperUnipotent n d) := by
  induction m with
  | zero =>
    refine fun d _ hdn ↦ (hasLocalKernels_one matrixSize).mono fun g hg ↦ ?_
    refine Units.ext (Matrix.ext fun i j ↦ hg i j ?_)
    omega
  | succ m ih =>
    intro d hd hdn
    let κ := {p : Fin n × Fin n // (p.1 : ℕ) + d = p.2}
    have hκ (p : κ) : p.1.1 ≠ p.1.2 := fun h ↦ by
      have := p.2
      rw [h] at this
      omega
    refine HasLocalKernels.of_fibrations (κ := κ) (t := fun p g ↦ g.val p.1.1 p.1.2)
      (σ := fun p x ↦ unipotentUnit (hκ p) x) exists_matrixSize_mul_le
      (fun g hg h hh ↦ upperUnipotent_mul hd hg hh)
      (fun p g hg h hh ↦ mul_apply_diagonal hd hg hh p.2) (fun p r ↦ ⟨r, fun g hg h hh hgh ↦ ?_⟩)
      (fun p x a b hab ↦ ?_) (fun p x y ↦ unipotentUnit_add _ x y) (fun p q x ↦ ?_)
      (fun p c ↦ matrixSize_unipotentUnit _ c) ((ih (d + 1) (by omega) (by omega)).mono ?_)
    · have h1 := mul_apply_diagonal hd hg (upperUnipotent_mul hd (upperUnipotent_inv hd hg) hh) p.2
      rw [mul_inv_cancel_left] at h1
      rw [h1, sub_add_cancel_left, abs_neg]
      exact (abs_le_matrixSize _ _ _).trans hgh
    · refine (transvection_apply' _ _ _ _ _).trans ?_
      rw [if_neg, add_zero]
      rintro ⟨rfl, rfl⟩
      have := p.2
      omega
    · refine (transvection_apply' _ _ _ _ _).trans ?_
      rw [one_apply_ne (hκ q), zero_add]
      refine if_congr ?_ rfl rfl
      rw [Subtype.ext_iff, Prod.ext_iff]
      exact ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩
    · rintro g ⟨hg, hg'⟩ i j hij
      by_cases h1 : (i : ℕ) + d = j
      · rw [one_apply_ne (hκ ⟨(i, j), h1⟩)]
        exact hg' ⟨(i, j), h1⟩
      · exact hg i j (by omega)

/-- [The upper triangular matrices with positive diagonal have local kernels](goal). -/
theorem hasLocalKernels_upperPositive : HasLocalKernels matrixSize (upperPositive n) := by
  refine HasLocalKernels.of_fibrations (κ := Fin n) (t := fun i g ↦ Real.log (g.val i i))
    (σ := diagonalUnit) exists_matrixSize_mul_le (fun g hg h hh ↦ upperPositive_mul hg hh)
    (fun i g hg h hh ↦ ?_) (fun i r ↦ ⟨Real.log r, fun g hg h hh hgh ↦ ?_⟩)
    (fun i x ↦ ⟨fun a b hab ↦ diagonal_apply_ne _ hab.ne', fun a ↦ ?_⟩) diagonalUnit_add
    (fun i j x ↦ ?_) matrixSize_diagonalUnit
    ((hasLocalKernels_upperUnipotent n 1 le_rfl (by omega)).mono ?_)
  · rw [Units.val_mul, mul_apply_diag hg.1 hh.1, Real.log_mul (hg.2 i).ne' (hh.2 i).ne']
  · have hu := upperPositive_mul (upperPositive_inv hg) hh
    have h1 : h.val i i = g.val i i * (g⁻¹ * h).val i i := by
      rw [← mul_apply_diag hg.1 hu.1, ← Units.val_mul, mul_inv_cancel_left]
    have h2 := inv_apply_diag hu.1 i
    have h3 := hu.2 i
    have h4 := (upperPositive_inv hu).2 i
    rw [h1, Real.log_mul (hg.2 i).ne' h3.ne', sub_add_cancel_left, abs_neg, abs_le]
    constructor
    · have h5 : Real.log ((g⁻¹ * h).val i i) + Real.log ((g⁻¹ * h)⁻¹.val i i) = 0 := by
        rw [← Real.log_mul h3.ne' h4.ne', h2, Real.log_one]
      have h6 := Real.log_le_log h4
        ((le_abs_self _).trans ((abs_inv_le_matrixSize (g⁻¹ * h) i i).trans hgh))
      linarith
    · exact Real.log_le_log h3 ((le_abs_self _).trans ((abs_le_matrixSize _ i i).trans hgh))
  · rw [diagonalUnit_apply]
    split_ifs
    exacts [Real.exp_pos x, one_pos]
  · rw [diagonalUnit_apply]
    split_ifs
    exacts [Real.log_exp x, Real.log_one]
  · rintro g ⟨hg, hg'⟩ i j hij
    rcases lt_or_eq_of_le (show j ≤ i by omega) with h1 | rfl
    · rw [hg.1 i j h1, one_apply_ne h1.ne']
    · rw [one_apply_eq, ← Real.exp_log (hg.2 j), hg' j, Real.exp_zero]

/-- **Gram–Schmidt**: each invertible matrix is the product of an upper triangular matrix with
positive diagonal and [an orthogonal matrix, whose entries and those of its inverse are at most
one](goal). -/
theorem exists_upperPositive_mul (g : GLn) : ∃ p ∈ upperPositive n,
    (∀ i j, |(p⁻¹ * g).val i j| ≤ 1) ∧ ∀ i j, |((p⁻¹ * g)⁻¹).val i j| ≤ 1 := by
  let M : Matrix (Fin n) (Fin n) ℝ := (g⁻¹).val
  let b : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun i ↦ M i j
  have hb : LinearIndependent ℝ b := by
    have h1 : LinearIndependent ℝ M.col :=
      Matrix.linearIndependent_cols_of_isUnit (Units.isUnit g⁻¹)
    exact h1.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  let O := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℝ)
    (by rw [finrank_euclideanSpace] : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = _) b
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ O j i
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    have h1 := orthonormal_iff_ite.mp O.orthonormal i j
    rw [PiLp.inner_apply] at h1
    rw [Matrix.mul_apply, one_apply, ← h1]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [Q, mul_comm]
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hQ1 (i j : Fin n) : |Q i j| ≤ 1 := by
    have h1 := EuclideanSpace.norm_eq (O j)
    have h2 := PiLp.norm_apply_le (O j) i
    rwa [O.orthonormal.1 j, Real.norm_eq_abs] at h2
  let k : GLn := ⟨Qᵀ, Q, hQ, hQ'⟩
  have hR (i j : Fin n) : (k * g⁻¹).val i j = inner ℝ (O i) (b j) := by
    rw [Units.val_mul, Matrix.mul_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [k, Q, b, M, mul_comm]
  have hR1 : k * g⁻¹ ∈ upperPositive n := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [hR]
      exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular _ b hij
    · rw [hR]
      have h1 := InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℝ) i hb
      have h2 : InnerProductSpace.gramSchmidtNormed ℝ b i ≠ 0 := by
        rw [InnerProductSpace.gramSchmidtNormed]
        exact smul_ne_zero (inv_ne_zero (by simpa using h1)) h1
      have h3 : inner ℝ (InnerProductSpace.gramSchmidt ℝ b i) (b i) =
          ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2 := by
        conv_lhs => rw [InnerProductSpace.gramSchmidt_def'' ℝ b i]
        rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum, Finset.sum_eq_zero, add_zero]
        intro j hj
        rw [inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℝ b
          (Finset.mem_Iio.mp hj).ne', mul_zero]
      rw [InnerProductSpace.gramSchmidtOrthonormalBasis_apply _ h2,
        InnerProductSpace.gramSchmidtNormed, inner_smul_left, h3]
      have h4 := norm_pos_iff.mpr h1
      simp only [conj_trivial]
      exact mul_pos (inv_pos.mpr h4) (by positivity)
  have hk : ((k * g⁻¹)⁻¹)⁻¹ * g = k := by group
  refine ⟨(k * g⁻¹)⁻¹, upperPositive_inv hR1, ?_, ?_⟩
  · rw [hk]
    exact fun i j ↦ hQ1 j i
  · rw [hk]
    exact hQ1

/-- **The general linear group** [has local kernels of positive type](goal). -/
theorem hasLocalKernels_generalLinearGroup :
    HasLocalKernels (matrixSize (n := n)) Set.univ := by
  choose p hp hp1 hp2 using exists_upperPositive_mul (n := n)
  have hs (g : GLn) : matrixSize ((p g)⁻¹ * g) ≤ n * (n * (1 + 1)) := matrixSize_le (hp1 g) (hp2 g)
  have hs' (g : GLn) : matrixSize ((p g)⁻¹ * g)⁻¹ ≤ n * (n * (1 + 1)) :=
    matrixSize_le (hp2 g) (by rw [inv_inv]; exact hp1 g)
  refine hasLocalKernels_upperPositive.of_map hp (fun r ↦ ?_) fun r ↦ ?_
  · obtain ⟨u, hu⟩ := exists_matrixSize_mul_le (n := n) (n * (n * (1 + 1))) r
    obtain ⟨v, hv⟩ := exists_matrixSize_mul_le (n := n) u (n * (n * (1 + 1)))
    refine ⟨v, fun g h hgh ↦ ?_⟩
    have h1 : (p g)⁻¹ * p h = ((p g)⁻¹ * g) * (g⁻¹ * h) * ((p h)⁻¹ * h)⁻¹ := by group
    rw [h1]
    exact hv _ _ (hu _ _ (hs g) hgh) (hs' h)
  · obtain ⟨u, hu⟩ := exists_matrixSize_mul_le (n := n) (n * (n * (1 + 1))) r
    obtain ⟨v, hv⟩ := exists_matrixSize_mul_le (n := n) u (n * (n * (1 + 1)))
    refine ⟨v, fun g h hgh ↦ ?_⟩
    have h1 : g⁻¹ * h = ((p g)⁻¹ * g)⁻¹ * ((p g)⁻¹ * p h) * ((p h)⁻¹ * h) := by group
    rw [h1]
    exact hv _ _ (hu _ _ (hs' g) hgh) (hs h)

/-- **The groups SL(n, ℤ)** [have finite kernels of positive type](goal). -/
theorem hasFiniteKernels_specialLinearGroup_int :
    HasFiniteKernels (SpecialLinearGroup (Fin n) ℤ) := by
  let φ : SpecialLinearGroup (Fin n) ℤ →* GLn :=
    SpecialLinearGroup.toGL.comp (SpecialLinearGroup.map (Int.castRingHom ℝ))
  have hφ (γ : SpecialLinearGroup (Fin n) ℤ) (i j : Fin n) : (φ γ).val i j = (γ i j : ℤ) := rfl
  refine hasLocalKernels_generalLinearGroup.hasFiniteKernels φ fun r ↦ ?_
  let B : Set (Fin n → Fin n → ℤ) := {f | ∀ i, f i ∈ {v | ∀ j, v j ∈ Set.Icc (-⌈r⌉) ⌈r⌉}}
  have hB : B.Finite := Set.Finite.pi' fun _ ↦ Set.Finite.pi' fun _ ↦ Set.finite_Icc _ _
  let f : SpecialLinearGroup (Fin n) ℤ → Fin n → Fin n → ℤ := fun γ i j ↦ γ i j
  have hf : Function.Injective f := fun γ δ h ↦
    SpecialLinearGroup.ext _ _ fun i j ↦ congrFun (congrFun h i) j
  refine (hB.preimage hf.injOn).subset fun γ hγ ↦ ?_
  intro i j
  have h1 := (abs_le_matrixSize (φ γ) i j).trans hγ
  rw [hφ] at h1
  have h2 : ((|γ i j| : ℤ) : ℝ) ≤ (⌈r⌉ : ℤ) := by
    rw [Int.cast_abs]
    exact h1.trans (Int.le_ceil r)
  exact abs_le.mp (by exact_mod_cast h2)

end Kernels

end Toolkit.Foundations.Operator
