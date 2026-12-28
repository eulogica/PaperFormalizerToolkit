module
public import Toolkit.Foundations.Operator.IrreducibleDensity
public import Mathlib.Analysis.CStarAlgebra.Unitization

/-!
# Kadison's transitivity theorem for one vector

Let ρ be an irreducible representation of a C*-algebra A on a Hilbert space H. If y is a unit vector
and w is a vector such that ⟨y, w⟩ is real, then ρ(a)y = w for some self-adjoint element a of A. If
ξ and η are unit vectors, then ρ(u)ξ = η for some unitary element u of the unitisation of A (Glimm
and Kadison, Unitary operators in C*-algebras, 1960).

The self-adjoint element is obtained by successive approximation from the density theorem; the
function 2t/(1+t²) keeps the norms of the approximants under control. The unitary element is the
Cayley transform of a self-adjoint element a with ρ(a)(ξ + η) = -i(η - ξ).
-/

@[expose] public section

universe u v w

namespace Toolkit.Foundations.Operator

open Set
open scoped InnerProductSpace ComplexOrder CStarAlgebra

section Operators

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- [For a unit vector y](hyp:hy) and [a vector w such that ⟨y, w⟩ is real](hyp:hw), [some
self-adjoint operator of norm at most 3‖w‖ maps y to w](goal). -/
lemma exists_isSelfAdjoint_apply_eq {y w : H} (hy : ‖y‖ = 1) (hw : (⟪y, w⟫_ℂ).im = 0) :
    ∃ S : H →L[ℂ] H, IsSelfAdjoint S ∧ S y = w ∧ ‖S‖ ≤ 3 * ‖w‖ := by
  let c : ℂ := ⟪y, w⟫_ℂ
  have hc : starRingEnd ℂ c = c := Complex.conj_eq_iff_im.mpr hw
  have hcw : ⟪w, y⟫_ℂ = c := by rw [← inner_conj_symm, hc]
  let S : H →L[ℂ] H := (innerSL ℂ y).smulRight w + (innerSL ℂ w).smulRight y -
    (innerSL ℂ y).smulRight (c • y)
  have hS (x : H) : S x = ⟪y, x⟫_ℂ • w + ⟪w, x⟫_ℂ • y - ⟪y, x⟫_ℂ • c • y := by
    simp [S]
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x z
    change ⟪S x, z⟫_ℂ = ⟪x, S z⟫_ℂ
    simp only [hS, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_conj_symm, hc]
    ring
  · have h1 : ⟪y, y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; simp
    rw [hS, h1, hcw]
    simp
  · refine S.opNorm_le_bound (by positivity) fun x ↦ ?_
    have h1 : ‖⟪y, x⟫_ℂ‖ ≤ ‖x‖ := by simpa [hy] using norm_inner_le_norm (𝕜 := ℂ) y x
    have h2 : ‖⟪w, x⟫_ℂ‖ ≤ ‖w‖ * ‖x‖ := norm_inner_le_norm w x
    have h3 : ‖c‖ ≤ ‖w‖ := by simpa [hy] using norm_inner_le_norm (𝕜 := ℂ) y w
    rw [hS]
    calc
      _ ≤ ‖⟪y, x⟫_ℂ • w‖ + ‖⟪w, x⟫_ℂ • y‖ + ‖⟪y, x⟫_ℂ • c • y‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ = ‖⟪y, x⟫_ℂ‖ * ‖w‖ + ‖⟪w, x⟫_ℂ‖ + ‖⟪y, x⟫_ℂ‖ * ‖c‖ := by simp [norm_smul, hy]
      _ ≤ ‖x‖ * ‖w‖ + ‖w‖ * ‖x‖ + ‖x‖ * ‖w‖ := by gcongr
      _ = 3 * ‖w‖ * ‖x‖ := by ring

/-- [For a self-adjoint operator S](hyp:hS) and [a vector y](hyp:y), [the equation q + S²q = y has a
solution q with ‖q‖ ≤ ‖y‖](goal). -/
lemma exists_add_apply_apply_eq {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (y : H) :
    ∃ q : H, q + S (S q) = y ∧ ‖q‖ ≤ ‖y‖ := by
  have hpos (t : ℝ) : 0 < 1 + t * t := by nlinarith [mul_self_nonneg t]
  have hcont : Continuous fun t : ℝ ↦ (1 + t * t)⁻¹ :=
    (by fun_prop : Continuous fun t : ℝ ↦ 1 + t * t).inv₀ fun t ↦ (hpos t).ne'
  let G : H →L[ℂ] H := cfc (fun t : ℝ ↦ (1 + t * t)⁻¹) S
  have h1 : (1 + S * S) * G = 1 := by
    have h2 : (1 + S * S : H →L[ℂ] H) = cfc (fun t : ℝ ↦ 1 + t * t) S := by
      rw [cfc_const_add (1 : ℝ) (fun t : ℝ ↦ t * t) S, cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) S,
        cfc_id' ℝ S, map_one]
    rw [h2, ← cfc_mul _ _ S (by fun_prop) hcont.continuousOn, ← cfc_const_one ℝ S]
    exact cfc_congr fun t _ ↦ mul_inv_cancel₀ (hpos t).ne'
  have h3 : ‖G‖ ≤ 1 := norm_cfc_le zero_le_one fun t _ ↦ by
    rw [norm_inv, Real.norm_of_nonneg (hpos t).le]
    exact inv_le_one_of_one_le₀ (by nlinarith [mul_self_nonneg t])
  exact ⟨G y, DFunLike.congr_fun h1 y, (G.le_opNorm y).trans (by nlinarith [norm_nonneg y])⟩

end Operators

/-- The [function 2t/(1+t²)](goal), which vanishes at zero and has absolute value at most one. -/
noncomputable def boundedTransform (t : ℝ) : ℝ := 2 * t * (1 + t * t)⁻¹

lemma one_add_mul_self_pos (t : ℝ) : 0 < 1 + t * t := by nlinarith [mul_self_nonneg t]

@[fun_prop]
lemma continuous_boundedTransform : Continuous boundedTransform :=
  (by fun_prop : Continuous fun t : ℝ ↦ 2 * t).mul
    ((by fun_prop : Continuous fun t : ℝ ↦ 1 + t * t).inv₀ fun t ↦ (one_add_mul_self_pos t).ne')

@[simp]
lemma boundedTransform_zero : boundedTransform 0 = 0 := by simp [boundedTransform]

lemma abs_boundedTransform_le (t : ℝ) : |boundedTransform t| ≤ 1 := by
  rw [boundedTransform, ← div_eq_mul_inv, abs_div, abs_of_pos (one_add_mul_self_pos t),
    div_le_one (one_add_mul_self_pos t), abs_le]
  constructor <;> nlinarith [mul_self_nonneg (t - 1), mul_self_nonneg (t + 1)]

lemma abs_boundedTransform_mul_le (t : ℝ) : |boundedTransform t * t| ≤ 2 := by
  have h1 : boundedTransform t * t = 2 * (t * t) / (1 + t * t) := by
    rw [boundedTransform]; ring
  rw [h1, abs_of_nonneg (div_nonneg (by nlinarith [mul_self_nonneg t])
    (one_add_mul_self_pos t).le), div_le_iff₀ (one_add_mul_self_pos t)]
  nlinarith [mul_self_nonneg t]

section Transitivity

variable {A : Type u} [NonUnitalCStarAlgebra A] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- Let ρ be [an irreducible representation](hyp:hρ), [y a unit vector](hyp:hy) and [w a vector of
norm at most 1/4](hyp:hw1) [with ⟨y, w⟩ real](hyp:hw). Then [some self-adjoint element a of norm at
most one satisfies ‖ρ(a)y - w‖ ≤ ‖w‖/2](goal). -/
lemma IsIrreducibleAction.exists_norm_le_one_apply_near (hρ : IsIrreducibleAction ρ) {y w : H}
    (hy : ‖y‖ = 1) (hw : (⟪y, w⟫_ℂ).im = 0) (hw1 : ‖w‖ ≤ 1 / 4) :
    ∃ a, IsSelfAdjoint a ∧ ‖a‖ ≤ 1 ∧ ‖ρ a y - w‖ ≤ ‖w‖ / 2 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · exact ⟨0, .zero A, by simp, by simp⟩
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  -- A self-adjoint operator S with Sy = w/2.
  obtain ⟨S, hS, hSy, hSn⟩ := exists_isSelfAdjoint_apply_eq (w := (2⁻¹ : ℝ) • w) hy (by
    rw [← Complex.coe_smul, inner_smul_right, Complex.im_ofReal_mul, hw, mul_zero])
  have hSn' : ‖S‖ ≤ 3 / 2 * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hSn
    linarith
  obtain ⟨q, hq, hqn⟩ := exists_add_apply_apply_eq hS y
  rw [hy] at hqn
  obtain ⟨b, hb, hbn⟩ := hρ.exists_isSelfAdjoint_norm_sub_lt hS ![q, S q]
    (ε := ‖w‖ / 100) (by positivity)
  have hb1 : ‖ρ b q - S q‖ < ‖w‖ / 100 := hbn 0
  have hb2 : ‖ρ b (S q) - S (S q)‖ < ‖w‖ / 100 := hbn 1
  set K := ρ b with hK
  have hKs : IsSelfAdjoint K := hb.map ρ
  let a := cfcₙ boundedTransform b
  have ha : ρ a = cfc boundedTransform K := by
    rw [NonUnitalStarAlgHomClass.map_cfcₙ (S := ℂ) ρ boundedTransform b (by fun_prop)
      boundedTransform_zero (map_continuous ρ) hb hKs, cfcₙ_eq_cfc]
  have h1 : ρ a + ρ a * K * K = K + K := by
    have h2 : cfc (fun t ↦ boundedTransform t + boundedTransform t * t * t) K =
        cfc (fun t : ℝ ↦ t + t) K := cfc_congr fun t _ ↦ by
      have := (one_add_mul_self_pos t).ne'
      simp only [boundedTransform]
      field_simp
      ring
    rwa [cfc_add (a := K) boundedTransform (fun t ↦ boundedTransform t * t * t),
      cfc_mul (fun t ↦ boundedTransform t * t) (fun t ↦ t) K,
      cfc_mul boundedTransform (fun t ↦ t) K, cfc_add (a := K) (fun t : ℝ ↦ t) (fun t : ℝ ↦ t),
      cfc_id' ℝ K, ← ha] at h2
  have h2 : ‖ρ a * K‖ ≤ 2 := by
    have h3 : ρ a * K = cfc (fun t ↦ boundedTransform t * t) K := by
      rw [cfc_mul boundedTransform (fun t ↦ t) K, cfc_id' ℝ K, ha]
    rw [h3]
    exact norm_cfc_le zero_le_two fun t _ ↦ abs_boundedTransform_mul_le t
  have h3 : ‖ρ a‖ ≤ 1 := by
    rw [ha]
    exact norm_cfc_le zero_le_one fun t _ ↦ abs_boundedTransform_le t
  refine ⟨a, cfcₙ_predicate boundedTransform b,
    norm_cfcₙ_le fun t _ ↦ abs_boundedTransform_le t, ?_⟩
  have h4 : ρ a y - (2 : ℂ) • S q = (2 : ℂ) • (K q - S q) - ρ a (K (S q) - S (S q)) -
      (ρ a * K) (K q - S q) := by
    have h5 : ρ a q + ρ a (K (K q)) = K q + K q := DFunLike.congr_fun h1 q
    rw [← hq]
    simp only [map_add, map_sub, mul_apply_eq_comp, two_smul]
    rw [← sub_eq_zero] at h5 ⊢
    rw [← h5]
    abel
  have h5 : (2 : ℂ) • S q - w = -((2 : ℂ) • S (S (S q))) := by
    have h6 : (2 : ℂ) • S y = w := by
      rw [hSy, ← Complex.coe_smul, smul_smul]
      norm_num
    conv_lhs => rw [← h6, ← hq, map_add]
    module
  have h6 : ‖S (S (S q))‖ ≤ ‖w‖ * (27 / 128) := by
    calc
      _ ≤ ‖S‖ * (‖S‖ * (‖S‖ * ‖q‖)) := S.le_opNorm_of_le (S.le_opNorm_of_le (S.le_opNorm q))
      _ ≤ 3 / 2 * ‖w‖ * (3 / 2 * (1 / 4) * (3 / 2 * (1 / 4) * 1)) := by
        have h7 : ‖S‖ ≤ 3 / 2 * (1 / 4) := hSn'.trans (by linarith)
        gcongr
      _ = ‖w‖ * (27 / 128) := by ring
  calc
    ‖ρ a y - w‖ = ‖(ρ a y - (2 : ℂ) • S q) + ((2 : ℂ) • S q - w)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ (‖(2 : ℂ) • (K q - S q)‖ + ‖ρ a (K (S q) - S (S q))‖ + ‖(ρ a * K) (K q - S q)‖) +
        ‖(2 : ℂ) • S (S (S q))‖ := by
      rw [h4, h5]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add_left (norm_sub_le _ _) _)) (norm_neg _).le)
    _ ≤ (2 * (‖w‖ / 100) + 1 * (‖w‖ / 100) + 2 * (‖w‖ / 100)) + 2 * (‖w‖ * (27 / 128)) := by
      rw [norm_smul, norm_smul, Complex.norm_ofNat]
      gcongr
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    _ ≤ ‖w‖ / 2 := by linarith

/-- Let ρ be [an irreducible representation](hyp:hρ), [y a unit vector](hyp:hy) and [w a vector with
⟨y, w⟩ real](hyp:hw). Then [some self-adjoint element a of norm at most 4‖w‖ satisfies
‖ρ(a)y - w‖ ≤ ‖w‖/2](goal). -/
lemma IsIrreducibleAction.exists_norm_le_apply_near (hρ : IsIrreducibleAction ρ) {y w : H}
    (hy : ‖y‖ = 1) (hw : (⟪y, w⟫_ℂ).im = 0) :
    ∃ a, IsSelfAdjoint a ∧ ‖a‖ ≤ 4 * ‖w‖ ∧ ‖ρ a y - w‖ ≤ ‖w‖ / 2 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · exact ⟨0, .zero A, by simp, by simp⟩
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let r : ℝ := (4 * ‖w‖)⁻¹
  have hr : 0 < r := by positivity
  have hrw : r * ‖w‖ = 1 / 4 := by simp only [r]; field_simp
  have h1 : ‖(r : ℂ) • w‖ = 1 / 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, hrw]
  obtain ⟨a, ha, han, haw⟩ := hρ.exists_norm_le_one_apply_near (w := (r : ℂ) • w) hy (by
    rw [inner_smul_right, Complex.im_ofReal_mul, hw, mul_zero]) h1.le
  refine ⟨((4 * ‖w‖ : ℝ) : ℂ) • a, IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) ha, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  · have h2 : ρ (((4 * ‖w‖ : ℝ) : ℂ) • a) y - w =
        ((4 * ‖w‖ : ℝ) : ℂ) • (ρ a y - (r : ℂ) • w) := by
      rw [map_smul, smul_apply, smul_sub, smul_smul, ← Complex.ofReal_mul]
      simp only [r]
      rw [mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_smul]
    rw [h2, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h1] at haw
    nlinarith

/-- **Transitivity for self-adjoint elements**: let ρ be [an irreducible representation](hyp:hρ), [y
a unit vector](hyp:hy) and [w a vector with ⟨y, w⟩ real](hyp:hw). Then [ρ(a)y = w for some
self-adjoint element a](goal). -/
theorem IsIrreducibleAction.exists_isSelfAdjoint_apply_eq (hρ : IsIrreducibleAction ρ) {y w : H}
    (hy : ‖y‖ = 1) (hw : (⟪y, w⟫_ℂ).im = 0) : ∃ a, IsSelfAdjoint a ∧ ρ a y = w := by
  let R := {x : H // (⟪y, x⟫_ℂ).im = 0}
  choose g hg hgn hgx using fun x : R ↦ hρ.exists_norm_le_apply_near hy x.2
  have hreal {a : A} (ha : IsSelfAdjoint a) : (⟪y, ρ a y⟫_ℂ).im = 0 := by
    have h1 : IsSelfAdjoint (ρ a) := ha.map ρ
    rw [← Complex.conj_eq_iff_im, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, h1.star_eq]
  let next (x : R) : R := ⟨x.1 - ρ (g x) y, by
    rw [inner_sub_right, Complex.sub_im, x.2, hreal (hg x), sub_zero]⟩
  let x (n : ℕ) : R := next^[n] ⟨w, hw⟩
  have hx (n : ℕ) : (x (n + 1)).1 = (x n).1 - ρ (g (x n)) y := by
    simp only [x, Function.iterate_succ_apply']
    rfl
  have hxn (n : ℕ) : ‖(x n).1‖ ≤ ‖w‖ * (1 / 2) ^ n := by
    induction n with
    | zero => simp [x]
    | succ n ih =>
      rw [hx, norm_sub_rev, pow_succ]
      exact (hgx (x n)).trans (by linarith)
  have hsum : Summable fun n ↦ g (x n) := by
    refine Summable.of_norm_bounded (g := fun n ↦ 4 * (‖w‖ * (1 / 2) ^ n))
      ((summable_geometric_two.mul_left _).mul_left _) fun n ↦ ?_
    exact (hgn (x n)).trans (by linarith [hxn n])
  refine ⟨∑' n, g (x n), ?_, ?_⟩
  · rw [IsSelfAdjoint, tsum_star]
    exact tsum_congr fun n ↦ (hg (x n)).star_eq
  · have h1 : HasSum (fun n ↦ ρ (g (x n)) y) (ρ (∑' n, g (x n)) y) := by
      have h2 := (hsum.hasSum.map (ρ : A →+ (H →L[ℂ] H)) (map_continuous ρ)).map
        (ContinuousLinearMap.apply ℂ H y : (H →L[ℂ] H) →+ H) (ContinuousLinearMap.continuous _)
      exact h2
    have h3 (n : ℕ) : ∑ i ∈ Finset.range n, ρ (g (x i)) y = w - (x n).1 := by
      induction n with
      | zero => simp [x]
      | succ n ih => rw [Finset.sum_range_succ, ih, hx]; abel
    have h4 : Filter.Tendsto (fun n ↦ (x n).1) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm hxn ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ‖w‖
    refine tendsto_nhds_unique h1.tendsto_sum_nat ?_
    simp only [h3]
    simpa using h4.const_sub w

/-- **Algebraic irreducibility**: let ρ be [an irreducible representation](hyp:hρ) and [y a nonzero
vector](hyp:hy). Then [for every vector w there is an element a with ρ(a)y = w](goal). -/
theorem IsIrreducibleAction.exists_apply_eq (hρ : IsIrreducibleAction ρ) {y : H} (hy : y ≠ 0)
    (w : H) : ∃ a, ρ a y = w := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let r : ℂ := ((‖y‖⁻¹ : ℝ) : ℂ)
  let e : H := r • y
  have he : ‖e‖ = 1 := by
    simp only [e, r]
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  -- Split w into two vectors whose inner products with e are real.
  let t : ℝ := (⟪e, w⟫_ℂ).im
  obtain ⟨b, -, hb⟩ := hρ.exists_isSelfAdjoint_apply_eq (w := w - (Complex.I * t) • e) he (by
    rw [inner_sub_right, inner_smul_right, hee]
    simp [t])
  obtain ⟨c, -, hc⟩ := hρ.exists_isSelfAdjoint_apply_eq (w := (t : ℂ) • e) he (by
    rw [inner_smul_right, hee]
    simp)
  refine ⟨r • (b + Complex.I • c), ?_⟩
  have h1 : ρ (r • (b + Complex.I • c)) y = ρ b e + Complex.I • ρ c e := by
    simp only [e, map_smul, map_add, smul_apply, add_apply, smul_add]
    rw [smul_comm r Complex.I]
  rw [h1, hb, hc, ← smul_smul, sub_add_cancel]

end Transitivity

/-- **Cayley transform**: [for a self-adjoint element a of a unital C*-algebra](hyp:ha), [some
unitary element u satisfies u(1 - ia) = 1 + ia](goal). -/
lemma exists_unitary_mul_eq {B : Type u} [CStarAlgebra B] {a : B} (ha : IsSelfAdjoint a) :
    ∃ u : unitary B, (u : B) * (1 - Complex.I • a) = 1 + Complex.I • a := by
  have h1 : IsUnit (1 - Complex.I • a) := by
    have h2 : -Complex.I ∉ spectrum ℂ a := fun h ↦ by
      have h3 := congrArg Complex.im (ha.mem_spectrum_eq_re h)
      simp at h3
    have h4 : (1 - Complex.I • a) = Complex.I • (algebraMap ℂ B (-Complex.I) - a) := by
      rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul]
      simp
    rw [h4]
    exact (spectrum.notMem_iff.mp h2).smul (Units.mk0 Complex.I Complex.I_ne_zero)
  obtain ⟨x, hx⟩ := h1
  have h2 : star (x : B) = 1 + Complex.I • a := by
    rw [hx, star_sub, star_one, star_smul, ha.star_eq]
    simp
  have h3 : (x : B) * star (x : B) = star (x : B) * x := by
    rw [h2, hx]
    generalize Complex.I • a = z
    noncomm_ring
  have h4 : star (x : B) * star (↑x⁻¹ : B) = 1 := by
    rw [← star_mul, Units.inv_mul, star_one]
  have h5 : star (↑x⁻¹ : B) * star (x : B) = 1 := by
    rw [← star_mul, Units.mul_inv, star_one]
  refine ⟨⟨star (x : B) * ↑x⁻¹, ?_⟩, ?_⟩
  · rw [Unitary.mem_iff]
    constructor
    · rw [star_mul, star_star]
      calc
        _ = star (↑x⁻¹ : B) * ((x : B) * star (x : B)) * ↑x⁻¹ := by noncomm_ring
        _ = star (↑x⁻¹ : B) * star (x : B) * (x * ↑x⁻¹) := by rw [h3]; noncomm_ring
        _ = 1 := by rw [h5, Units.mul_inv, one_mul]
    · rw [star_mul, star_star]
      have h6 : (↑x⁻¹ : B) * star (↑x⁻¹ : B) = star (↑x⁻¹ : B) * ↑x⁻¹ := by
        calc
          _ = (↑x⁻¹ : B) * star (↑x⁻¹ : B) * ((x : B) * star (x : B)) *
              (star (↑x⁻¹ : B) * ↑x⁻¹) := by
            rw [mul_assoc (_ * _) (_ * _), mul_assoc (x : B), ← mul_assoc (star (x : B)), h4,
              one_mul, Units.mul_inv, mul_one]
          _ = (↑x⁻¹ : B) * (star (↑x⁻¹ : B) * star (x : B)) * x * (star (↑x⁻¹ : B) * ↑x⁻¹) := by
            rw [h3]; noncomm_ring
          _ = star (↑x⁻¹ : B) * ↑x⁻¹ := by rw [h5, mul_one, Units.inv_mul, one_mul]
      calc
        _ = star (x : B) * (↑x⁻¹ * star (↑x⁻¹ : B)) * x := by noncomm_ring
        _ = star (x : B) * star (↑x⁻¹ : B) * (↑x⁻¹ * x) := by rw [h6]; noncomm_ring
        _ = 1 := by rw [h4, Units.inv_mul, one_mul]
  · change star (x : B) * ↑x⁻¹ * (1 - Complex.I • a) = _
    rw [← hx, mul_assoc, Units.inv_mul, mul_one, h2]

section Unitary

variable {B : Type u} [CStarAlgebra B] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Let [σ be a unital representation of a unital C*-algebra](hyp:σ) and let ξ and η be [vectors of
the same norm](hyp:hn) [with nonzero sum](hyp:h0). [If every vector w with ⟨y, w⟩ real, where y is
the normalised sum, is σ(a)y for some self-adjoint element a](hyp:hσ), then [σ(u)ξ = η for some
unitary element u](goal). -/
lemma exists_unitary_apply_eq_of_isSelfAdjoint (σ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) {ξ η : H}
    (hn : ‖ξ‖ = ‖η‖) (h0 : ξ + η ≠ 0)
    (hσ : ∀ y w : H, ‖y‖ = 1 → (⟪y, w⟫_ℂ).im = 0 → ∃ a, IsSelfAdjoint a ∧ σ a y = w) :
    ∃ u : unitary B, σ u ξ = η := by
  let r : ℝ := ‖ξ + η‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr h0)
  obtain ⟨a, ha, h1⟩ := hσ ((r : ℂ) • (ξ + η)) ((r : ℂ) • (-Complex.I) • (η - ξ)) (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr h0).ne') (by
    rw [inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul, inner_add_left, inner_sub_right,
      inner_sub_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hn,
      ← inner_conj_symm η ξ]
    simp only [neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.add_re, Complex.sub_re,
      Complex.conj_re]
    ring)
  have h2 : σ a (ξ + η) = -Complex.I • (η - ξ) := by
    rw [map_smul] at h1
    exact smul_right_injective H (Complex.ofReal_ne_zero.mpr hr.ne') h1
  obtain ⟨u, hu⟩ := exists_unitary_mul_eq ha
  refine ⟨u, ?_⟩
  have h3 : σ u (ξ + η - Complex.I • σ a (ξ + η)) = ξ + η + Complex.I • σ a (ξ + η) := by
    have h4 := congrArg (fun T : H →L[ℂ] H ↦ T (ξ + η)) (congrArg σ hu)
    simpa using h4
  have h5 : ξ + η - Complex.I • σ a (ξ + η) = (2 : ℂ) • ξ := by
    rw [h2, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    module
  have h6 : ξ + η + Complex.I • σ a (ξ + η) = (2 : ℂ) • η := by
    rw [h2, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    module
  rw [h5, h6, map_smul] at h3
  exact smul_right_injective H two_ne_zero h3

/-- **Kadison's transitivity theorem for unitary elements**: [for an irreducible unital
representation σ of a unital C*-algebra](hyp:hσ) and [unit vectors ξ and η](hyp:hξ,hη), [some
unitary element u satisfies σ(u)ξ = η](goal). -/
theorem exists_unitary_apply_eq (σ : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hσ : IsIrreducibleAction (σ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))) {ξ η : H} (hξ : ‖ξ‖ = 1)
    (hη : ‖η‖ = 1) : ∃ u : unitary B, σ u ξ = η := by
  by_cases h0 : ξ + η = 0
  · refine ⟨-1, ?_⟩
    have h1 : σ ((-1 : unitary B) : B) ξ = -ξ := by
      rw [Unitary.coe_neg, OneMemClass.coe_one, map_neg, map_one]
      rfl
    rw [h1, neg_eq_of_add_eq_zero_right h0]
  · exact exists_unitary_apply_eq_of_isSelfAdjoint σ (hξ.trans hη.symm) h0 fun y w hy hw ↦
      hσ.exists_isSelfAdjoint_apply_eq hy hw

/-- **Kadison's transitivity theorem for the unitisation**: [for an irreducible representation ρ of
a C*-algebra A](hyp:hρ) and [unit vectors ξ and η](hyp:hξ,hη), [some unitary element u of the
unitisation of A satisfies ρ(u)ξ = η](goal). -/
theorem IsIrreducibleAction.exists_unitary_unitization_apply_eq {A : Type u}
    [NonUnitalCStarAlgebra A] {ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hρ : IsIrreducibleAction ρ) {ξ η : H}
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    ∃ u : unitary (Unitization ℂ A), Unitization.starLift ρ u ξ = η := by
  by_cases h0 : ξ + η = 0
  · refine ⟨-1, ?_⟩
    have h1 : Unitization.starLift ρ (-1 : unitary (Unitization ℂ A)) ξ = -ξ := by
      rw [Unitary.coe_neg, OneMemClass.coe_one, map_neg, map_one]
      rfl
    rw [h1, neg_eq_of_add_eq_zero_right h0]
  · refine exists_unitary_apply_eq_of_isSelfAdjoint _ (hξ.trans hη.symm) h0 fun y w hy hw ↦ ?_
    obtain ⟨a, ha, h1⟩ := hρ.exists_isSelfAdjoint_apply_eq hy hw
    exact ⟨a, ha.inr ℂ, (DFunLike.congr_fun (DFunLike.congr_fun
      (Unitization.starLift.symm_apply_apply ρ) a) y).trans h1⟩

end Unitary

section Conjugation

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- For [a unitary element u of the unitisation of a C*-algebra](hyp:u) and [an element b of the
algebra](hyp:b), the [conjugate](goal) u*bu, which is again an element of the algebra. -/
noncomputable def conjugateByUnitary (u : unitary (Unitization ℂ A)) (b : A) : A :=
  (star (u : Unitization ℂ A) * (b : Unitization ℂ A) * (u : Unitization ℂ A)).snd

/-- [In the unitisation](hyp:u,b), [the conjugate is the product u*bu](goal). -/
lemma coe_conjugateByUnitary (u : unitary (Unitization ℂ A)) (b : A) :
    ((conjugateByUnitary u b : A) : Unitization ℂ A) = star (u : Unitization ℂ A) * b * u := by
  ext
  · simp
  · simp [conjugateByUnitary]

/-- [In a representation ρ](hyp:ρ), [the vector functional of ρ(u)ξ at b is the vector functional of
ξ at u*bu](goal). -/
lemma inner_starLift_apply {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (u : unitary (Unitization ℂ A)) (b : A) (ξ : H) :
    ⟪Unitization.starLift ρ u ξ, ρ b (Unitization.starLift ρ u ξ)⟫_ℂ =
      ⟪ξ, ρ (conjugateByUnitary u b) ξ⟫_ℂ := by
  have h1 (c : A) : ρ c = Unitization.starLift ρ (c : Unitization ℂ A) :=
    (DFunLike.congr_fun (Unitization.starLift.symm_apply_apply ρ) c).symm
  rw [h1 (conjugateByUnitary u b), coe_conjugateByUnitary, map_mul, map_mul, map_star, ← h1,
    mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- [In a representation ρ](hyp:ρ), [a unitary element of the unitisation preserves inner
products](goal). -/
lemma inner_starLift_starLift {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (u : unitary (Unitization ℂ A)) (ξ η : H) :
    ⟪Unitization.starLift ρ u ξ, Unitization.starLift ρ u η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    ← mul_apply_eq_comp, ← map_mul, Unitary.coe_star_mul_self, map_one]
  rfl

end Conjugation

end Toolkit.Foundations.Operator
