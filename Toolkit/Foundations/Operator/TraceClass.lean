module

public import Toolkit.Foundations.Operator.HilbertSchmidt
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Trace-class operators

The trace-class operators are the finite sums of products of two Hilbert–Schmidt operators. This
module proves that they form a Banach space for the trace norm Tr|T|, a two-sided ideal with a
continuous trace, in which the operators of finite rank are dense (T. W. Palmer, *Banach Algebras
and the General Theory of \*-Algebras*, vol. II (2001), Theorem 9.1.35).

The norm of T is defined as the norm of the functional A ↦ Tr(AT) on the bounded operators, which
makes the triangle inequality evident. The polar decomposition T = U|T| shows that it equals Tr|T|.
For completeness, a limit in operator norm of a Cauchy sequence is trace class because the finite
sums Σ ⟨U bᵢ, T bᵢ⟩ are bounded.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator.Schatten

open scoped ENNReal InnerProductSpace NNReal ComplexOrder

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Polar decomposition -/

/-- The absolute value √(T†T) of [an operator](hyp:T). -/
abbrev absOp (T : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt (star T * T)

lemma absOp_nonneg (T : H →L[ℂ] H) : 0 ≤ absOp T := CFC.sqrt_nonneg _

lemma absOp_mul_self (T : H →L[ℂ] H) : absOp T * absOp T = star T * T :=
  CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg T)

/-- [A positive operator](hyp:hS) [can be moved to the other side of the inner product](goal). -/
lemma inner_apply_of_nonneg {S : H →L[ℂ] H} (hS : 0 ≤ S) (x y : H) : ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ := by
  have h1 : star S = S := (IsSelfAdjoint.of_nonneg hS).star_eq
  conv_lhs => rw [← h1, ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.adjoint_inner_left S y x

lemma norm_absOp_apply (T : H →L[ℂ] H) (x : H) : ‖absOp T x‖ = ‖T x‖ := by
  have h1 : ⟪absOp T x, absOp T x⟫_ℂ = ⟪T x, T x⟫_ℂ := by
    rw [inner_apply_of_nonneg (absOp_nonneg T), ← mul_apply_eq_comp, absOp_mul_self,
      mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h1]

/-- If [a contraction](hyp:hU) [preserves the norm of a vector](hyp:hz), then [U†U fixes the
vector](goal). -/
lemma adjoint_apply_self_of_norm_eq {U : H →L[ℂ] H} (hU : ‖U‖ ≤ 1) {z : H} (hz : ‖U z‖ = ‖z‖) :
    star U (U z) = z := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  have h1 : ‖star U (U z)‖ ≤ ‖z‖ := by
    refine ((star U).le_opNorm _).trans ?_
    rw [norm_star, hz]
    exact mul_le_of_le_one_left (norm_nonneg z) hU
  have h2 : RCLike.re ⟪star U (U z), z⟫_ℂ = ‖z‖ ^ 2 := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq, hz]
  refine le_antisymm ?_ (sq_nonneg _)
  rw [@norm_sub_sq ℂ, h2]
  nlinarith [norm_nonneg (star U (U z)), norm_nonneg z]

/-- **Polar decomposition**: [some contraction U](goal) satisfies U|T| = T and U†T = |T|. -/
lemma exists_polar (T : H →L[ℂ] H) :
    ∃ U : H →L[ℂ] H, ‖U‖ ≤ 1 ∧ U * absOp T = T ∧ star U * T = absOp T := by
  let K : Submodule ℂ H := (LinearMap.range (absOp T).toLinearMap).topologicalClosure
  have hK : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hK.completeSpace_coe
  let e : H →ₗ[ℂ] K := (absOp T).toLinearMap.codRestrict K fun x ↦
    Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  have he : DenseRange e := by
    intro y
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp y.2 ε hε
    exact ⟨e x, ⟨x, rfl⟩, hx⟩
  have hn (x : H) : ‖T x‖ ≤ 1 * ‖e x‖ := by
    rw [one_mul]
    exact (norm_absOp_apply T x).ge
  let V : K →L[ℂ] H := T.toLinearMap.extendOfNorm e
  have hV (x : H) : V (e x) = T x := LinearMap.extendOfNorm_eq he ⟨1, hn⟩ x
  have hVn : ‖V‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le he zero_le_one hn
  let U : H →L[ℂ] H := V.comp K.orthogonalProjectionOnto
  have hU : ‖U‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_one₀ hVn (norm_nonneg _) (K.orthogonalProjectionOnto_norm_le)
  have h1 (x : H) : U (absOp T x) = T x := by
    have h2 : K.orthogonalProjectionOnto (absOp T x) = e x :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e x)
    change V (K.orthogonalProjectionOnto (absOp T x)) = T x
    rw [h2, hV]
  refine ⟨U, hU, ContinuousLinearMap.ext h1, ContinuousLinearMap.ext fun x ↦ ?_⟩
  change star U (T x) = absOp T x
  rw [← h1]
  exact adjoint_apply_self_of_norm_eq hU (by rw [h1, norm_absOp_apply])

omit [CompleteSpace H] in
/-- [Pythagoras' identity](goal) for finite combinations of [an orthonormal family](hyp:hb). -/
lemma norm_sq_sum_smul {ι : Type*} {b : ι → H} (hb : Orthonormal ℂ b) (c : ι → ℂ) (F : Finset ι) :
    ‖∑ i ∈ F, c i • b i‖ ^ 2 = ∑ i ∈ F, ‖c i‖ ^ 2 := by
  have h1 := hb.inner_sum c c F
  rw [inner_self_eq_norm_sq_to_K] at h1
  simp only [Complex.conj_mul'] at h1
  refine Complex.ofReal_injective ?_
  push_cast
  exact h1

/-! ### The trace of a product of two Hilbert–Schmidt operators -/

variable [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H)

namespace HilbertSchmidtIdeal

lemma basisSum_ne_top {ι : Type*} (b : HilbertBasis ι ℂ H) (x : hs.Space) :
    basisSum b (hs.toOperator x) ≠ ⊤ :=
  ((hs.member_iff _).mp ((hs.range_iff _).mpr ⟨x, rfl⟩)).basisSum_ne_top b

lemma norm_sq {ι : Type u} (b : HilbertBasis ι ℂ H) (x : hs.Space) :
    ‖x‖ ^ 2 = (basisSum b (hs.toOperator x)).toReal := by
  rw [hs.norm_sq_eq_tsum ι b, tsum_norm_sq_eq_toReal]

/-- [An operator with a finite square sum](hyp:hT) [comes from the ideal](goal). -/
lemma exists_eq {ι : Type u} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H} (hT : basisSum b T ≠ ⊤) :
    ∃ x : hs.Space, hs.toOperator x = T :=
  (hs.range_iff T).mp ((hs.member_iff T).mpr ⟨ι, b, (basisSum_ne_top_iff b T).mp hT⟩)

/-- Evaluation on [a Hilbert basis](hyp:b), as [a linear isometry into the ℓ² sum](goal). -/
def toFamily {ι : Type u} (b : HilbertBasis ι ℂ H) : hs.Space →ₗᵢ[ℂ] HSFamily b where
  toFun x := familyOf b (hs.toOperator x) (hs.basisSum_ne_top b x)
  map_add' x y := lp.ext (funext fun i ↦ by
    change hs.toOperator (x + y) (b i) = hs.toOperator x (b i) + hs.toOperator y (b i)
    rw [map_add, add_apply])
  map_smul' c x := lp.ext (funext fun i ↦ by
    change hs.toOperator (c • x) (b i) = c • hs.toOperator x (b i)
    rw [map_smul, smul_apply])
  norm_map' x := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    change ‖familyOf b (hs.toOperator x) (hs.basisSum_ne_top b x)‖ ^ 2 = _
    rw [norm_sq_eq_toReal, hsOperator_familyOf, hs.norm_sq b]

/-- [The inner product of two Hilbert–Schmidt operators](hyp:x,y) [is the sum of the inner products
over any Hilbert basis](goal). -/
lemma hasSum_inner {ι : Type u} (b : HilbertBasis ι ℂ H) (x y : hs.Space) :
    HasSum (fun i ↦ ⟪hs.toOperator x (b i), hs.toOperator y (b i)⟫_ℂ) ⟪x, y⟫_ℂ := by
  rw [← (hs.toFamily b).inner_map_map]
  exact lp.hasSum_inner (𝕜 := ℂ) (hs.toFamily b x) (hs.toFamily b y)

lemma norm_adjoint (x : hs.Space) : ‖hs.adjoint x‖ = ‖x‖ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [hs.norm_sq b, hs.norm_sq b, hs.adjoint_operator, ContinuousLinearMap.star_eq_adjoint,
    basisSum_adjoint b b]

lemma adjoint_add (x y : hs.Space) : hs.adjoint (x + y) = hs.adjoint x + hs.adjoint y :=
  hs.injective (by simp only [hs.adjoint_operator, map_add, star_add])

lemma adjoint_smul (c : ℂ) (x : hs.Space) :
    hs.adjoint (c • x) = (starRingEnd ℂ) c • hs.adjoint x :=
  hs.injective (by simp only [hs.adjoint_operator, map_smul, star_smul]; rfl)

lemma adjoint_adjoint (x : hs.Space) : hs.adjoint (hs.adjoint x) = x :=
  hs.injective (by simp only [hs.adjoint_operator, star_star])

/-- [The adjoint](hyp:x,y) [reverses the inner product](goal). -/
lemma inner_adjoint_adjoint (x y : hs.Space) : ⟪hs.adjoint x, hs.adjoint y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have h1 (c : ℂ) : ‖hs.adjoint x + c • hs.adjoint y‖ = ‖x + (starRingEnd ℂ) c • y‖ := by
    rw [← hs.norm_adjoint (x + _), adjoint_add, adjoint_smul, Complex.conj_conj]
  have h2 (c : ℂ) : RCLike.re ⟪hs.adjoint x, c • hs.adjoint y⟫_ℂ =
      RCLike.re ⟪x, (starRingEnd ℂ) c • y⟫_ℂ := by
    have h3 := congrArg (· ^ 2) (h1 c)
    simp only [@norm_add_sq ℂ, norm_smul, RCLike.norm_conj, hs.norm_adjoint] at h3
    linarith
  have h3 := h2 1
  have h4 := h2 Complex.I
  rw [← inner_conj_symm y x]
  refine Complex.ext ?_ ?_
  · rw [Complex.conj_re]
    simpa using h3
  · simp only [inner_smul_right, Complex.conj_I, RCLike.re_eq_complex_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] at h4
    rw [Complex.conj_im]
    linarith

/-- [Left multiplication](hyp:A) [is adjoint to left multiplication by the adjoint](goal). -/
lemma inner_leftMultiply (A : H →L[ℂ] H) (x y : hs.Space) :
    ⟪hs.leftMultiply A x, y⟫_ℂ = ⟪x, hs.leftMultiply (star A) y⟫_ℂ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  refine (hs.hasSum_inner b _ _).unique ((hs.hasSum_inner b _ _).congr_fun ?_)
  intro i
  rw [hs.leftMultiply_operator, hs.leftMultiply_operator, ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.adjoint_inner_right A _ _).symm

/-- For [two Hilbert–Schmidt operators](hyp:x,y) [the diagonal sum of the product xy converges to
⟨x†, y⟩](goal). -/
lemma hasSum_diag {ι : Type u} (b : HilbertBasis ι ℂ H) (x y : hs.Space) :
    HasSum (fun i ↦ ⟪b i, hs.toOperator x (hs.toOperator y (b i))⟫_ℂ) ⟪hs.adjoint x, y⟫_ℂ := by
  refine (hs.hasSum_inner b (hs.adjoint x) y).congr_fun fun i ↦ ?_
  rw [hs.adjoint_operator, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

end HilbertSchmidtIdeal

/-! ### The space of trace-class operators -/

/-- The span of the products of two Hilbert–Schmidt operators. -/
def traceSubmodule : Submodule ℂ (H →L[ℂ] H) :=
  Submodule.span ℂ (Set.range fun p : hs.Space × hs.Space ↦
    (hs.toOperator p.1).comp (hs.toOperator p.2))

variable {hs} in
lemma mul_mem_traceSubmodule (x y : hs.Space) :
    hs.toOperator x * hs.toOperator y ∈ traceSubmodule hs := Submodule.subset_span ⟨(x, y), rfl⟩

lemma isTraceClass_iff (T : H →L[ℂ] H) : IsTraceClass hs T ↔ T ∈ traceSubmodule hs := by
  constructor
  · rintro ⟨n, f, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ mul_mem_traceSubmodule _ _
  · intro hT
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨p, rfl⟩ := hT
      exact ⟨1, fun _ ↦ p, by simp⟩
    | zero => exact ⟨0, fun i ↦ i.elim0, by simp⟩
    | add S T _ _ hS hT =>
      obtain ⟨m, f, rfl⟩ := hS
      obtain ⟨n, g, rfl⟩ := hT
      refine ⟨m + n, Fin.append f g, ?_⟩
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
    | smul c T _ hT =>
      obtain ⟨n, f, rfl⟩ := hT
      refine ⟨n, fun i ↦ (c • (f i).1, (f i).2), ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, ContinuousLinearMap.smul_comp]

/-- [An induction principle for trace-class operators](goal): it suffices to treat products, zero
and sums. -/
lemma traceSubmodule_induction {P : ∀ T : H →L[ℂ] H, T ∈ traceSubmodule hs → Prop}
    (h0 : P 0 (Submodule.zero_mem _))
    (hadd : ∀ S T hS hT, P S hS → P T hT → P (S + T) (Submodule.add_mem _ hS hT))
    (hmul : ∀ x y : hs.Space,
      P (hs.toOperator x * hs.toOperator y) (mul_mem_traceSubmodule x y)) {T : H →L[ℂ] H}
    (hT : T ∈ traceSubmodule hs) : P T hT := by
  obtain ⟨n, f, rfl⟩ := (isTraceClass_iff hs T).mpr hT
  have h1 : ∀ s : Finset (Fin n),
      ∃ h, P (∑ i ∈ s, (hs.toOperator (f i).1).comp (hs.toOperator (f i).2)) h := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      obtain ⟨h2, h3⟩ := ih
      exact ⟨_, hadd _ _ _ h2 (hmul (f i).1 (f i).2) h3⟩
  exact (h1 Finset.univ).choose_spec

lemma mul_left_mem (A : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : T ∈ traceSubmodule hs) :
    A * T ∈ traceSubmodule hs := by
  induction hT using traceSubmodule_induction with
  | h0 => rw [mul_zero]; exact Submodule.zero_mem _
  | hadd S T hS' hT' hS hT => rw [mul_add]; exact Submodule.add_mem _ hS hT
  | hmul x y =>
    have h1 : A * (hs.toOperator x * hs.toOperator y) =
        hs.toOperator (hs.leftMultiply A x) * hs.toOperator y := by
      rw [hs.leftMultiply_operator, ← mul_assoc]
      rfl
    rw [h1]
    exact mul_mem_traceSubmodule _ _

lemma mul_right_mem (A : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : T ∈ traceSubmodule hs) :
    T * A ∈ traceSubmodule hs := by
  induction hT using traceSubmodule_induction with
  | h0 => rw [zero_mul]; exact Submodule.zero_mem _
  | hadd S T hS' hT' hS hT => rw [add_mul]; exact Submodule.add_mem _ hS hT
  | hmul x y =>
    have h1 : hs.toOperator x * hs.toOperator y * A =
        hs.toOperator x * hs.toOperator (hs.rightMultiply y A) := by
      rw [hs.rightMultiply_operator, mul_assoc]
      rfl
    rw [h1]
    exact mul_mem_traceSubmodule _ _

lemma star_mem_traceSubmodule {T : H →L[ℂ] H} (hT : T ∈ traceSubmodule hs) :
    star T ∈ traceSubmodule hs := by
  induction hT using traceSubmodule_induction with
  | h0 => rw [star_zero]; exact Submodule.zero_mem _
  | hadd S T hS' hT' hS hT => rw [star_add]; exact Submodule.add_mem _ hS hT
  | hmul x y =>
    rw [star_mul, ← hs.adjoint_operator, ← hs.adjoint_operator]
    exact mul_mem_traceSubmodule _ _

/-- A Hilbert basis used in the definition of the trace. -/
def refBasis (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    HilbertBasis (exists_hilbertBasis ℂ H).choose ℂ H :=
  (exists_hilbertBasis ℂ H).choose_spec.choose

/-- The diagonal sum of an operator over a Hilbert basis. -/
def diagSum {ι : Type*} (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : ℂ := ∑' i, ⟪b i, T (b i)⟫_ℂ

lemma summable_diag {ι : Type u} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
    (hT : T ∈ traceSubmodule hs) : Summable fun i ↦ ⟪b i, T (b i)⟫_ℂ := by
  induction hT using traceSubmodule_induction with
  | h0 => simp
  | hadd S T hS' hT' hS hT =>
    simpa only [add_apply, inner_add_right] using hS.add hT
  | hmul x y => exact (hs.hasSum_diag b x y).summable

lemma diagSum_add {ι : Type u} (b : HilbertBasis ι ℂ H) {S T : H →L[ℂ] H}
    (hS : S ∈ traceSubmodule hs) (hT : T ∈ traceSubmodule hs) :
    diagSum b (S + T) = diagSum b S + diagSum b T := by
  unfold diagSum
  rw [← (summable_diag hs b hS).tsum_add (summable_diag hs b hT)]
  exact tsum_congr fun i ↦ by rw [add_apply, inner_add_right]

omit [CompleteSpace H] [SecondCountableTopology H] in
lemma diagSum_smul {ι : Type*} (b : HilbertBasis ι ℂ H) (c : ℂ) (T : H →L[ℂ] H) :
    diagSum b (c • T) = c * diagSum b T := by
  unfold diagSum
  rw [← tsum_mul_left]
  exact tsum_congr fun i ↦ by rw [smul_apply, inner_smul_right]

lemma diagSum_mul {ι : Type u} (b : HilbertBasis ι ℂ H) (x y : hs.Space) :
    diagSum b (hs.toOperator x * hs.toOperator y) = ⟪hs.adjoint x, y⟫_ℂ :=
  (hs.hasSum_diag b x y).tsum_eq

/-- [The trace](hyp:hT) [does not depend on the basis](goal). -/
lemma diagSum_congr {ι κ : Type u} (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    {T : H →L[ℂ] H} (hT : T ∈ traceSubmodule hs) : diagSum b T = diagSum c T := by
  induction hT using traceSubmodule_induction with
  | h0 => simp [diagSum]
  | hadd S T hS' hT' hS hT => rw [diagSum_add hs b hS' hT', diagSum_add hs c hS' hT', hS, hT]
  | hmul x y => rw [diagSum_mul, diagSum_mul]

lemma diagSum_mul_comm {ι : Type u} (b : HilbertBasis ι ℂ H) (x y : hs.Space) :
    diagSum b (hs.toOperator x * hs.toOperator y) =
      diagSum b (hs.toOperator y * hs.toOperator x) := by
  rw [diagSum_mul, diagSum_mul, ← hs.inner_adjoint_adjoint y (hs.adjoint x), hs.adjoint_adjoint]

/-- [The trace](hyp:hT) [is invariant under cyclic permutations with a bounded operator](goal). -/
lemma diagSum_cyclic {ι : Type u} (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) {T : H →L[ℂ] H}
    (hT : T ∈ traceSubmodule hs) : diagSum b (A * T) = diagSum b (T * A) := by
  induction hT using traceSubmodule_induction with
  | h0 => rw [mul_zero, zero_mul]
  | hadd S T hS' hT' hS hT =>
    rw [mul_add, add_mul, diagSum_add hs b (mul_left_mem hs A hS') (mul_left_mem hs A hT'),
      diagSum_add hs b (mul_right_mem hs A hS') (mul_right_mem hs A hT'), hS, hT]
  | hmul x y =>
    have h1 : A * (hs.toOperator x * hs.toOperator y) =
        hs.toOperator (hs.leftMultiply A x) * hs.toOperator y := by
      rw [hs.leftMultiply_operator, ← mul_assoc]
      rfl
    have h2 : hs.toOperator x * hs.toOperator y * A =
        hs.toOperator x * hs.toOperator (hs.rightMultiply y A) := by
      rw [hs.rightMultiply_operator, mul_assoc]
      rfl
    have h3 : hs.toOperator y * hs.toOperator (hs.leftMultiply A x) =
        hs.toOperator (hs.rightMultiply y A) * hs.toOperator x := by
      rw [hs.leftMultiply_operator, hs.rightMultiply_operator]
      rfl
    rw [h1, h2, diagSum_mul_comm hs b (hs.leftMultiply A x), h3, diagSum_mul_comm]

/-- For [two Hilbert–Schmidt operators](hyp:x,y), [|Tr(Axy)| ≤ ‖x‖ ‖y‖ ‖A‖](goal). -/
lemma norm_diagSum_mul_le {ι : Type u} (b : HilbertBasis ι ℂ H) (x y : hs.Space)
    (A : H →L[ℂ] H) :
    ‖diagSum b (A * (hs.toOperator x * hs.toOperator y))‖ ≤ ‖x‖ * ‖y‖ * ‖A‖ := by
  have h1 : A * (hs.toOperator x * hs.toOperator y) =
      hs.toOperator (hs.leftMultiply A x) * hs.toOperator y := by
    rw [hs.leftMultiply_operator, ← mul_assoc]
    rfl
  rw [h1, diagSum_mul]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hs.norm_adjoint]
  calc ‖hs.leftMultiply A x‖ * ‖y‖ ≤ ‖A‖ * ‖x‖ * ‖y‖ := by gcongr; exact hs.leftMultiply_bound A x
    _ = ‖x‖ * ‖y‖ * ‖A‖ := by ring

lemma exists_diagSum_bound {ι : Type u} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
    (hT : T ∈ traceSubmodule hs) : ∃ C, ∀ A : H →L[ℂ] H, ‖diagSum b (A * T)‖ ≤ C * ‖A‖ := by
  induction hT using traceSubmodule_induction with
  | h0 => exact ⟨0, fun A ↦ by simp [diagSum]⟩
  | hadd S T hS' hT' hS hT =>
    obtain ⟨C, hC⟩ := hS
    obtain ⟨D, hD⟩ := hT
    refine ⟨C + D, fun A ↦ ?_⟩
    rw [mul_add, diagSum_add hs b (mul_left_mem hs A hS') (mul_left_mem hs A hT'), add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC A) (hD A))
  | hmul x y => exact ⟨‖x‖ * ‖y‖, norm_diagSum_mul_le hs b x y⟩

/-- The space of trace-class operators. -/
def TraceSpace : Type u := traceSubmodule hs

instance : AddCommGroup (TraceSpace hs) := inferInstanceAs (AddCommGroup (traceSubmodule hs))
instance : Module ℂ (TraceSpace hs) := inferInstanceAs (Module ℂ (traceSubmodule hs))

variable {hs}

/-- The operator of an element of the trace class. -/
def TraceSpace.op (T : TraceSpace hs) : H →L[ℂ] H := T.1

@[simp] lemma TraceSpace.op_zero : (0 : TraceSpace hs).op = 0 := rfl
@[simp] lemma TraceSpace.op_add (S T : TraceSpace hs) : (S + T).op = S.op + T.op := rfl
@[simp] lemma TraceSpace.op_sub (S T : TraceSpace hs) : (S - T).op = S.op - T.op := rfl
@[simp] lemma TraceSpace.op_smul (c : ℂ) (T : TraceSpace hs) : (c • T).op = c • T.op := rfl

lemma TraceSpace.op_mem (T : TraceSpace hs) : T.op ∈ traceSubmodule hs := T.2

lemma TraceSpace.op_injective : Function.Injective (TraceSpace.op (hs := hs)) :=
  Subtype.val_injective

/-- The trace-class element of [an operator in the span](hyp:hT). -/
def TraceSpace.mk {T : H →L[ℂ] H} (hT : T ∈ traceSubmodule hs) : TraceSpace hs := ⟨T, hT⟩

@[simp]
lemma TraceSpace.op_mk {T : H →L[ℂ] H} (hT : T ∈ traceSubmodule hs) :
    (TraceSpace.mk hT).op = T := rfl

variable (hs) in
/-- The functional A ↦ Tr(AT) on the bounded operators, depending linearly on [T](goal). -/
def traceFunctional : TraceSpace hs →ₗ[ℂ] ((H →L[ℂ] H) →L[ℂ] ℂ) where
  toFun T := LinearMap.mkContinuousOfExistsBound
    { toFun := fun A ↦ diagSum (refBasis H) (A * T.op)
      map_add' := fun A B ↦ by
        rw [add_mul, diagSum_add hs _ (mul_left_mem hs A T.op_mem) (mul_left_mem hs B T.op_mem)]
      map_smul' := fun c A ↦ by rw [smul_mul_assoc, diagSum_smul]; rfl }
    (exists_diagSum_bound hs _ T.op_mem)
  map_add' S T := by
    ext A
    change diagSum _ (A * (S + T).op) = diagSum _ (A * S.op) + diagSum _ (A * T.op)
    rw [TraceSpace.op_add, mul_add,
      diagSum_add hs _ (mul_left_mem hs A S.op_mem) (mul_left_mem hs A T.op_mem)]
  map_smul' c T := by
    ext A
    change diagSum _ (A * (c • T).op) = c * diagSum _ (A * T.op)
    rw [TraceSpace.op_smul, mul_smul_comm, diagSum_smul]

lemma traceFunctional_apply (T : TraceSpace hs) (A : H →L[ℂ] H) :
    traceFunctional hs T A = diagSum (refBasis H) (A * T.op) := rfl

omit [CompleteSpace H] [SecondCountableTopology H] in
/-- The diagonal sum of [the rank-one operator x ↦ ⟨v, x⟩ u](hyp:u,v) is [⟨v, u⟩](goal). -/
lemma diagSum_rankOne {ι : Type*} (b : HilbertBasis ι ℂ H) (u v : H) :
    diagSum b (InnerProductSpace.rankOne ℂ u v) = ⟪v, u⟫_ℂ := by
  unfold diagSum
  simp only [InnerProductSpace.rankOne_apply, inner_smul_right]
  exact b.tsum_inner_mul_inner _ _

/-- [The trace of an operator of rank one](hyp:u,v) times [T](hyp:T) [is a matrix coefficient of
T](goal). -/
lemma traceFunctional_rankOne (T : TraceSpace hs) (u v : H) :
    traceFunctional hs T (InnerProductSpace.rankOne ℂ u v) = ⟪v, T.op u⟫_ℂ := by
  rw [traceFunctional_apply]
  have h1 : InnerProductSpace.rankOne ℂ u v * T.op =
      InnerProductSpace.rankOne ℂ u (star T.op v) := by
    ext x
    rw [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h2 : ⟪v, T.op u⟫_ℂ = ⟪star T.op v, u⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [h1, h2, diagSum_rankOne]

lemma traceFunctional_injective : Function.Injective (traceFunctional hs) := by
  rw [injective_iff_map_eq_zero]
  intro T hT
  refine TraceSpace.op_injective (ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_)
  rw [← traceFunctional_rankOne, hT]
  simp

instance : NormedAddCommGroup (TraceSpace hs) :=
  NormedAddCommGroup.induced _ _ (traceFunctional hs) traceFunctional_injective

instance : NormedSpace ℂ (TraceSpace hs) := NormedSpace.induced _ _ _ (traceFunctional hs)

lemma TraceSpace.norm_def (T : TraceSpace hs) : ‖T‖ = ‖traceFunctional hs T‖ := rfl

lemma TraceSpace.norm_le {T : TraceSpace hs} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ A : H →L[ℂ] H, ‖diagSum (refBasis H) (A * T.op)‖ ≤ C * ‖A‖) : ‖T‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC h

lemma TraceSpace.norm_diagSum_le (T : TraceSpace hs) (A : H →L[ℂ] H) :
    ‖diagSum (refBasis H) (A * T.op)‖ ≤ ‖T‖ * ‖A‖ := (traceFunctional hs T).le_opNorm A

/-- [The operator norm](hyp:T) [is at most the trace norm](goal). -/
lemma TraceSpace.norm_op_le (T : TraceSpace hs) : ‖T.op‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  by_cases h0 : T.op u = 0
  · rw [h0, norm_zero]; positivity
  have h1 := (traceFunctional hs T).le_opNorm (InnerProductSpace.rankOne ℂ u (T.op u))
  rw [traceFunctional_rankOne, InnerProductSpace.norm_rankOne, inner_self_eq_norm_sq_to_K,
    ← TraceSpace.norm_def, norm_pow, RCLike.norm_ofReal, abs_norm, sq, ← mul_assoc] at h1
  exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr h0)

/-! ### The trace norm of the absolute value -/

omit [SecondCountableTopology H] in
/-- For [a positive operator](hyp:hS), [the squares of √S bᵢ are the diagonal entries of S](goal).
-/
lemma norm_sqrt_apply_sq {S : H →L[ℂ] H} (hS : 0 ≤ S) (x : H) :
    ((‖CFC.sqrt S x‖ ^ 2 : ℝ) : ℂ) = ⟪x, S x⟫_ℂ := by
  have h1 : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS
  conv_rhs => rw [← h1, mul_apply_eq_comp, ← inner_apply_of_nonneg (CFC.sqrt_nonneg S)]
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

variable (hs) in
/-- If [the finite diagonal sums of a positive operator](hyp:hS,h) are bounded by C, then [the
operator is √S √S for a Hilbert–Schmidt operator √S with ‖√S‖² ≤ C](goal). -/
lemma exists_sqrt_of_sum_le {ι : Type u} (b : HilbertBasis ι ℂ H) {S : H →L[ℂ] H} (hS : 0 ≤ S)
    {C : ℝ} (h : ∀ F : Finset ι, ‖∑ i ∈ F, ⟪b i, S (b i)⟫_ℂ‖ ≤ C) :
    ∃ r : hs.Space, hs.toOperator r = CFC.sqrt S ∧ ‖r‖ ^ 2 ≤ C := by
  have h1 (F : Finset ι) : ∑ i ∈ F, ‖CFC.sqrt S (b i)‖ ^ 2 ≤ C := by
    refine le_trans (le_of_eq ?_) (h F)
    rw [← Finset.sum_congr rfl fun i _ ↦ norm_sqrt_apply_sq hS (b i), ← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  have h2 := summable_of_sum_le (fun i ↦ sq_nonneg _) h1
  obtain ⟨r, hr⟩ := hs.exists_eq b ((basisSum_ne_top_iff b _).mpr h2)
  refine ⟨r, hr, ?_⟩
  rw [hs.norm_sq_eq_tsum ι b, hr]
  exact h2.tsum_le_of_sum_le h1

variable (hs) in
/-- **Lower semicontinuity of the trace norm**: if [all finite sums Σ ⟨V bᵢ, S bᵢ⟩ with a
contraction V](hyp:h) are bounded by C, then [S is trace class with norm at most C](goal). -/
lemma exists_traceSpace_of_sum_le {S : H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ V : H →L[ℂ] H, ‖V‖ ≤ 1 → ∀ F : Finset (exists_hilbertBasis ℂ H).choose,
      ‖∑ i ∈ F, ⟪V (refBasis H i), S (refBasis H i)⟫_ℂ‖ ≤ C) :
    ∃ T : TraceSpace hs, T.op = S ∧ ‖T‖ ≤ C := by
  obtain ⟨U, hU, h1, h2⟩ := exists_polar S
  obtain ⟨r, hr, hrC⟩ := exists_sqrt_of_sum_le hs (refBasis H) (absOp_nonneg S) (C := C) fun F ↦ by
    refine le_trans (le_of_eq ?_) (h U hU F)
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← h2, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have h3 : hs.toOperator r * hs.toOperator r = absOp S := by
    rw [hr]
    exact CFC.sqrt_mul_sqrt_self _ (absOp_nonneg S)
  have hS : S ∈ traceSubmodule hs := by
    rw [← h1, ← h3]
    exact mul_left_mem hs U (mul_mem_traceSubmodule r r)
  refine ⟨TraceSpace.mk hS, rfl, TraceSpace.norm_le hC fun A ↦ ?_⟩
  rw [TraceSpace.op_mk, ← h1, ← h3, ← mul_assoc]
  refine (norm_diagSum_mul_le hs _ r r _).trans ?_
  rw [← sq]
  refine mul_le_mul hrC ?_ (norm_nonneg _) hC
  exact (norm_mul_le A U).trans (mul_le_of_le_one_right (norm_nonneg A) hU)

/-- Finite sums Σ ⟨V bᵢ, T bᵢ⟩ with [a contraction](hyp:hV) are [bounded by the trace norm](goal).
-/
lemma TraceSpace.norm_sum_inner_le (T : TraceSpace hs) {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1)
    {ι : Type*} (b : HilbertBasis ι ℂ H) (F : Finset ι) :
    ‖∑ i ∈ F, ⟪V (b i), T.op (b i)⟫_ℂ‖ ≤ ‖T‖ := by
  let P : H →L[ℂ] H := ∑ i ∈ F, InnerProductSpace.rankOne ℂ (b i) (b i)
  let A : H →L[ℂ] H := P * star V
  have hA : A = ∑ i ∈ F, InnerProductSpace.rankOne ℂ (b i) (V (b i)) := by
    ext x
    simp only [A, P, mul_apply_eq_comp, sum_apply,
      InnerProductSpace.rankOne_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hP : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    simp only [P, sum_apply, InnerProductSpace.rankOne_apply]
    rw [norm_sq_sum_smul b.orthonormal]
    exact b.orthonormal.sum_inner_products_le x
  have h1 : traceFunctional hs T A = ∑ i ∈ F, ⟪V (b i), T.op (b i)⟫_ℂ := by
    rw [hA, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ traceFunctional_rankOne T _ _
  rw [← h1]
  refine ((traceFunctional hs T).le_opNorm A).trans ?_
  rw [← TraceSpace.norm_def]
  refine mul_le_of_le_one_right (norm_nonneg _) ((norm_mul_le _ _).trans ?_)
  rw [norm_star]
  exact mul_le_one₀ hP (norm_nonneg _) hV

/-- For [a trace-class operator](hyp:T) and [a Hilbert basis](hyp:b) [the absolute values of the
diagonal entries have finite sums bounded by the trace norm](goal). -/
lemma TraceSpace.sum_norm_diag_le (T : TraceSpace hs) {ι : Type*} (b : HilbertBasis ι ℂ H)
    (F : Finset ι) : ∑ i ∈ F, ‖⟪b i, T.op (b i)⟫_ℂ‖ ≤ ‖T‖ := by
  -- Phases of the diagonal entries.
  have hph (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * z = ‖z‖ := by
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, by simp, by simp⟩
    · have h0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
      refine ⟨(starRingEnd ℂ) z / ‖z‖, ?_, ?_⟩
      · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.mpr hz)]
      · rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self h0, mul_one]
  choose c hc1 hc2 using fun i ↦ hph ⟪b i, T.op (b i)⟫_ℂ
  let A : H →L[ℂ] H := ∑ i ∈ F, c i • InnerProductSpace.rankOne ℂ (b i) (b i)
  have hA : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    simp only [A, sum_apply, smul_apply,
      InnerProductSpace.rankOne_apply, smul_smul]
    rw [norm_sq_sum_smul b.orthonormal]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (b.orthonormal.sum_inner_products_le x)
    rw [norm_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hc1 i))
  have h1 : traceFunctional hs T A = ((∑ i ∈ F, ‖⟪b i, T.op (b i)⟫_ℂ‖ : ℝ) : ℂ) := by
    rw [map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, traceFunctional_rankOne, smul_eq_mul, hc2]
  have h2 := (traceFunctional hs T).le_opNorm A
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _),
    ← TraceSpace.norm_def] at h2
  exact h2.trans (mul_le_of_le_one_right (norm_nonneg _) hA)

/-- [The absolute value of a trace-class operator](hyp:T) [is trace class](goal). -/
lemma TraceSpace.absOp_mem (T : TraceSpace hs) : absOp T.op ∈ traceSubmodule hs := by
  obtain ⟨U, -, -, h2⟩ := exists_polar T.op
  rw [← h2]
  exact mul_left_mem hs _ T.op_mem

/-- [A positive trace-class operator](hyp:hS,hT) [is √S √S for a Hilbert–Schmidt operator √S whose
squared norm is the trace of S](goal). -/
lemma exists_sqrt {S : H →L[ℂ] H} (hS : 0 ≤ S) (hT : S ∈ traceSubmodule hs) :
    ∃ r : hs.Space, hs.toOperator r = CFC.sqrt S ∧ ‖r‖ ^ 2 = (diagSum (refBasis H) S).re := by
  have hsum := summable_diag hs (refBasis H) hT
  simp_rw [← norm_sqrt_apply_sq hS] at hsum
  have h2 := Complex.summable_ofReal.mp hsum
  obtain ⟨r, hr⟩ := hs.exists_eq (refBasis H) ((basisSum_ne_top_iff _ _).mpr h2)
  refine ⟨r, hr, ?_⟩
  unfold diagSum
  simp_rw [← norm_sqrt_apply_sq hS]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re, hs.norm_sq_eq_tsum _ (refBasis H), hr]

/-- **The trace norm** of [a trace-class operator](hyp:T) [is the trace of its absolute
value](goal). -/
lemma TraceSpace.norm_eq (T : TraceSpace hs) :
    ‖T‖ = (diagSum (refBasis H) (absOp T.op)).re := by
  obtain ⟨U, hU, h1, h2⟩ := exists_polar T.op
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr, hrn⟩ := exists_sqrt (absOp_nonneg T.op) T.absOp_mem
    have h3 : hs.toOperator r * hs.toOperator r = absOp T.op := by
      rw [hr]
      exact CFC.sqrt_mul_sqrt_self _ (absOp_nonneg _)
    rw [← hrn]
    refine TraceSpace.norm_le (sq_nonneg _) fun A ↦ ?_
    rw [← h1, ← h3, ← mul_assoc]
    refine (norm_diagSum_mul_le hs _ r r _).trans ?_
    rw [← sq]
    gcongr
    exact (norm_mul_le A U).trans (mul_le_of_le_one_right (norm_nonneg A) hU)
  · refine (Complex.re_le_norm _).trans ?_
    rw [← h2]
    refine (T.norm_diagSum_le (star U)).trans ?_
    rw [norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _) hU

/-! ### Completeness -/

/-- **The trace class is complete** for the trace norm. -/
instance : CompleteSpace (TraceSpace hs) := by
  refine Metric.complete_of_cauchySeq_tendsto fun T hT ↦ ?_
  -- The operators converge in the operator norm.
  have hop : CauchySeq fun n ↦ (T n).op := by
    rw [Metric.cauchySeq_iff] at hT ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hT ε hε
    refine ⟨N, fun m hm n hn ↦ lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [dist_eq_norm, dist_eq_norm, ← TraceSpace.op_sub]
    exact TraceSpace.norm_op_le _
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hop
  have hlim (V : H →L[ℂ] H) (F : Finset (exists_hilbertBasis ℂ H).choose) (R : H →L[ℂ] H) :
      Filter.Tendsto (fun n ↦ ‖∑ i ∈ F, ⟪V (refBasis H i), ((T n).op - R) (refBasis H i)⟫_ℂ‖)
        Filter.atTop (nhds ‖∑ i ∈ F, ⟪V (refBasis H i), (S - R) (refBasis H i)⟫_ℂ‖) := by
    refine (tendsto_finsetSum _ fun i _ ↦ ?_).norm
    refine Filter.Tendsto.inner tendsto_const_nhds ?_
    exact ((ContinuousLinearMap.apply ℂ H (refBasis H i)).continuous.tendsto _).comp
      (hS.sub_const R)
  -- The limit is trace class.
  obtain ⟨C, hC⟩ := hT.isBounded_range.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (T 0) ⟨0, rfl⟩)
  obtain ⟨L, hL, -⟩ := exists_traceSpace_of_sum_le hs (S := S) hC0 fun V hV F ↦ by
    have h1 := hlim V F 0
    simp only [sub_zero] at h1
    exact le_of_tendsto h1 (Filter.Eventually.of_forall fun n ↦
      ((T n).norm_sum_inner_le hV _ F).trans (hC _ ⟨n, rfl⟩))
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hT (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨D, hD, hDn⟩ := exists_traceSpace_of_sum_le hs (S := S - (T n).op) (half_pos hε).le
    fun V hV F ↦ by
      refine le_of_tendsto (hlim V F (T n).op) (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      have h2 := (T m - T n).norm_sum_inner_le hV (refBasis H) F
      rw [TraceSpace.op_sub] at h2
      refine h2.trans ?_
      rw [← dist_eq_norm]
      exact (hN m hm n hn).le
  have hDL : D = L - T n := TraceSpace.op_injective (by rw [hD, TraceSpace.op_sub, hL])
  rw [dist_comm, dist_eq_norm, ← hDL]
  linarith

/-! ### The ideal structure -/

/-- [The factorisation of a trace-class operator](hyp:T) [as a product of two Hilbert–Schmidt
operators whose norms multiply to at most the trace norm](goal). -/
lemma TraceSpace.exists_factorisation (T : TraceSpace hs) :
    ∃ x y : hs.Space, hs.toOperator x * hs.toOperator y = T.op ∧ ‖x‖ * ‖y‖ ≤ ‖T‖ := by
  obtain ⟨U, hU, h1, h2⟩ := exists_polar T.op
  obtain ⟨r, hr, hrn⟩ := exists_sqrt (absOp_nonneg T.op) T.absOp_mem
  have h3 : hs.toOperator r * hs.toOperator r = absOp T.op := by
    rw [hr]
    exact CFC.sqrt_mul_sqrt_self _ (absOp_nonneg _)
  refine ⟨hs.leftMultiply U r, r, ?_, ?_⟩
  · rw [hs.leftMultiply_operator, ← h1, ← h3, ← mul_assoc]
    rfl
  · rw [TraceSpace.norm_eq, ← hrn, sq]
    gcongr
    exact (hs.leftMultiply_bound U r).trans (mul_le_of_le_one_left (norm_nonneg r) hU)

/-- The product of [two Hilbert–Schmidt operators](hyp:x,y) as a trace-class operator. -/
def TraceSpace.prod (x y : hs.Space) : TraceSpace hs := TraceSpace.mk (mul_mem_traceSubmodule x y)

lemma TraceSpace.op_prod (x y : hs.Space) :
    (TraceSpace.prod x y).op = hs.toOperator x * hs.toOperator y := rfl

lemma TraceSpace.norm_prod_le (x y : hs.Space) : ‖TraceSpace.prod x y‖ ≤ ‖x‖ * ‖y‖ :=
  TraceSpace.norm_le (by positivity) (norm_diagSum_mul_le hs _ x y)

lemma TraceSpace.prod_sub_prod (x y x' y' : hs.Space) :
    TraceSpace.prod x y - TraceSpace.prod x' y' =
      TraceSpace.prod (x - x') y + TraceSpace.prod x' (y - y') := by
  refine TraceSpace.op_injective ?_
  simp only [map_sub, TraceSpace.op_sub, TraceSpace.op_add, TraceSpace.op_prod, sub_mul, mul_sub]
  abel

/-- Multiplication by [a Hilbert–Schmidt operator](hyp:y) from the right, as [a continuous linear
map into the trace class](goal). -/
def TraceSpace.prodRight (y : hs.Space) : hs.Space →L[ℂ] TraceSpace hs :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ TraceSpace.prod x y
      map_add' := fun x x' ↦ TraceSpace.op_injective (by
        simp only [map_add, TraceSpace.op_add, TraceSpace.op_prod, add_mul])
      map_smul' := fun c x ↦ TraceSpace.op_injective (by
        simp only [map_smul, TraceSpace.op_smul, TraceSpace.op_prod, smul_mul_assoc,
          RingHom.id_apply]) }
    ‖y‖ fun x ↦ (TraceSpace.norm_prod_le x y).trans_eq (mul_comm _ _)

/-- [The trace-class operators of finite rank are dense](goal). -/
lemma TraceSpace.finiteRank_dense : Dense {T : TraceSpace hs | IsFiniteRank T.op} := by
  intro T
  obtain ⟨x, y, hxy, -⟩ := T.exists_factorisation
  have hT : T = TraceSpace.prodRight y x := TraceSpace.op_injective hxy.symm
  rw [hT]
  refine map_mem_closure (TraceSpace.prodRight y).continuous (hs.finiteRank_dense x) ?_
  intro z hz
  have : FiniteDimensional ℂ (LinearMap.range (hs.toOperator z).toLinearMap) := hz
  refine Submodule.finiteDimensional_of_le
    (S₂ := LinearMap.range (hs.toOperator z).toLinearMap) ?_
  rintro _ ⟨h, rfl⟩
  exact ⟨hs.toOperator y h, rfl⟩

/-- The operator of a trace-class element as a continuous linear map. -/
def TraceSpace.opL : TraceSpace hs →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := TraceSpace.op, map_add' := TraceSpace.op_add, map_smul' := TraceSpace.op_smul }
    1 fun T ↦ by
    rw [one_mul]; exact T.norm_op_le

/-- The trace as a continuous functional. -/
def TraceSpace.traceL : TraceSpace hs →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ diagSum (refBasis H) T.op
      map_add' := fun S T ↦ by rw [TraceSpace.op_add, diagSum_add hs _ S.op_mem T.op_mem]
      map_smul' := fun c T ↦ by rw [TraceSpace.op_smul, diagSum_smul]; rfl }
    1 fun T ↦ by
      have h1 := T.norm_diagSum_le 1
      rw [one_mul] at h1
      rw [one_mul]
      exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)

lemma TraceSpace.traceL_apply (T : TraceSpace hs) :
    TraceSpace.traceL T = diagSum (refBasis H) T.op := rfl

/-- The product A T of [a bounded operator and a trace-class operator](hyp:A,T). -/
def TraceSpace.left (A : H →L[ℂ] H) (T : TraceSpace hs) : TraceSpace hs :=
  TraceSpace.mk (mul_left_mem hs A T.op_mem)

/-- The product T A of [a trace-class operator and a bounded operator](hyp:T,A). -/
def TraceSpace.right (T : TraceSpace hs) (A : H →L[ℂ] H) : TraceSpace hs :=
  TraceSpace.mk (mul_right_mem hs A T.op_mem)

lemma TraceSpace.norm_left_le (A : H →L[ℂ] H) (T : TraceSpace hs) :
    ‖TraceSpace.left A T‖ ≤ ‖A‖ * ‖T‖ := by
  refine TraceSpace.norm_le (by positivity) fun B ↦ ?_
  change ‖diagSum (refBasis H) (B * (A * T.op))‖ ≤ _
  rw [← mul_assoc]
  refine (T.norm_diagSum_le _).trans ?_
  calc ‖T‖ * ‖B * A‖ ≤ ‖T‖ * (‖B‖ * ‖A‖) := by gcongr; exact norm_mul_le B A
    _ = ‖A‖ * ‖T‖ * ‖B‖ := by ring

lemma TraceSpace.norm_right_le (T : TraceSpace hs) (A : H →L[ℂ] H) :
    ‖TraceSpace.right T A‖ ≤ ‖T‖ * ‖A‖ := by
  refine TraceSpace.norm_le (by positivity) fun B ↦ ?_
  change ‖diagSum (refBasis H) (B * (T.op * A))‖ ≤ _
  rw [← mul_assoc, ← diagSum_cyclic hs _ A (mul_left_mem hs B T.op_mem), ← mul_assoc]
  refine (T.norm_diagSum_le _).trans ?_
  calc ‖T‖ * ‖A * B‖ ≤ ‖T‖ * (‖A‖ * ‖B‖) := by gcongr; exact norm_mul_le A B
    _ = ‖T‖ * ‖A‖ * ‖B‖ := by ring

variable (hs) in
/-- **The trace-class ideal** over [the Hilbert–Schmidt operators](hyp:hs), with [the properties
listed in the interface](goal). -/
def traceClassIdeal : TraceClassIdeal H hs where
  Space := TraceSpace hs
  toOperator := TraceSpace.opL
  injective := TraceSpace.op_injective
  member := IsTraceClass hs
  member_iff _ := Iff.rfl
  range_iff T := (isTraceClass_iff hs T).trans
    ⟨fun h ↦ ⟨TraceSpace.mk h, rfl⟩, by rintro ⟨x, rfl⟩; exact x.op_mem⟩
  trace := TraceSpace.traceL
  adjoint T := TraceSpace.mk (star_mem_traceSubmodule hs T.op_mem)
  adjoint_operator _ := rfl
  leftMultiply := TraceSpace.left
  leftMultiply_operator _ _ := rfl
  leftMultiply_bound := TraceSpace.norm_left_le
  rightMultiply := TraceSpace.right
  rightMultiply_operator _ _ := rfl
  rightMultiply_bound := TraceSpace.norm_right_le
  product := TraceSpace.prod
  product_operator _ _ := rfl
  hilbertSchmidt_inner_trace x y := by
    rw [TraceSpace.traceL_apply, TraceSpace.op_prod, diagSum_mul, hs.adjoint_adjoint]
  trace_product_cyclic x y := diagSum_mul_comm hs _ x y
  trace_bounded_cyclic A T := diagSum_cyclic hs _ A T.op_mem
  trace_norm_bound T := by
    have h1 := T.norm_diagSum_le 1
    rw [one_mul] at h1
    exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
  absoluteValue T := TraceSpace.mk T.absOp_mem
  absoluteValue_operator _ := rfl
  trace_norm_eq_trace_absoluteValue T := T.norm_eq
  positiveSqrt T hT := (exists_sqrt hT T.op_mem).choose
  positiveSqrt_operator T hT := (exists_sqrt hT T.op_mem).choose_spec.1
  finiteRank_dense := TraceSpace.finiteRank_dense

/-! ### Uniqueness -/

namespace TraceClassIdeal

variable (tc : TraceClassIdeal H hs)

lemma op_mem (x : tc.Space) : tc.toOperator x ∈ traceSubmodule hs :=
  (isTraceClass_iff hs _).mp ((tc.member_iff _).mp ((tc.range_iff _).mpr ⟨x, rfl⟩))

/-- [An operator in the span](hyp:hT) [comes from the ideal](goal). -/
lemma exists_eq {T : H →L[ℂ] H} (hT : T ∈ traceSubmodule hs) :
    ∃ x : tc.Space, tc.toOperator x = T :=
  (tc.range_iff T).mp ((tc.member_iff T).mpr ((isTraceClass_iff hs T).mpr hT))

/-- [The trace](hyp:x) [is the diagonal sum over any Hilbert basis](goal). -/
lemma trace_eq_diagSum {ι : Type u} (b : HilbertBasis ι ℂ H) (x : tc.Space) :
    tc.trace x = diagSum b (tc.toOperator x) := by
  have h1 (T : H →L[ℂ] H) (hT : T ∈ traceSubmodule hs) :
      ∀ y : tc.Space, tc.toOperator y = T → tc.trace y = diagSum b T := by
    induction hT using traceSubmodule_induction with
    | h0 =>
      intro y hy
      have hy0 : y = 0 := tc.injective (by rw [hy, map_zero])
      rw [hy0, map_zero]
      simp [diagSum]
    | hadd S T hS' hT' hS hT =>
      intro y hy
      obtain ⟨y₁, h₁⟩ := tc.exists_eq hS'
      obtain ⟨y₂, h₂⟩ := tc.exists_eq hT'
      have hy' : y = y₁ + y₂ := tc.injective (by rw [hy, map_add, h₁, h₂])
      rw [hy', map_add, hS y₁ h₁, hT y₂ h₂, diagSum_add hs b hS' hT']
    | hmul x z =>
      intro y hy
      have hy' : y = tc.product x z := tc.injective (by rw [hy, tc.product_operator]; rfl)
      have h2 := tc.hilbertSchmidt_inner_trace (hs.adjoint x) z
      rw [hs.adjoint_adjoint] at h2
      rw [hy', ← h2, diagSum_mul]
  exact h1 _ (tc.op_mem x) x rfl

/-- [The norm of a trace-class operator](hyp:x) [is its trace norm](goal). -/
lemma norm_eq_traceNorm (x : tc.Space) : ‖x‖ = ‖TraceSpace.mk (tc.op_mem x)‖ := by
  rw [tc.trace_norm_eq_trace_absoluteValue, tc.trace_eq_diagSum (refBasis H),
    tc.absoluteValue_operator, TraceSpace.norm_eq, TraceSpace.op_mk]

/-- **Uniqueness of the trace class**: every ideal with the properties listed in the interface is
isometric to [the constructed one](goal), by the identity on operators. -/
def equivTraceSpace : tc.Space ≃ₗᵢ[ℂ] TraceSpace hs where
  toFun x := TraceSpace.mk (tc.op_mem x)
  map_add' x y := TraceSpace.op_injective (map_add tc.toOperator x y)
  map_smul' c x := TraceSpace.op_injective (map_smul tc.toOperator c x)
  invFun T := (tc.exists_eq T.op_mem).choose
  left_inv x := tc.injective (tc.exists_eq (tc.op_mem x)).choose_spec
  right_inv T := TraceSpace.op_injective (tc.exists_eq T.op_mem).choose_spec
  norm_map' x := (tc.norm_eq_traceNorm x).symm

lemma op_equivTraceSpace (x : tc.Space) : (tc.equivTraceSpace x).op = tc.toOperator x := rfl

end TraceClassIdeal

end Toolkit.Foundations.Operator.Schatten

end
