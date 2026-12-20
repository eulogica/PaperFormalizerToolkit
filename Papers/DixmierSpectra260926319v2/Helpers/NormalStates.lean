module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.Basic
public import Papers.DixmierSpectra260926319v2.Helpers.TraceData
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.Representation

/-!
# Mixed normal states as Hilbert--Schmidt vector states

This module proves the operator-ideal bridge used by the paper's common-state lemma: a positive
trace-one density has a unit Hilbert--Schmidt square root, and its normal functional is the vector
functional for the left Hilbert--Schmidt action. It does not yet construct the common cyclic GNS
subrepresentation or prove the amplification slice argument.
-/

@[expose] public section

noncomputable section

universe u

namespace Papers.DixmierSpectra260926319v2.Helpers.NormalStates

open Toolkit.Foundations.Operator.Schatten

/-- A rank-one operator belongs to the Hilbert--Schmidt ideal. -/
theorem rankOne_isHilbertSchmidt
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x η : H) : IsHilbertSchmidt (InnerProductSpace.rankOne ℂ x η) := by
  obtain ⟨ι, b, hb⟩ := exists_hilbertBasis ℂ H
  refine ⟨ι, b, ?_⟩
  have hcoeff : Summable fun i : ι ↦ ‖inner ℂ η (b i)‖ ^ 2 := by
    have h := b.orthonormal.inner_products_summable η
    simpa only [norm_inner_symm] using h
  simpa only [InnerProductSpace.rankOne_apply, norm_smul, mul_pow, mul_comm] using
    hcoeff.mul_left (‖x‖ ^ 2)

/-- The Hilbert--Schmidt representative of the rank-one operator `z ↦ ⟪η,z⟫ x`. -/
noncomputable def hsRankOne
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H) (x η : H) : hs.Space :=
  Classical.choose <|
    (hs.range_iff (InnerProductSpace.rankOne ℂ x η)).mp <|
      (hs.member_iff (InnerProductSpace.rankOne ℂ x η)).2 (rankOne_isHilbertSchmidt x η)

/-- The operator represented by `hsRankOne` is the corresponding mathlib rank-one operator. -/
theorem hsRankOne_operator
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H) (x η : H) :
    hs.toOperator (hsRankOne hs x η) = InnerProductSpace.rankOne ℂ x η :=
  Classical.choose_spec <|
    (hs.range_iff (InnerProductSpace.rankOne ℂ x η)).mp <|
      (hs.member_iff (InnerProductSpace.rankOne ℂ x η)).2 (rankOne_isHilbertSchmidt x η)

/-- The Hilbert--Schmidt norm of a rank-one operator is the product of the vector norms. -/
theorem hsRankOne_norm
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H) (x η : H) :
    ‖hsRankOne hs x η‖ = ‖x‖ * ‖η‖ := by
  obtain ⟨ι, b, hb⟩ := exists_hilbertBasis ℂ H
  have hcoeff : Summable fun i : ι ↦ ‖inner ℂ η (b i)‖ ^ 2 := by
    have h := b.orthonormal.inner_products_summable η
    simpa only [norm_inner_symm] using h
  have hcoeff_sum : ∑' i : ι, ‖inner ℂ η (b i)‖ ^ 2 = ‖η‖ ^ 2 := by
    calc
      ∑' i : ι, ‖inner ℂ η (b i)‖ ^ 2 =
          ∑' i : ι, ‖(b.repr η) i‖ ^ 2 := by
            apply tsum_congr
            intro i
            rw [b.repr_apply_apply, norm_inner_symm]
      _ = ‖b.repr η‖ ^ 2 := by
            symm
            simpa [Real.rpow_natCast] using
              (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr η))
      _ = ‖η‖ ^ 2 := by rw [b.repr.norm_map η]
  have hnorm_sq : ‖hsRankOne hs x η‖ ^ 2 = ‖x‖ ^ 2 * ‖η‖ ^ 2 := by
    calc
      ‖hsRankOne hs x η‖ ^ 2 =
          ∑' i : ι, ‖hs.toOperator (hsRankOne hs x η) (b i)‖ ^ 2 :=
            hs.norm_sq_eq_tsum ι b (hsRankOne hs x η)
      _ = ∑' i : ι, ‖x‖ ^ 2 * ‖inner ℂ η (b i)‖ ^ 2 := by
            apply tsum_congr
            intro i
            rw [hsRankOne_operator]
            simp [InnerProductSpace.rankOne_apply, norm_smul, mul_pow, mul_comm]
      _ = ‖x‖ ^ 2 * ‖η‖ ^ 2 := by
            rw [hcoeff.tsum_mul_left, hcoeff_sum]
  apply (sq_eq_sq₀ (norm_nonneg (hsRankOne hs x η))
    (mul_nonneg (norm_nonneg x) (norm_nonneg η))).mp
  simpa [mul_pow] using hnorm_sq

/-- The linear map sending `x` to the Hilbert--Schmidt rank-one operator `x ⊗ η`. -/
noncomputable def rankOneEmbeddingLinear
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H) (η : H) :
    H →ₗ[ℂ] hs.Space where
  toFun := fun x ↦ hsRankOne hs x η
  map_add' x y := by
    apply hs.injective
    calc
      hs.toOperator (hsRankOne hs (x + y) η) =
          InnerProductSpace.rankOne ℂ (x + y) η := hsRankOne_operator hs (x + y) η
      _ = InnerProductSpace.rankOne ℂ x η + InnerProductSpace.rankOne ℂ y η := by
          ext z
          simp [InnerProductSpace.rankOne_apply]
      _ = hs.toOperator (hsRankOne hs x η) + hs.toOperator (hsRankOne hs y η) := by
          rw [hsRankOne_operator, hsRankOne_operator]
      _ = hs.toOperator (hsRankOne hs x η + hsRankOne hs y η) := by rw [map_add]
  map_smul' c x := by
    apply hs.injective
    calc
      hs.toOperator (hsRankOne hs (c • x) η) =
          InnerProductSpace.rankOne ℂ (c • x) η := hsRankOne_operator hs (c • x) η
      _ = c • InnerProductSpace.rankOne ℂ x η := by
          ext z
          simp [InnerProductSpace.rankOne_apply, smul_smul]
      _ = hs.toOperator (c • hsRankOne hs x η) := by rw [map_smul, hsRankOne_operator]

/-- The rank-one embedding `x ↦ (z ↦ ⟪η,z⟫ x)` into the Hilbert--Schmidt ideal. -/
noncomputable def rankOneEmbedding
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H) (η : H) :
    H →L[ℂ] hs.Space :=
  (rankOneEmbeddingLinear hs η).mkContinuous ‖η‖ (by
    intro x
    change ‖hsRankOne hs x η‖ ≤ ‖η‖ * ‖x‖
    rw [hsRankOne_norm]
    rw [mul_comm])

/-- The embedding has the exact scaled-isometry norm formula. -/
theorem rankOneEmbedding_norm
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H) (η x : H) :
    ‖rankOneEmbedding hs η x‖ = ‖x‖ * ‖η‖ := by
  simpa [rankOneEmbedding, rankOneEmbeddingLinear] using hsRankOne_norm hs x η

/-- For a unit vector `η`, the rank-one embedding is an isometry. -/
theorem rankOneEmbedding_isometry
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H) (η : H)
    (hη : ‖η‖ = 1) : Isometry (rankOneEmbedding hs η) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, rankOneEmbedding_norm, hη, mul_one]

/-- A finite-rank bounded operator is a finite sum of Hilbert-space rank-one operators. -/
private theorem finiteRank_eq_sum_rankOne
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : BoundedOperator H) (hT : IsFiniteRank T) :
    ∃ (n : ℕ) (x y : Fin n → H),
      T = ∑ i, InnerProductSpace.rankOne ℂ (x i) (y i) := by
  classical
  let R : Submodule ℂ H := LinearMap.range T.toLinearMap
  letI : FiniteDimensional ℂ R := hT
  let b := stdOrthonormalBasis ℂ R
  have hrepr (z : H) :
      T z = ∑ i, InnerProductSpace.rankOne ℂ (b i : H) (T.adjoint (b i : H)) z := by
    let y : R := ⟨T z, LinearMap.mem_range_self T.toLinearMap z⟩
    have hsum : ∑ i, inner ℂ (b i) y • (b i : H) = T z := by
      simpa [y, Submodule.coe_inner] using
        congrArg (fun v : R ↦ (v : H)) (b.sum_repr' y)
    calc
      T z = ∑ i, inner ℂ (b i) y • (b i : H) := hsum.symm
      _ = ∑ i, InnerProductSpace.rankOne ℂ (b i : H) (T.adjoint (b i : H)) z := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [y, InnerProductSpace.rankOne_apply,
          ContinuousLinearMap.adjoint_inner_left, Submodule.coe_inner]
  refine ⟨Module.finrank ℂ R, (fun i ↦ (b i : H)),
    (fun i ↦ T.adjoint (b i : H)), ?_⟩
  ext z
  simpa using hrepr z

/-- Every finite-rank Hilbert--Schmidt operator lies in the span of the rank-one operators. -/
theorem finiteRank_mem_hsRankOneSpan
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H) (x : hs.Space)
    (hx : IsFiniteRank (hs.toOperator x)) :
    x ∈ Submodule.span ℂ
      (Set.range fun p : H × H ↦ hsRankOne hs p.1 p.2) := by
  classical
  obtain ⟨n, u, v, hdecomp⟩ := finiteRank_eq_sum_rankOne (hs.toOperator x) hx
  have hOp : hs.toOperator x = hs.toOperator (∑ i, hsRankOne hs (u i) (v i)) := by
    calc
      hs.toOperator x = ∑ i, InnerProductSpace.rankOne ℂ (u i) (v i) := hdecomp
      _ = ∑ i, hs.toOperator (hsRankOne hs (u i) (v i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hsRankOne_operator hs (u i) (v i)).symm
      _ = hs.toOperator (∑ i, hsRankOne hs (u i) (v i)) := by rw [map_sum]
  have hx_eq : x = ∑ i, hsRankOne hs (u i) (v i) := hs.injective hOp
  rw [hx_eq]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  exact Submodule.subset_span ⟨(u i, v i), rfl⟩

/-- Rank-one Hilbert--Schmidt operators have dense complex linear span. -/
theorem hsRankOne_span_dense
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H) :
    Dense (Submodule.span ℂ
      (Set.range fun p : H × H ↦ hsRankOne hs p.1 p.2) : Set hs.Space) := by
  apply Dense.mono
  · intro x hx
    exact finiteRank_mem_hsRankOneSpan hs x hx
  · exact hs.finiteRank_dense

/-- Evaluation at a vector is a bounded linear map on the Hilbert--Schmidt ideal. -/
noncomputable def hsEvaluateAt
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H) (ζ : H) :
    hs.Space →L[ℂ] H :=
  (ContinuousLinearMap.apply' H (RingHom.id ℂ) ζ).comp hs.toOperator

/-- Evaluating a Hilbert--Schmidt operator at `ζ` recovers its action on `ζ`. -/
@[simp] theorem hsEvaluateAt_apply
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H) (ζ : H) (x : hs.Space) :
    hsEvaluateAt hs ζ x = hs.toOperator x ζ := rfl

/-- A matrix slice of an intertwiner between two Hilbert--Schmidt ideals. -/
noncomputable def hsRankOneSlice
    {Hπ Hρ : Type u} [NormedAddCommGroup Hπ] [InnerProductSpace ℂ Hπ]
    [CompleteSpace Hπ] [SecondCountableTopology Hπ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℂ Hρ] [CompleteSpace Hρ]
    [SecondCountableTopology Hρ] (hsπ : HilbertSchmidtIdeal Hπ)
    (hsρ : HilbertSchmidtIdeal Hρ) (V : hsπ.Space →L[ℂ] hsρ.Space)
    (η : Hπ) (ζ : Hρ) : Hπ →L[ℂ] Hρ :=
  (hsEvaluateAt hsρ ζ).comp (V.comp (rankOneEmbedding hsπ η))

/-- Evaluating a slice at `x` is applying `V` to the rank-one operator and then evaluating. -/
@[simp] theorem hsRankOneSlice_apply
    {Hπ Hρ : Type u} [NormedAddCommGroup Hπ] [InnerProductSpace ℂ Hπ]
    [CompleteSpace Hπ] [SecondCountableTopology Hπ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℂ Hρ] [CompleteSpace Hρ]
    [SecondCountableTopology Hρ] (hsπ : HilbertSchmidtIdeal Hπ)
    (hsρ : HilbertSchmidtIdeal Hρ) (V : hsπ.Space →L[ℂ] hsρ.Space)
    (η x : Hπ) (ζ : Hρ) :
    hsRankOneSlice hsπ hsρ V η ζ x =
      hsρ.toOperator (V (hsRankOne hsπ x η)) ζ := rfl

/-- Left multiplication carries a rank-one Hilbert--Schmidt operator to the corresponding
rank-one operator with its first vector acted on. -/
theorem leftMultiply_hsRankOne
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H)
    (A : BoundedOperator H) (x η : H) :
    hs.leftMultiply A (hsRankOne hs x η) = hsRankOne hs (A x) η := by
  apply hs.injective
  calc
    hs.toOperator (hs.leftMultiply A (hsRankOne hs x η)) =
        A.comp (hs.toOperator (hsRankOne hs x η)) := hs.leftMultiply_operator A _
    _ = InnerProductSpace.rankOne ℂ (A x) η := by
      rw [hsRankOne_operator]
      ext z
      simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply]
      exact map_smul A (inner ℂ η z) x
    _ = hs.toOperator (hsRankOne hs (A x) η) :=
      (hsRankOne_operator hs (A x) η).symm

/-- Left multiplication by a bounded operator, with linearity transported through the
faithful Hilbert--Schmidt operator representation. -/
def leftMultiplyLinear
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H)
    (A : BoundedOperator H) : hs.Space →ₗ[ℂ] hs.Space where
  toFun := hs.leftMultiply A
  map_add' x y := by
    apply hs.injective
    calc
      hs.toOperator (hs.leftMultiply A (x + y)) =
          A.comp (hs.toOperator x) + A.comp (hs.toOperator y) := by
        rw [hs.leftMultiply_operator, map_add]
        ext z
        simp [ContinuousLinearMap.comp_apply]
      _ = hs.toOperator (hs.leftMultiply A x + hs.leftMultiply A y) := by
        rw [map_add, hs.leftMultiply_operator, hs.leftMultiply_operator]
  map_smul' c x := by
    apply hs.injective
    calc
      hs.toOperator (hs.leftMultiply A (c • x)) =
          c • A.comp (hs.toOperator x) := by
        rw [hs.leftMultiply_operator, map_smul]
        ext z
        simp [ContinuousLinearMap.comp_apply]
      _ = hs.toOperator (c • hs.leftMultiply A x) := by
        rw [map_smul, hs.leftMultiply_operator]

/-- The left action of a bounded operator on S2 as a continuous linear map. -/
noncomputable def leftMultiplyContinuous
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H)
    (A : BoundedOperator H) : hs.Space →L[ℂ] hs.Space :=
  (leftMultiplyLinear hs A).mkContinuous ‖A‖ (by
    intro x
    exact hs.leftMultiply_bound A x)

@[simp] theorem leftMultiplyContinuous_apply
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H)
    (A : BoundedOperator H) (x : hs.Space) :
    leftMultiplyContinuous hs A x = hs.leftMultiply A x := rfl

theorem leftMultiplyContinuous_comp
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H)
    (A B : BoundedOperator H) :
    leftMultiplyContinuous hs (A.comp B) =
      (leftMultiplyContinuous hs A).comp (leftMultiplyContinuous hs B) := by
  ext x
  apply hs.injective
  simp only [ContinuousLinearMap.comp_apply, leftMultiplyContinuous_apply,
    hs.leftMultiply_operator]
  exact ContinuousLinearMap.comp_assoc A B (hs.toOperator x)

theorem leftMultiplyContinuous_add
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H)
    (A B : BoundedOperator H) :
    leftMultiplyContinuous hs (A + B) =
      leftMultiplyContinuous hs A + leftMultiplyContinuous hs B := by
  ext x
  apply hs.injective
  calc
    hs.toOperator (leftMultiplyContinuous hs (A + B) x) =
        (A + B).comp (hs.toOperator x) := by
          rw [leftMultiplyContinuous_apply, hs.leftMultiply_operator]
    _ = A.comp (hs.toOperator x) + B.comp (hs.toOperator x) := by
          ext z
          simp [ContinuousLinearMap.comp_apply]
    _ = hs.toOperator (leftMultiplyContinuous hs A x + leftMultiplyContinuous hs B x) := by
          rw [map_add, leftMultiplyContinuous_apply, leftMultiplyContinuous_apply,
            hs.leftMultiply_operator, hs.leftMultiply_operator]

theorem leftMultiplyContinuous_smul
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H)
    (c : ℂ) (A : BoundedOperator H) :
    leftMultiplyContinuous hs (c • A) = c • leftMultiplyContinuous hs A := by
  ext x
  apply hs.injective
  calc
    hs.toOperator (leftMultiplyContinuous hs (c • A) x) =
        (c • A).comp (hs.toOperator x) := by
          rw [leftMultiplyContinuous_apply, hs.leftMultiply_operator]
    _ = c • A.comp (hs.toOperator x) := by
          ext z
          simp [ContinuousLinearMap.comp_apply]
    _ = hs.toOperator (c • leftMultiplyContinuous hs A x) := by
          rw [map_smul, leftMultiplyContinuous_apply, hs.leftMultiply_operator]

theorem leftMultiplyContinuous_star
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H)
    (tc : TraceClassIdeal H hs) (A : BoundedOperator H) :
    leftMultiplyContinuous hs (star A) =
      ContinuousLinearMap.adjoint (𝕜 := ℂ) (leftMultiplyContinuous hs A) := by
  ext x
  apply ext_inner_right ℂ
  intro y
  have hprod : tc.product (hs.adjoint (hs.leftMultiply (star A) x)) y =
      tc.product (hs.adjoint x) (hs.leftMultiply A y) := by
    apply tc.injective
    calc
      tc.toOperator (tc.product (hs.adjoint (hs.leftMultiply (star A) x)) y) =
          (star ((star A).comp (hs.toOperator x))).comp (hs.toOperator y) := by
            rw [tc.product_operator, hs.adjoint_operator, hs.leftMultiply_operator]
      _ = (star (hs.toOperator x)).comp (A.comp (hs.toOperator y)) := by
            have hstar : star ((star A).comp (hs.toOperator x)) =
                (star (hs.toOperator x)).comp A := by
              simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp]
            rw [hstar, ContinuousLinearMap.comp_assoc]
      _ = tc.toOperator (tc.product (hs.adjoint x) (hs.leftMultiply A y)) := by
            rw [tc.product_operator, hs.adjoint_operator, hs.leftMultiply_operator]
  calc
    inner ℂ (leftMultiplyContinuous hs (star A) x) y =
        tc.trace (tc.product (hs.adjoint (hs.leftMultiply (star A) x)) y) :=
          tc.hilbertSchmidt_inner_trace (hs.leftMultiply (star A) x) y
    _ = tc.trace (tc.product (hs.adjoint x) (hs.leftMultiply A y)) :=
          congrArg tc.trace hprod
    _ = inner ℂ x (leftMultiplyContinuous hs A y) :=
          (tc.hilbertSchmidt_inner_trace x (hs.leftMultiply A y)).symm
    _ = inner ℂ (ContinuousLinearMap.adjoint (𝕜 := ℂ)
        (leftMultiplyContinuous hs A) x) y := by
          rw [ContinuousLinearMap.adjoint_inner_left]

/-- The left action of a continuous Hilbert-space representation on its Hilbert--Schmidt
ideal, as a non-unital star-algebra representation. -/
noncomputable def leftS2Representation
    {A : Type u} [NonUnitalCStarAlgebra A]
    (π : Toolkit.Tricks.Analysis.Normed.IrreducibleRepresentation A)
    [SecondCountableTopology π.val.H]
    (hs : HilbertSchmidtIdeal π.val.H)
    (tc : TraceClassIdeal π.val.H hs) :
    A →⋆ₙₐ[ℂ] (hs.Space →L[ℂ] hs.Space) where
  toFun a := leftMultiplyContinuous hs (π.val.hom a)
  map_zero' := by
    ext x
    apply hs.injective
    rw [leftMultiplyContinuous_apply, hs.leftMultiply_operator, map_zero]
    simp
  map_add' a b := by
    rw [map_add, leftMultiplyContinuous_add]
  map_mul' a b := by
    rw [map_mul]
    exact leftMultiplyContinuous_comp hs (π.val.hom a) (π.val.hom b)
  map_smul' c a := by
    rw [map_smul, leftMultiplyContinuous_smul]
    simp
  map_star' a := by
    rw [map_star, leftMultiplyContinuous_star hs tc]
    simp [ContinuousLinearMap.star_eq_adjoint]

/-- If a map intertwines the left actions on two Hilbert--Schmidt ideals, every rank-one
matrix slice intertwines the corresponding bounded actions on the original Hilbert spaces. -/
theorem hsRankOneSlice_intertwines
    {Hπ Hρ : Type u} [NormedAddCommGroup Hπ] [InnerProductSpace ℂ Hπ]
    [CompleteSpace Hπ] [SecondCountableTopology Hπ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℂ Hρ] [CompleteSpace Hρ]
    [SecondCountableTopology Hρ] {α : Type*}
    (hsπ : HilbertSchmidtIdeal Hπ) (hsρ : HilbertSchmidtIdeal Hρ)
    (Aπ : α → BoundedOperator Hπ) (Aρ : α → BoundedOperator Hρ)
    (V : hsπ.Space →L[ℂ] hsρ.Space)
    (hV : ∀ a x, V (hsπ.leftMultiply (Aπ a) x) =
      hsρ.leftMultiply (Aρ a) (V x)) (η : Hπ) (ζ : Hρ) :
    ∀ a x, hsRankOneSlice hsπ hsρ V η ζ (Aπ a x) =
      Aρ a (hsRankOneSlice hsπ hsρ V η ζ x) := by
  intro a x
  rw [hsRankOneSlice_apply, hsRankOneSlice_apply]
  rw [← leftMultiply_hsRankOne hsπ (Aπ a) x η, hV]
  rw [hsρ.leftMultiply_operator]
  rfl

/-- A nonzero operator between Hilbert--Schmidt ideals has a nonzero rank-one matrix slice. -/
theorem exists_nonzero_hsRankOneSlice
    {Hπ Hρ : Type u} [NormedAddCommGroup Hπ] [InnerProductSpace ℂ Hπ]
    [CompleteSpace Hπ] [SecondCountableTopology Hπ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℂ Hρ] [CompleteSpace Hρ]
    [SecondCountableTopology Hρ] (hsπ : HilbertSchmidtIdeal Hπ)
    (hsρ : HilbertSchmidtIdeal Hρ) (V : hsπ.Space →L[ℂ] hsρ.Space) (hV : V ≠ 0) :
    ∃ η : Hπ, ∃ ζ : Hρ, hsRankOneSlice hsπ hsρ V η ζ ≠ 0 := by
  classical
  by_contra! hzero
  apply hV
  apply ContinuousLinearMap.ext_on (hsRankOne_span_dense hsπ)
  rintro z ⟨p, rfl⟩
  apply hsρ.injective
  ext ζ
  have hval := congrArg (fun f : Hπ →L[ℂ] Hρ ↦ f p.1) (hzero p.2 ζ)
  simpa using hval

/-- The canonical Palmer Schatten-2 specialization of the nonzero-slice lemma. -/
theorem exists_nonzero_schatten2_slice
    {Hπ Hρ : Type u} [NormedAddCommGroup Hπ] [InnerProductSpace ℂ Hπ]
    [CompleteSpace Hπ] [SecondCountableTopology Hπ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℂ Hρ] [CompleteSpace Hρ]
    [SecondCountableTopology Hρ]
    (V : Schatten2 Hπ →L[ℂ] Schatten2 Hρ) (hV : V ≠ 0) :
    ∃ η : Hπ, ∃ ζ : Hρ,
      hsRankOneSlice (hsData Hπ) (hsData Hρ) V η ζ ≠ 0 :=
  exists_nonzero_hsRankOneSlice (hsData Hπ) (hsData Hρ) V hV

/-- A positive trace-one density operator gives a unit Hilbert--Schmidt vector whose functional
for the left action is the original trace-class functional.

The Hilbert--Schmidt/trace identity used here is Palmer, vol. II, Theorem 9.1.35, Equation (42),
p. 835 (preview PDF p. 54). Palmer's convention is linear in the first variable; the displayed
Lean identity is rewritten to Mathlib's convention, linear in the second variable. -/
theorem density_root_vector_state
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H]
    (hs : HilbertSchmidtIdeal H) (tc : TraceClassIdeal H hs)
    (s : tc.Space) (hs_nonneg : 0 ≤ tc.toOperator s) (htrace : tc.trace s = 1) :
    ∃ r : hs.Space, ‖r‖ = 1 ∧
      ∀ A : BoundedOperator H,
        inner ℂ r (hs.leftMultiply A r) = tc.trace (tc.rightMultiply s A) := by
  let r : hs.Space := tc.positiveSqrt s hs_nonneg
  have hr : hs.toOperator r = CFC.sqrt (tc.toOperator s) :=
    tc.positiveSqrt_operator s hs_nonneg
  have hr_nonneg : 0 ≤ hs.toOperator r := by
    rw [hr]
    exact CFC.sqrt_nonneg _
  have hr_positive : (hs.toOperator r).IsPositive :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).mp hr_nonneg
  have hr_star : star (hs.toOperator r) = hs.toOperator r := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact hr_positive.isSelfAdjoint.adjoint_eq
  have hr_sq : (hs.toOperator r).comp (hs.toOperator r) = tc.toOperator s := by
    rw [hr]
    change CFC.sqrt (tc.toOperator s) * CFC.sqrt (tc.toOperator s) = tc.toOperator s
    exact CFC.sqrt_mul_sqrt_self _ hs_nonneg
  have hprod (A : BoundedOperator H) :
      tc.product (hs.leftMultiply A r) (hs.adjoint r) = tc.leftMultiply A s := by
    apply tc.injective
    calc
      tc.toOperator (tc.product (hs.leftMultiply A r) (hs.adjoint r)) =
          (A.comp (hs.toOperator r)).comp (star (hs.toOperator r)) := by
        rw [tc.product_operator, hs.leftMultiply_operator, hs.adjoint_operator]
      _ = A.comp ((hs.toOperator r).comp (hs.toOperator r)) := by
        rw [ContinuousLinearMap.comp_assoc, hr_star]
      _ = A.comp (tc.toOperator s) := by rw [hr_sq]
      _ = tc.toOperator (tc.leftMultiply A s) := by rw [tc.leftMultiply_operator]
  have hvec (A : BoundedOperator H) :
      inner ℂ r (hs.leftMultiply A r) = tc.trace (tc.rightMultiply s A) := by
    calc
      inner ℂ r (hs.leftMultiply A r) =
          tc.trace (tc.product (hs.adjoint r) (hs.leftMultiply A r)) :=
        tc.hilbertSchmidt_inner_trace r (hs.leftMultiply A r)
      _ = tc.trace (tc.product (hs.leftMultiply A r) (hs.adjoint r)) :=
        tc.trace_product_cyclic _ _
      _ = tc.trace (tc.leftMultiply A s) := congrArg tc.trace (hprod A)
      _ = tc.trace (tc.rightMultiply s A) := tc.trace_bounded_cyclic A s
  have hr_unit : inner ℂ r r = 1 := by
    calc
      inner ℂ r r = inner ℂ r (hs.leftMultiply 1 r) := by
        congr 1
        apply hs.injective
        rw [hs.leftMultiply_operator]
        simp [ContinuousLinearMap.one_def]
      _ = tc.trace (tc.rightMultiply s 1) := hvec 1
      _ = tc.trace s := by
        congr 1
        apply tc.injective
        rw [tc.rightMultiply_operator]
        simp [ContinuousLinearMap.one_def]
      _ = 1 := htrace
  have hr_norm_sq : ‖r‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa [inner_self_eq_norm_sq_to_K] using hr_unit
  have hr_norm : ‖r‖ = 1 := by
    nlinarith [norm_nonneg r]
  exact ⟨r, hr_norm, hvec⟩

/-- A separable C*-algebra has a second-countable representation space in every irreducible
Hilbert-space representation.

Irreducibility gives a nonzero vector, whose algebra orbit has dense linear span. The orbit is
the continuous image of the separable algebra, and its scalar span remains separable. Thus the
representation space is separable and its Hilbert metric topology is second countable. -/
theorem irreducible_representation_secondCountable
    {A : Type u} [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
    (π : Toolkit.Tricks.Analysis.Normed.HilbertRepresentation A)
    (hπ : π.IsIrreducible) : SecondCountableTopology π.H := by
  let π' : Toolkit.Tricks.Analysis.Normed.IrreducibleRepresentation A := ⟨π, hπ⟩
  obtain ⟨a, ha⟩ := hπ.1
  have hne : ∃ w : π.H, π.hom a w ≠ 0 := by
    by_contra! h
    apply ha
    ext w
    exact h w
  obtain ⟨w, hw⟩ := hne
  let v : π.H := π.hom a w
  have hv : v ≠ 0 := hw
  let S : Set π.H := Set.range (fun b : A ↦ π.hom b v)
  have hOrbitContinuous : Continuous (fun b : A ↦ π.hom b v) := by
    exact (ContinuousLinearMap.apply' π.H (RingHom.id ℂ) v).continuous.comp
      π.continuous_hom
  have hSpanSeparable :
      TopologicalSpace.IsSeparable (Submodule.span ℂ S : Set π.H) :=
    TopologicalSpace.IsSeparable.span (TopologicalSpace.isSeparable_range hOrbitContinuous)
  have hdense : Dense (Submodule.span ℂ S : Set π.H) := by
    exact π'.dense_orbit_span v hv
  have hHSeparable : TopologicalSpace.SeparableSpace π.H := by
    apply (TopologicalSpace.isSeparable_univ_iff).mp
    simpa [hdense.closure_eq] using hSpanSeparable.closure
  exact @UniformSpace.secondCountable_of_separable π.H inferInstance inferInstance hHSeparable

/-- The canonical Palmer Schatten realization of the positive trace-one density bridge.

This specialization makes the source dependencies explicit: Hilbert--Schmidt data is supplied
by Palmer 9.1.32 and trace-class data, including Equation (42), by Palmer 9.1.35. -/
theorem density_root_vector_state_schatten1
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H]
    (s : Schatten1 H)
    (hs_nonneg : 0 ≤ (traceData H).toOperator s)
    (htrace : (traceData H).trace s = 1) :
    ∃ r : Schatten2 H, ‖r‖ = 1 ∧
      ∀ A : BoundedOperator H,
        inner ℂ r ((hsData H).leftMultiply A r) =
          (traceData H).trace ((traceData H).rightMultiply s A) := by
  exact density_root_vector_state (hsData H) (traceData H) s hs_nonneg htrace

end Papers.DixmierSpectra260926319v2.Helpers.NormalStates

end
