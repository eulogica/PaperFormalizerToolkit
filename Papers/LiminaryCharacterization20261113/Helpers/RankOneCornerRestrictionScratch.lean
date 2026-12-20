module

public import Papers.LiminaryCharacterization20261113.Helpers.MatrixFieldApproximation
public import Papers.LiminaryCharacterization20261113.Helpers.BlackadarHereditaryInduction
public import Papers.LiminaryCharacterization20261113.Helpers.FiberCorners
public import Papers.LiminaryCharacterization20261113.Helpers.FiberRepresentations
public import Papers.LiminaryCharacterization20261113.Helpers.UnitizationCharacter
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Filter
open Complex
open scoped ZeroAtInfty CStarAlgebra ComplexStarModule

variable {X : Type} [TopologicalSpace X]

lemma standardMatrixUnit_star (i j : ℕ) :
    star (standardMatrixUnit i j) = standardMatrixUnit j i := by
  apply Subtype.ext
  change star (InnerProductSpace.rankOne ℂ (standardBasisVector i) (standardBasisVector j)) =
    InnerProductSpace.rankOne ℂ (standardBasisVector j) (standardBasisVector i)
  rw [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]

/-- Over [the topological space X](hyp:X), the [scalar-corner embedding](goal) sends each
continuous complex-valued function vanishing at infinity to the operator field obtained by
multiplying the projection onto coordinate zero by that function. -/
noncomputable def scalarCornerEmbedding :
    ScalarFunctions X →⋆ₙₐ[ℂ] CompactOperatorFields X where
  toFun f := matrixEntryField f 0 0
  map_zero' := by
    ext x : 1
    apply Subtype.ext
    change (0 : ℂ) • (standardMatrixUnit 0 0).1 = 0
    simp
  map_add' f g := by
    ext x : 1
    apply Subtype.ext
    change (f x + g x) • (standardMatrixUnit 0 0).1 = _
    exact add_smul _ _ _
  map_smul' r f := by
    ext x : 1
    apply Subtype.ext
    change (r • f x) • (standardMatrixUnit 0 0).1 =
      ((MonoidHom.id ℂ) r) • (f x • (standardMatrixUnit 0 0).1)
    exact (smul_smul r (f x) (standardMatrixUnit 0 0).1).symm
  map_mul' f g := by
    ext x : 1
    apply Subtype.ext
    apply standardBasisVector_ext
    intro n
    change (f x * g x) • (standardMatrixUnit 0 0).1 (standardBasisVector n) =
      (f x • (standardMatrixUnit 0 0).1)
        ((g x • (standardMatrixUnit 0 0).1) (standardBasisVector n))
    by_cases hn : n = 0
    · subst n
      simp [standardMatrixUnit_apply_basis, smul_smul, mul_comm]
    · have h0n : 0 ≠ n := fun h ↦ hn h.symm
      simp [standardMatrixUnit_apply_basis, h0n]
  map_star' f := by
    ext x : 1
    apply Subtype.ext
    change (star f x) • (standardMatrixUnit 0 0).1 =
      star (f x • (standardMatrixUnit 0 0).1)
    rw [star_smul]
    have hE : star (standardMatrixUnit 0 0).1 = (standardMatrixUnit 0 0).1 :=
      congrArg Subtype.val (standardMatrixUnit_star 0 0)
    rw [hE]
    rfl

/-- [Two scalar functions with the same scalar-corner operator field are equal](goal). -/
lemma scalarCornerEmbedding_injective :
    Function.Injective (scalarCornerEmbedding (X := X)) := by
  intro f g h
  change matrixEntryField f 0 0 = matrixEntryField g 0 0 at h
  ext x
  have hx := congrArg (fun c : CompactOperatorFields X =>
    (c x).1 (standardBasisVector 0)) h
  rw [matrixEntryField_apply_basis, matrixEntryField_apply_basis] at hx
  have hcoord := congrArg (fun v : StandardHilbert => v 0) hx
  simpa [standardBasisVector] using hcoord

/-- [Embedding scalar functions into the scalar corner preserves distances](goal). -/
lemma scalarCornerEmbedding_isometry : Isometry (scalarCornerEmbedding (X := X)) :=
  NonUnitalStarAlgHom.isometry _ (scalarCornerEmbedding_injective (X := X))

/-- [The range of the scalar-corner embedding is closed in the operator-field norm](goal). -/
lemma scalarCornerEmbedding_closedRange :
    IsClosed (Set.range (scalarCornerEmbedding (X := X))) := by
  exact (scalarCornerEmbedding_isometry (X := X)).isClosedEmbedding.isClosed_range

/-- Over [the topological space X](hyp:X), the [scalar-corner algebra](goal) is the range of
the embedding that multiplies the projection onto coordinate zero by a continuous scalar
function vanishing at infinity. -/
noncomputable def scalarCornerAlgebra :
    NonUnitalStarSubalgebra ℂ (CompactOperatorFields X) :=
  NonUnitalStarAlgHom.range (scalarCornerEmbedding (X := X))

/-- For [a compact-operator field c](hyp:c) on [the topological space X](hyp:X), its
[scalar-corner coefficient](goal) is the continuous scalar function vanishing at infinity
whose value is the coordinate-zero entry of c at each point. -/
noncomputable def scalarCornerCoefficient (c : CompactOperatorFields X) : ScalarFunctions X where
  toFun x := inner ℂ (standardBasisVector 0) ((c x).1 (standardBasisVector 0))
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    have hcont : Continuous (fun T : K ↦
        inner ℂ (standardBasisVector 0) (T.1 (standardBasisVector 0))) := by fun_prop
    have hcomp := (hcont.tendsto (0 : K)).comp (zero_at_infty c)
    have hzero : inner ℂ (standardBasisVector 0)
        ((0 : K).1 (standardBasisVector 0)) = 0 := by simp
    rw [hzero] at hcomp
    exact hcomp.congr (fun x ↦ rfl)

/-- For [a compact-operator field c](hyp:c) and [a point x](hyp:x),
[the scalar-corner coefficient at x is the inner product of the zeroth basis vector with
its image under c at x](goal). -/
@[simp] lemma scalarCornerCoefficient_apply (c : CompactOperatorFields X) (x : X) :
    scalarCornerCoefficient c x =
      inner ℂ (standardBasisVector 0) ((c x).1 (standardBasisVector 0)) := rfl

/-- For [a square-summable vector v](hyp:v), [the coordinate-zero matrix unit sends v to
its inner product with the zeroth basis vector, multiplied by that basis vector](goal). -/
lemma standardMatrixUnit_00_apply (v : StandardHilbert) :
    (standardMatrixUnit 0 0).1 v =
      inner ℂ (standardBasisVector 0) v • standardBasisVector 0 := by
  change InnerProductSpace.rankOne ℂ (standardBasisVector 0)
    (standardBasisVector 0) v = _
  rw [InnerProductSpace.rankOne_apply]

/-- For [scalar functions f and g vanishing at infinity](hyp:f,g) and
[a compact-operator field c](hyp:c), [sandwiching c between their scalar-corner embeddings
gives the embedding of f times the scalar-corner coefficient of c times g](goal). -/
lemma scalarCornerEmbedding_sandwich (f g : ScalarFunctions X)
    (c : CompactOperatorFields X) :
    scalarCornerEmbedding f * c * scalarCornerEmbedding g =
      scalarCornerEmbedding (f * scalarCornerCoefficient c * g) := by
  ext x : 1
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  change (f x • (standardMatrixUnit 0 0).1)
      ((c x).1 ((g x • (standardMatrixUnit 0 0).1) v)) =
    ((f x * scalarCornerCoefficient c x * g x) •
      (standardMatrixUnit 0 0).1) v
  simp only [smul_apply, standardMatrixUnit_00_apply, map_smul, smul_smul]
  rw [scalarCornerCoefficient_apply]
  congr 1
  ring

/-- [The scalar-corner algebra is closed in the operator-field norm](goal). -/
lemma scalarCornerAlgebra_isClosed :
    IsClosed (scalarCornerAlgebra (X := X) : Set (CompactOperatorFields X)) := by
  change IsClosed (Set.range (scalarCornerEmbedding (X := X)))
  exact scalarCornerEmbedding_closedRange

/-- If [b belongs to the scalar-corner algebra](hyp:hb) and
[d belongs to the scalar-corner algebra](hyp:hd), then [b times any compact-operator
field z times d also belongs to that algebra](goal). -/
lemma scalarCornerAlgebra_sandwich {b d z : CompactOperatorFields X}
    (hb : b ∈ scalarCornerAlgebra (X := X))
    (hd : d ∈ scalarCornerAlgebra (X := X)) :
    b * z * d ∈ scalarCornerAlgebra (X := X) := by
  rcases hb with ⟨f, rfl⟩
  rcases hd with ⟨g, rfl⟩
  exact ⟨f * scalarCornerCoefficient z * g,
    (scalarCornerEmbedding_sandwich f g z).symm⟩

/-- For [scalar functions f and g vanishing at infinity](hyp:f,g) and
[matrix indices i, j, k, and l](hyp:i,j,k,l), [the product of the fields with entries f
at row i, column j and g at row k, column l is the field with entry f times g at row i,
column l when j equals k, and is zero otherwise](goal). -/
lemma matrixEntryField_mul (f g : ScalarFunctions X) (i j k l : ℕ) :
    matrixEntryField f i j * matrixEntryField g k l =
      if j = k then matrixEntryField (f * g) i l else 0 := by
  ext x : 1
  apply Subtype.ext
  simp only [ZeroAtInftyContinuousMap.mul_apply, matrixEntryField]
  by_cases hjk : j = k
  · subst k
    simp only [if_pos rfl]
    change (f x • (standardMatrixUnit i j).1) *
        (g x • (standardMatrixUnit j l).1) =
      (f x * g x) • (standardMatrixUnit i l).1
    calc
      (f x • (standardMatrixUnit i j).1) *
          (g x • (standardMatrixUnit j l).1) =
        (f x * g x) •
          ((standardMatrixUnit i j).1 * (standardMatrixUnit j l).1) := by
            simp [smul_smul, mul_comm]
      _ = (f x * g x) • (standardMatrixUnit i l).1 := by
        have hE := congrArg Subtype.val (standardMatrixUnit_mul i j j l)
        simpa using congrArg (fun T : StandardHilbert →L[ℂ] StandardHilbert =>
          (f x * g x) • T) hE
  · simp only [if_neg hjk]
    change (f x • (standardMatrixUnit i j).1) *
        (g x • (standardMatrixUnit k l).1) = 0
    have hE := congrArg Subtype.val (standardMatrixUnit_mul i j k l)
    rw [if_neg hjk] at hE
    have hE0 : (standardMatrixUnit i j).1 * (standardMatrixUnit k l).1 = 0 := by
      change (standardMatrixUnit i j).1 * (standardMatrixUnit k l).1 = 0 at hE
      exact hE
    calc
      (f x • (standardMatrixUnit i j).1) *
          (g x • (standardMatrixUnit k l).1) =
        (f x * g x) •
          ((standardMatrixUnit i j).1 * (standardMatrixUnit k l).1) := by
            simp [smul_smul, mul_comm]
      _ = 0 := by rw [hE0]; simp

/-- For [scalar functions χ and g vanishing at infinity](hyp:χ,g) and
[indices i and j](hyp:i,j), [multiplying the field with entry χ at row i, column zero,
the scalar-corner embedding of χ, and the field with entry χ times g at row zero,
column j yields the field with entry χ cubed times g at row i, column j](goal). -/
lemma matrixEntryField_scalarCorner_factorization (χ g : ScalarFunctions X)
    (i j : ℕ) :
    matrixEntryField χ i 0 * scalarCornerEmbedding χ *
      matrixEntryField (χ * g) 0 j = matrixEntryField ((χ * χ) * (χ * g)) i j := by
  change (matrixEntryField χ i 0 * matrixEntryField χ 0 0) *
      matrixEntryField (χ * g) 0 j = _
  calc
    (matrixEntryField χ i 0 * matrixEntryField χ 0 0) *
        matrixEntryField (χ * g) 0 j =
      matrixEntryField (χ * χ) i 0 * matrixEntryField (χ * g) 0 j := by
        rw [matrixEntryField_mul]
        simp
    _ = matrixEntryField ((χ * χ) * (χ * g)) i j := by
      rw [matrixEntryField_mul]
      simp

/-- On a locally compact Hausdorff space, for [a scalar function g vanishing at
infinity](hyp:g), [indices i and j](hyp:i,j), and [a tolerance ε](hyp:ε) that
[is positive](hyp:hε), [there exists a compactly supported scalar function χ such that
the fields with entries g and χ cubed times g at row i, column j differ in norm by
less than ε](goal). -/
lemma matrixEntryField_scalarCorner_cutoff_approximation [T2Space X]
    [LocallyCompactSpace X] (g : ScalarFunctions X) (i j : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ χ : ScalarFunctions X, HasCompactSupport χ ∧
      ‖matrixEntryField g i j -
        matrixEntryField ((χ * χ) * (χ * g)) i j‖ < ε := by
  classical
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have htail : ∀ᶠ x in cocompact X, ‖g x‖ < δ := by
    simpa [dist_eq_norm] using
      (Metric.tendsto_nhds.mp (zero_at_infty g) δ hδ)
  obtain ⟨T, hTcompact, hTout⟩ := mem_cocompact.mp htail
  let K : Set X := {x | δ ≤ ‖g x‖}
  have hKclosed : IsClosed K :=
    isClosed_Ici.preimage (continuous_norm.comp (map_continuous g))
  have hKT : K ⊆ T := by
    intro x hx
    by_contra hxT
    have hsmall := hTout hxT
    change ‖g x‖ < δ at hsmall
    exact (not_lt_of_ge hx) hsmall
  have hKcompact : IsCompact K := hTcompact.of_isClosed_subset hKclosed hKT
  obtain ⟨u, huone, hucompact, _, hurange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hKcompact isOpen_univ
      (fun _ _ ↦ trivial)
  let q : X → ℂ := fun x ↦ (u x : ℂ)
  have hqsupport : tsupport q ⊆ tsupport u := by
    apply closure_mono
    intro x hx
    simpa only [Function.mem_support, q, ne_eq, Complex.ofReal_eq_zero] using hx
  have hqcompact : HasCompactSupport q :=
    hucompact.of_isClosed_subset (isClosed_tsupport q) hqsupport
  let χ : ScalarFunctions X := ⟨⟨q, by fun_prop⟩, hqcompact.is_zero_at_infty⟩
  have hχcompact : HasCompactSupport χ := hqcompact
  have hχnorm (x : X) : ‖χ x‖ ≤ 1 := by
    change ‖(u x : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hurange x).1]
    exact (hurange x).2
  have hχone {x : X} (hx : x ∈ K) : χ x = 1 := by
    change (u x : ℂ) = 1
    rw [huone hx]
    norm_num
  have heval (x : X) : ((χ * χ) * (χ * g)) x =
      (χ x * χ x) * (χ x * g x) := by
    simp
  have hcoeff : ‖g - ((χ * χ) * (χ * g))‖ ≤ 2 * δ := by
    change ‖(g - ((χ * χ) * (χ * g))).toBCF‖ ≤ 2 * δ
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖g x - ((χ * χ) * (χ * g)) x‖ ≤ 2 * δ
    by_cases hx : x ∈ K
    · rw [heval, hχone hx]
      simp
      positivity
    · have hgsmall : ‖g x‖ < δ := by
        have hnot : ¬ δ ≤ ‖g x‖ := by simpa [K] using hx
        exact lt_of_not_ge hnot
      have hproduct : ‖((χ * χ) * (χ * g)) x‖ ≤ ‖g x‖ := by
        rw [heval, norm_mul, norm_mul, norm_mul]
        calc
          (‖χ x‖ * ‖χ x‖) * (‖χ x‖ * ‖g x‖) =
              ‖χ x‖ ^ 3 * ‖g x‖ := by ring
          _ ≤ 1 * ‖g x‖ := by
            exact mul_le_mul_of_nonneg_right
              (pow_le_one₀ (norm_nonneg _) (hχnorm x)) (norm_nonneg _)
          _ = ‖g x‖ := one_mul _
      calc
        ‖g x - ((χ * χ) * (χ * g)) x‖ ≤
            ‖g x‖ + ‖((χ * χ) * (χ * g)) x‖ := norm_sub_le _ _
        _ ≤ δ + δ := add_le_add hgsmall.le (hproduct.trans hgsmall.le)
        _ = 2 * δ := by ring
  have hmatrix :
      ‖matrixEntryField g i j -
        matrixEntryField ((χ * χ) * (χ * g)) i j‖ ≤ 2 * δ :=
    (matrixEntryField_norm_sub_le _ _ i j).trans hcoeff
  have hsmall : 2 * δ < ε := by dsimp [δ]; linarith
  exact ⟨χ, hχcompact, lt_of_le_of_lt hmatrix hsmall⟩

/-- On a locally compact Hausdorff space, let [J be a two-sided ideal of compact-operator
fields](hyp:J). If [J is closed](hyp:hJ) and [contains the entire scalar corner](hyp:hcorner),
then for [any scalar function g vanishing at infinity](hyp:g) and
[indices i and j](hyp:i,j), [the field with entry g at row i, column j belongs to J](goal). -/
lemma matrixEntryField_mem_closedIdeal_of_scalarCorner [T2Space X]
    [LocallyCompactSpace X] (J : TwoSidedIdeal (CompactOperatorFields X))
    (hJ : IsClosed (J : Set (CompactOperatorFields X)))
    (hcorner : Set.range (scalarCornerEmbedding (X := X)) ⊆
      (J : Set (CompactOperatorFields X)))
    (g : ScalarFunctions X) (i j : ℕ) : matrixEntryField g i j ∈ J := by
  have hclosure : matrixEntryField g i j ∈ closure (J : Set (CompactOperatorFields X)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨χ, hχcompact, herr⟩ :=
      matrixEntryField_scalarCorner_cutoff_approximation g i j ε hε
    have hχ : scalarCornerEmbedding χ ∈ J := hcorner ⟨χ, rfl⟩
    have happrox : matrixEntryField ((χ * χ) * (χ * g)) i j ∈ J := by
      rw [← matrixEntryField_scalarCorner_factorization χ g i j]
      exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hχ)
    exact ⟨matrixEntryField ((χ * χ) * (χ * g)) i j, happrox, by
      simpa only [dist_eq_norm] using herr⟩
  change matrixEntryField g i j ∈ (J : Set (CompactOperatorFields X))
  rw [← hJ.closure_eq]
  exact hclosure

-- keep: This hereditary embedding lemma is a structural premise for representation induction.
/-- [The scalar-corner embedding is hereditary: every positive operator field bounded
above by a positive field in its range also lies in its range](goal). -/
lemma scalarCornerEmbedding_hereditary :
    Helpers.IsHereditaryInclusion (scalarCornerEmbedding (X := X)) := by
  exact Helpers.closed_corner_implies_positive_hereditary
    (scalarCornerAlgebra (X := X))
    (scalarCornerAlgebra_isClosed (X := X))
    (fun {_ _ _} hb hd ↦ scalarCornerAlgebra_sandwich hb hd)

/-- For [a nonnegative integer N](hyp:N), the [initial-coordinate projection](goal) is
the sum of the projections onto coordinates zero through N minus one in the space of
square-summable complex sequences. -/
noncomputable def initialCoordinateProjection (N : ℕ) :
    StandardHilbert →L[ℂ] StandardHilbert :=
  ∑ i : Fin N, (standardBasisProjection i).1

/-- For [a coordinate index i](hyp:i) and [a square-summable vector v](hyp:v),
[the inner product of the ith standard basis vector with v equals the ith coordinate
of v](goal). -/
lemma inner_standardBasisVector_eq_apply (i : ℕ) (v : StandardHilbert) :
    inner ℂ (standardBasisVector i) v = v i := by
  change inner ℂ (lp.single 2 i (1 : ℂ)) v = v i
  rw [lp.inner_single_left]
  simp

/-- For [a nonnegative integer N](hyp:N) and [a square-summable vector v](hyp:v),
[projecting v onto its first N coordinates gives the sum of the vectors each supported
at one of those coordinates and taking the corresponding value of v there](goal). -/
lemma initialCoordinateProjection_apply (N : ℕ) (v : StandardHilbert) :
    initialCoordinateProjection N v =
      ∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℂ) 2 (i : ℕ) (v i) := by
  rw [initialCoordinateProjection, finiteCoordinateProjection_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_standardBasisVector_eq_apply]
  change (v i) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (i : ℕ) (1 : ℂ) =
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 (i : ℕ) (v i)
  rw [← lp.single_smul]
  simp

/-- For [a nonnegative integer N](hyp:N) and [a square-summable vector v](hyp:v),
[the projection onto the first N coordinates is the sum of the first N standard basis
vectors weighted by the corresponding coordinates of v](goal). -/
lemma initialCoordinateProjection_apply_finite_sum (N : ℕ) (v : StandardHilbert) :
    initialCoordinateProjection N v =
      ∑ i : Fin N, (v i) • standardBasisVector (i : ℕ) := by
  rw [initialCoordinateProjection_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change lp.single (E := fun _ : ℕ ↦ ℂ) 2 (i : ℕ) (v i) =
    (v i) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (i : ℕ) (1 : ℂ)
  simpa using (lp.single_smul (E := fun _ : ℕ ↦ ℂ) 2 (i : ℕ) (v i) (1 : ℂ))

/-- For [a square-summable vector v](hyp:v), [its projections onto the first N coordinates
converge in norm to v as N tends to infinity](goal). -/
lemma initialCoordinateProjection_tendsto (v : StandardHilbert) :
    Filter.Tendsto (fun N : ℕ ↦ initialCoordinateProjection N v) Filter.atTop
      (nhds v) := by
  have hsum : HasSum
      (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (v i)) v := by
    exact lp.hasSum_single ENNReal.ofNat_ne_top v
  have ht := hsum.tendsto_sum_nat
  apply Filter.Tendsto.congr' ?_ ht
  filter_upwards [] with N
  rw [initialCoordinateProjection_apply]
  exact (Fin.sum_univ_eq_sum_range
    (fun i ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (v i)) N).symm

/-- For [a nonnegative integer N](hyp:N) and [a square-summable vector v](hyp:v),
[the initial-coordinate projection of v equals its orthogonal projection onto the span
of the first N standard basis vectors](goal). -/
lemma initialCoordinateProjection_eq_finiteSpan_starProjection (N : ℕ)
    (v : StandardHilbert) :
    initialCoordinateProjection N v = (finiteCoordinateSpace N).starProjection v := by
  symm
  apply (finiteCoordinateSpace N).eq_starProjection_of_mem_of_inner_eq_zero
  · rw [initialCoordinateProjection_apply_finite_sum]
    apply Submodule.sum_mem
    intro i hi
    exact (finiteCoordinateSpace N).smul_mem (v i)
      (Submodule.subset_span (Set.mem_range_self i))
  · intro z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      have horth : Orthonormal ℂ (fun i : Fin N ↦ standardBasisVector (i : ℕ)) :=
        standardBasisVector_orthonormal.comp (fun i : Fin N ↦ (i : ℕ)) Fin.val_injective
      have hv : inner ℂ (standardBasisVector (i : ℕ)) v = v i :=
        inner_standardBasisVector_eq_apply i v
      rw [inner_sub_left, ← inner_conj_symm, hv,
        initialCoordinateProjection_apply_finite_sum, horth.inner_left_fintype]
      simp
    | zero => simp
    | add w₁ w₂ hw₁ hw₂ ih₁ ih₂ =>
      rw [inner_add_right, ih₁, ih₂, add_zero]
    | smul c w hw ih =>
      rw [inner_smul_right, ih, mul_zero]

/-- For [every nonnegative integer N](hyp:N), [the operator norm of the projection onto
the first N coordinates is at most one](goal). -/
lemma initialCoordinateProjection_norm_le (N : ℕ) :
    ‖initialCoordinateProjection N‖ ≤ 1 := by
  have hmap : initialCoordinateProjection N = (finiteCoordinateSpace N).starProjection := by
    apply ContinuousLinearMap.ext
    intro v
    exact initialCoordinateProjection_eq_finiteSpan_starProjection N v
  rw [hmap]
  exact (finiteCoordinateSpace N).starProjection_norm_le

/-- For [every nonnegative integer N](hyp:N), [projection onto the first N coordinates
does not increase the distance between vectors](goal). -/
lemma initialCoordinateProjection_lipschitz (N : ℕ) :
    LipschitzWith 1 (initialCoordinateProjection N) := by
  exact ContinuousLinearMap.lipschitzWith_of_opNorm_le
    (initialCoordinateProjection_norm_le N)

/-- For [a set S of square-summable vectors](hyp:S) that [is compact](hyp:hS),
[the projections onto the first N coordinates converge uniformly to the identity on S
as N tends to infinity](goal). -/
lemma initialCoordinateProjection_tendstoUniformlyOn_compact
    (S : Set StandardHilbert) (hS : IsCompact S) :
    TendstoUniformlyOn (fun N v ↦ initialCoordinateProjection N v) id Filter.atTop S := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let F : ℕ → S → StandardHilbert := fun N x ↦ initialCoordinateProjection N x.1
  have hLip : ∀ N, LipschitzWith 1 (F N) := by
    intro N x y
    simpa [F, Subtype.edist_eq] using (initialCoordinateProjection_lipschitz N) x.1 y.1
  have hUE : UniformEquicontinuous F := LipschitzWith.uniformEquicontinuous F 1 hLip
  have hEq : Equicontinuous F := hUE.equicontinuous
  have hpt : Filter.Tendsto F Filter.atTop (nhds fun x : S ↦ (x : StandardHilbert)) := by
    rw [tendsto_pi_nhds]
    intro x
    change Filter.Tendsto
      (fun N : ℕ ↦ initialCoordinateProjection N (x : StandardHilbert)) Filter.atTop
      (nhds (x : StandardHilbert))
    exact initialCoordinateProjection_tendsto (x : StandardHilbert)
  have huniformFun :
      Filter.Tendsto (UniformFun.ofFun ∘ F) Filter.atTop
        (nhds (UniformFun.ofFun fun x : S ↦ (x : StandardHilbert))) :=
    (Equicontinuous.tendsto_uniformFun_iff_pi hEq Filter.atTop
      (fun x : S ↦ (x : StandardHilbert))).2 hpt
  have huniform :
      TendstoUniformly F (fun x : S ↦ (x : StandardHilbert)) Filter.atTop := by
    simpa [Function.comp_def] using
      (UniformFun.tendsto_iff_tendstoUniformly).mp huniformFun
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact huniform

/-- For [a compact operator T](hyp:T), [applying T and then projecting onto the first N
coordinates converges to T in operator norm as N tends to infinity](goal). -/
lemma initialCoordinateProjection_compactOperator_tendsto (T : K) :
    Filter.Tendsto (fun N ↦ (initialCoordinateProjection N).comp T.1)
      Filter.atTop (nhds T.1) := by
  let Kimage := closure (T.1 '' Metric.closedBall (0 : StandardHilbert) 1)
  have hKimage : IsCompact Kimage := T.2.isCompact_closure_image_closedBall 1
  have huniform := initialCoordinateProjection_tendstoUniformlyOn_compact Kimage hKimage
  rw [Metric.tendstoUniformlyOn_iff] at huniform
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  filter_upwards [huniform (ε / 2) hε2] with N hN
  have hnorm : ‖(initialCoordinateProjection N).comp T.1 - T.1‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hximage : T.1 x ∈ Kimage := by
      apply subset_closure
      refine ⟨x, ?_, rfl⟩
      have hxle : ‖x‖ ≤ 1 := by rw [hx]
      simpa [Metric.mem_closedBall, dist_zero_right] using hxle
    have hdist := hN (T.1 x) hximage
    change ‖initialCoordinateProjection N (T.1 x) - T.1 x‖ ≤ ε / 2
    calc
      ‖initialCoordinateProjection N (T.1 x) - T.1 x‖ =
          dist (T.1 x) (initialCoordinateProjection N (T.1 x)) := by
            rw [dist_eq_norm]
            exact norm_sub_rev _ _
      _ ≤ ε / 2 := hdist.le
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hnorm (by linarith)

/-- For [every nonnegative integer N](hyp:N), [the projection onto the first N coordinates
equals its adjoint](goal). -/
lemma initialCoordinateProjection_selfAdjoint (N : ℕ) :
    star (initialCoordinateProjection N) = initialCoordinateProjection N := by
  have hmap : initialCoordinateProjection N = (finiteCoordinateSpace N).starProjection := by
    apply ContinuousLinearMap.ext
    intro v
    exact initialCoordinateProjection_eq_finiteSpan_starProjection N v
  rw [ContinuousLinearMap.star_eq_adjoint, hmap,
    (finiteCoordinateSpace N).starProjection_isSymmetric.clm_adjoint_eq]

/-- For [a nonnegative integer N](hyp:N) and [a compact operator T](hyp:T), [the adjoint
of the operation that first applies the adjoint of T and then projects onto the first N
coordinates is the operation that first projects and then applies T](goal). -/
lemma initialCoordinateProjection_adjoint_comp_star (N : ℕ) (T : K) :
    star ((initialCoordinateProjection N).comp (star T).1) =
      T.1.comp (initialCoordinateProjection N) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp]
  have hP : ContinuousLinearMap.adjoint (initialCoordinateProjection N) =
      initialCoordinateProjection N := by
    rw [← ContinuousLinearMap.star_eq_adjoint,
      initialCoordinateProjection_selfAdjoint]
  have hT : ContinuousLinearMap.adjoint (star T).1 = T.1 := by
    change ContinuousLinearMap.adjoint (star T.1) = T.1
    rw [← ContinuousLinearMap.star_eq_adjoint]
    simp
  rw [hT, hP]

/-- For [a compact operator T](hyp:T), [projecting onto the first N coordinates before
applying T converges to T in operator norm as N tends to infinity](goal). -/
lemma initialCoordinateProjection_compactOperator_right_tendsto (T : K) :
    Filter.Tendsto (fun N ↦ T.1.comp (initialCoordinateProjection N))
      Filter.atTop (nhds T.1) := by
  have hleft := initialCoordinateProjection_compactOperator_tendsto (star T)
  have hstar := (continuous_star.tendsto ((star T).1)).comp hleft
  have hlimit : star ((star T).1) = T.1 := by simp
  rw [hlimit] at hstar
  apply Filter.Tendsto.congr' ?_ hstar
  filter_upwards [] with N
  exact initialCoordinateProjection_adjoint_comp_star N T

/-- For [a compact operator T](hyp:T), [projecting onto the first N coordinates both
before and after applying T converges to T in operator norm as N tends to infinity](goal). -/
lemma initialCoordinateProjection_compactOperator_compression_tendsto (T : K) :
    Filter.Tendsto (fun N ↦
      ((initialCoordinateProjection N).comp T.1).comp (initialCoordinateProjection N))
      Filter.atTop (nhds T.1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [
      (Metric.tendsto_nhds.mp (initialCoordinateProjection_compactOperator_right_tendsto T)
        (ε / 3) hε3),
      (Metric.tendsto_nhds.mp (initialCoordinateProjection_compactOperator_tendsto T)
        (ε / 3) hε3)] with N hR hL
  have hRnorm : ‖T.1.comp (initialCoordinateProjection N) - T.1‖ < ε / 3 := by
    simpa [dist_eq_norm] using hR
  have hLnorm : ‖(initialCoordinateProjection N).comp T.1 - T.1‖ < ε / 3 := by
    simpa [dist_eq_norm] using hL
  have hdecomp :
      ((initialCoordinateProjection N).comp T.1).comp (initialCoordinateProjection N) - T.1 =
        (initialCoordinateProjection N).comp
          (T.1.comp (initialCoordinateProjection N) - T.1) +
        ((initialCoordinateProjection N).comp T.1 - T.1) := by
    apply ContinuousLinearMap.ext
    intro x
    simp [ContinuousLinearMap.comp_apply, sub_add_sub_cancel]
  have hfirst :
      ‖(initialCoordinateProjection N).comp
          (T.1.comp (initialCoordinateProjection N) - T.1)‖ ≤
        ‖T.1.comp (initialCoordinateProjection N) - T.1‖ := by
    calc
      ‖(initialCoordinateProjection N).comp
          (T.1.comp (initialCoordinateProjection N) - T.1)‖ ≤
            ‖initialCoordinateProjection N‖ *
              ‖T.1.comp (initialCoordinateProjection N) - T.1‖ :=
        ContinuousLinearMap.opNorm_comp_le (initialCoordinateProjection N)
          (T.1.comp (initialCoordinateProjection N) - T.1)
      _ ≤ 1 * ‖T.1.comp (initialCoordinateProjection N) - T.1‖ :=
        mul_le_mul_of_nonneg_right (initialCoordinateProjection_norm_le N)
          (norm_nonneg _)
      _ = ‖T.1.comp (initialCoordinateProjection N) - T.1‖ := one_mul _
  calc
    dist (((initialCoordinateProjection N).comp T.1).comp (initialCoordinateProjection N))
        T.1 = ‖((initialCoordinateProjection N).comp T.1).comp
          (initialCoordinateProjection N) - T.1‖ := by rw [dist_eq_norm]
    _ = ‖(initialCoordinateProjection N).comp
          (T.1.comp (initialCoordinateProjection N) - T.1) +
        ((initialCoordinateProjection N).comp T.1 - T.1)‖ := by rw [hdecomp]
    _ ≤ ‖(initialCoordinateProjection N).comp
          (T.1.comp (initialCoordinateProjection N) - T.1)‖ +
        ‖(initialCoordinateProjection N).comp T.1 - T.1‖ := norm_add_le _ _
    _ ≤ ‖T.1.comp (initialCoordinateProjection N) - T.1‖ +
        ‖(initialCoordinateProjection N).comp T.1 - T.1‖ :=
      add_le_add hfirst le_rfl
    _ < ε / 3 + ε / 3 := add_lt_add hRnorm hLnorm
    _ < ε := by linarith

/-- For [every nonnegative integer N](hyp:N), [compressing compact operators by projecting
onto the first N coordinates before and after their application does not increase the
operator-norm distance between them](goal). -/
lemma initialCoordinateProjection_compression_lipschitz (N : ℕ) :
    LipschitzWith 1 (fun T : K ↦
      ((initialCoordinateProjection N).comp T.1).comp (initialCoordinateProjection N)) := by
  apply LipschitzWith.of_dist_le_mul
  intro T U
  simp only [NNReal.coe_one, one_mul]
  have hdiff :
      ((initialCoordinateProjection N).comp T.1).comp (initialCoordinateProjection N) -
        ((initialCoordinateProjection N).comp U.1).comp (initialCoordinateProjection N) =
      ((initialCoordinateProjection N).comp (T.1 - U.1)).comp
        (initialCoordinateProjection N) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [ContinuousLinearMap.comp_apply]
  have hP := initialCoordinateProjection_norm_le N
  calc
    dist (((initialCoordinateProjection N).comp T.1).comp (initialCoordinateProjection N))
        (((initialCoordinateProjection N).comp U.1).comp (initialCoordinateProjection N)) =
      ‖((initialCoordinateProjection N).comp T.1).comp (initialCoordinateProjection N) -
        ((initialCoordinateProjection N).comp U.1).comp (initialCoordinateProjection N)‖ := by
          rw [dist_eq_norm]
    _ = ‖((initialCoordinateProjection N).comp (T.1 - U.1)).comp
          (initialCoordinateProjection N)‖ := by rw [hdiff]
    _ ≤ ‖initialCoordinateProjection N‖ *
          ‖(T.1 - U.1).comp (initialCoordinateProjection N)‖ :=
        ContinuousLinearMap.opNorm_comp_le (initialCoordinateProjection N)
          ((T.1 - U.1).comp (initialCoordinateProjection N))
    _ ≤ ‖initialCoordinateProjection N‖ *
          (‖T.1 - U.1‖ * ‖initialCoordinateProjection N‖) :=
        mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le (T.1 - U.1) (initialCoordinateProjection N))
          (norm_nonneg _)
    _ ≤ 1 * (‖T.1 - U.1‖ * ‖initialCoordinateProjection N‖) :=
      mul_le_mul_of_nonneg_right hP (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ 1 * (‖T.1 - U.1‖ * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hP (norm_nonneg _)) (by norm_num)
    _ = ‖T.1 - U.1‖ := by ring
    _ = dist T U := by rw [Subtype.dist_eq, dist_eq_norm]

/-- For [a set S of compact operators](hyp:S) that [is compact in operator norm](hyp:hS),
[compression onto the first N coordinates converges uniformly in operator norm to the
original operator on S as N tends to infinity](goal). -/
lemma initialCoordinateProjection_compression_tendstoUniformlyOn_compact
    (S : Set K) (hS : IsCompact S) :
    TendstoUniformlyOn (fun (N : ℕ) (T : K) ↦
      ((initialCoordinateProjection N).comp T.1).comp (initialCoordinateProjection N))
      (fun T : K ↦ T.1) Filter.atTop S := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let F : ℕ → S → StandardHilbert →L[ℂ] StandardHilbert := fun N x ↦
    ((initialCoordinateProjection N).comp x.1.1).comp (initialCoordinateProjection N)
  have hLip : ∀ N, LipschitzWith 1 (F N) := by
    intro N x y
    simpa [F, Subtype.edist_eq] using
      (initialCoordinateProjection_compression_lipschitz N) x.1 y.1
  have hUE : UniformEquicontinuous F := LipschitzWith.uniformEquicontinuous F 1 hLip
  have hEq : Equicontinuous F := hUE.equicontinuous
  have hpt : Filter.Tendsto F Filter.atTop
      (nhds fun x : S ↦ (x.1.1 : StandardHilbert →L[ℂ] StandardHilbert)) := by
    rw [tendsto_pi_nhds]
    intro x
    change Filter.Tendsto
      (fun N ↦ ((initialCoordinateProjection N).comp x.1.1).comp
        (initialCoordinateProjection N)) Filter.atTop
      (nhds x.1.1)
    exact initialCoordinateProjection_compactOperator_compression_tendsto x.1
  have huniformFun :=
    (Equicontinuous.tendsto_uniformFun_iff_pi hEq Filter.atTop
      (fun x : S ↦ (x.1.1 : StandardHilbert →L[ℂ] StandardHilbert))).2 hpt
  have huniform : TendstoUniformly F
      (fun x : S ↦ (x.1.1 : StandardHilbert →L[ℂ] StandardHilbert)) Filter.atTop := by
    simpa [Function.comp_def] using
      (UniformFun.tendsto_iff_tendstoUniformly).mp huniformFun
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact huniform

/-- On a Hausdorff space, for [a continuous compact-operator field b vanishing at
infinity](hyp:b), [the closure of the range of b is compact in operator norm](goal). -/
lemma compact_closure_range_compactOperatorField [T2Space X]
    (b : CompactOperatorFields X) :
    IsCompact (closure (Set.range (fun x : X ↦ b x))) := by
  have hlim : Filter.Tendsto (fun x : X ↦ b x) (Filter.coclosedCompact X)
      (nhds (0 : K)) := by
    rw [Filter.coclosedCompact_eq_cocompact]
    exact zero_at_infty b
  let ext : C(OnePoint X, K) := OnePoint.continuousMapMk b.toContinuousMap 0 hlim
  have hcompact : IsCompact (Set.range ext) := isCompact_range ext.continuous
  have hsub : Set.range (fun x : X ↦ b x) ⊆ Set.range ext := by
    rintro T ⟨x, rfl⟩
    refine ⟨(x : OnePoint X), ?_⟩
    simp [ext, OnePoint.continuousMapMk]
  have hclosure : closure (Set.range (fun x : X ↦ b x)) ⊆ Set.range ext :=
    closure_minimal hsub hcompact.isClosed
  exact hcompact.of_isClosed_subset isClosed_closure hclosure

/-- For [a nonnegative integer N](hyp:N) and [a compact operator T](hyp:T), the
[finite compression of T](goal) is the compact operator obtained by projecting onto the
first N coordinates before and after applying T. -/
noncomputable def finiteCompressionOperator (N : ℕ) (T : K) : K :=
  ⟨(initialCoordinateProjection N).comp (T.1.comp (initialCoordinateProjection N)),
    (T.2.comp_clm (initialCoordinateProjection N)).clm_comp
      (initialCoordinateProjection N)⟩

/-- For [every nonnegative integer N](hyp:N), [compressing the zero operator onto the
first N coordinates gives the zero operator](goal). -/
lemma finiteCompressionOperator_zero (N : ℕ) :
    finiteCompressionOperator N (0 : K) = 0 := by
  apply Subtype.ext
  simp [finiteCompressionOperator]

/-- For [every nonnegative integer N](hyp:N), [compression onto the first N coordinates
depends continuously on the compact operator in operator norm](goal). -/
lemma finiteCompressionOperator_continuous (N : ℕ) :
    Continuous (finiteCompressionOperator N : K → K) := by
  have hLip : LipschitzWith 1 (finiteCompressionOperator N : K → K) := by
    intro T U
    simpa [finiteCompressionOperator, Subtype.edist_eq,
      ContinuousLinearMap.comp_assoc] using
      (initialCoordinateProjection_compression_lipschitz N) T U
  exact hLip.continuous

/-- For [a nonnegative integer N](hyp:N) and [a compact-operator field b](hyp:b) on
[the topological space X](hyp:X), the [finite compression field](goal) applies the
compression onto the first N coordinates to b at every point, yielding a continuous
compact-operator field vanishing at infinity. -/
noncomputable def finiteCompressionField (N : ℕ) (b : CompactOperatorFields X) :
    CompactOperatorFields X where
  toFun x := finiteCompressionOperator N (b x)
  continuous_toFun :=
    (finiteCompressionOperator_continuous N).comp (map_continuous b)
  zero_at_infty' := by
    have h := ((finiteCompressionOperator_continuous N).tendsto (0 : K)).comp
      (zero_at_infty b)
    rw [finiteCompressionOperator_zero] at h
    exact h

/-- For [a compact-operator field b](hyp:b) on [the topological space X](hyp:X) and
[row and column indices i and j](hyp:i,j), the [operator-field coefficient](goal) is the
continuous scalar function vanishing at infinity whose value at each point is the inner
product of the ith basis vector with the image of the jth basis vector under b there. -/
noncomputable def operatorFieldCoefficient (b : CompactOperatorFields X)
    (i j : ℕ) : ScalarFunctions X where
  toFun x := inner ℂ (standardBasisVector i) ((b x).1 (standardBasisVector j))
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    have hcont : Continuous (fun T : K ↦
        inner ℂ (standardBasisVector i) (T.1 (standardBasisVector j))) := by fun_prop
    have h := (hcont.tendsto (0 : K)).comp (zero_at_infty b)
    have hzero : inner ℂ (standardBasisVector i)
        ((0 : K).1 (standardBasisVector j)) = 0 := by simp
    rw [hzero] at h
    exact h

-- keep: This coefficient formula computes the operator-field action entrywise.
/-- For [a compact-operator field b](hyp:b), [row and column indices i and j](hyp:i,j),
and [a point x](hyp:x), [the corresponding coefficient at x equals the inner product of
the ith basis vector with the image of the jth basis vector under b at x](goal). -/
lemma operatorFieldCoefficient_apply (b : CompactOperatorFields X)
    (i j : ℕ) (x : X) :
    operatorFieldCoefficient b i j x =
      inner ℂ (standardBasisVector i) ((b x).1 (standardBasisVector j)) := rfl

/-- For [a finite index set s](hyp:s), [a family g of compact-operator fields](hyp:g),
and [a point x](hyp:x), [evaluating the sum over s at x equals the sum over s of the
individual field values at x](goal). -/
lemma compactOperatorFields_finset_sum_apply {ι : Type*} (s : Finset ι)
    (g : ι → CompactOperatorFields X) (x : X) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  let ev : CompactOperatorFields X →+ K :=
    { toFun := fun f ↦ f x
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact map_sum ev g s

/-- For [a nonnegative integer N](hyp:N), [projecting onto the first N coordinates twice
has the same effect as projecting once](goal). -/
lemma initialCoordinateProjection_idempotent (N : ℕ) :
    (initialCoordinateProjection N).comp (initialCoordinateProjection N) =
      initialCoordinateProjection N := by
  have hmap : initialCoordinateProjection N = (finiteCoordinateSpace N).starProjection := by
    apply ContinuousLinearMap.ext
    intro v
    exact initialCoordinateProjection_eq_finiteSpan_starProjection N v
  rw [hmap]
  change (finiteCoordinateSpace N).starProjection *
      (finiteCoordinateSpace N).starProjection = (finiteCoordinateSpace N).starProjection
  exact (finiteCoordinateSpace N).isIdempotentElem_starProjection.eq

/-- For [a nonnegative integer N](hyp:N) and [a compact operator T](hyp:T), [the
compression of T onto the first N coordinates equals the sum of the corresponding matrix
units weighted by the matrix entries of T in those coordinates](goal). -/
lemma finiteCompressionOperator_matrixExpansion (N : ℕ) (T : K) :
    (finiteCompressionOperator N T).1 =
      ∑ i : Fin N, ∑ j : Fin N,
        inner ℂ (standardBasisVector i) (T.1 (standardBasisVector j)) •
          (standardMatrixUnit i j).1 := by
  have hP := initialCoordinateProjection_idempotent N
  have hBasis (i : Fin N) :
      initialCoordinateProjection N (standardBasisVector (i : ℕ)) =
        standardBasisVector (i : ℕ) := by
    rw [initialCoordinateProjection, finiteCoordinateProjection_apply_basis]
    simp [i.isLt]
  have hPadj : ContinuousLinearMap.adjoint (initialCoordinateProjection N) =
      initialCoordinateProjection N := by
    rw [← ContinuousLinearMap.star_eq_adjoint,
      initialCoordinateProjection_selfAdjoint]
  have hcoeff (i j : Fin N) :
      inner ℂ (standardBasisVector i)
          (((finiteCompressionOperator N T).1) (standardBasisVector j)) =
        inner ℂ (standardBasisVector i) (T.1 (standardBasisVector j)) := by
    change inner ℂ (standardBasisVector i)
        (initialCoordinateProjection N (T.1
          (initialCoordinateProjection N (standardBasisVector j)))) = _
    rw [hBasis j, ← hPadj, ContinuousLinearMap.adjoint_inner_right, hBasis i]
  have hleft : (initialCoordinateProjection N) *
      (finiteCompressionOperator N T).1 = (finiteCompressionOperator N T).1 := by
    change (initialCoordinateProjection N).comp
        ((initialCoordinateProjection N).comp (T.1.comp (initialCoordinateProjection N))) =
      (initialCoordinateProjection N).comp (T.1.comp (initialCoordinateProjection N))
    rw [← ContinuousLinearMap.comp_assoc, hP]
  have hright : (finiteCompressionOperator N T).1 *
      (initialCoordinateProjection N) = (finiteCompressionOperator N T).1 := by
    change ((initialCoordinateProjection N).comp
        (T.1.comp (initialCoordinateProjection N))).comp (initialCoordinateProjection N) =
      (initialCoordinateProjection N).comp (T.1.comp (initialCoordinateProjection N))
    simp [ContinuousLinearMap.comp_assoc, hP]
  calc
    (finiteCompressionOperator N T).1 =
        ∑ i : Fin N, ∑ j : Fin N,
          inner ℂ (standardBasisVector i)
            (((finiteCompressionOperator N T).1) (standardBasisVector j)) •
              (standardMatrixUnit i j).1 :=
      finiteCorner_matrix_expansion N (finiteCompressionOperator N T).1 hleft hright
    _ = ∑ i : Fin N, ∑ j : Fin N,
          inner ℂ (standardBasisVector i) (T.1 (standardBasisVector j)) •
            (standardMatrixUnit i j).1 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hcoeff i j]

/-- For [a nonnegative integer N](hyp:N) and [a continuous compact-operator field b
vanishing at infinity](hyp:b), [compressing b onto the first N coordinates gives the sum
of its matrix-entry fields over the first N rows and columns](goal). -/
lemma finiteCompressionField_matrixExpansion (N : ℕ)
    (b : CompactOperatorFields X) :
    finiteCompressionField N b =
      ∑ i : Fin N, ∑ j : Fin N,
        matrixEntryField (operatorFieldCoefficient b i j) i j := by
  ext x : 1
  apply Subtype.ext
  simpa [finiteCompressionField, operatorFieldCoefficient, matrixEntryField,
    ZeroAtInftyContinuousMap.coe_mk, compactOperatorFields_finset_sum_apply] using
      finiteCompressionOperator_matrixExpansion N (b x)

/-- On a Hausdorff space, for [a continuous compact-operator field b vanishing at
infinity](hyp:b), [the compressions of b onto the first N coordinates converge to b in
the uniform operator norm as N tends to infinity](goal). -/
lemma finiteCompressionField_tendsto [T2Space X] (b : CompactOperatorFields X) :
    Filter.Tendsto (fun N ↦ finiteCompressionField N b) Filter.atTop (nhds b) := by
  let S : Set K := closure (Set.range (fun x : X ↦ b x))
  have hScompact : IsCompact S := compact_closure_range_compactOperatorField b
  have huniformOn := initialCoordinateProjection_compression_tendstoUniformlyOn_compact S
    hScompact
  rw [Metric.tendstoUniformlyOn_iff] at huniformOn
  have huniform : TendstoUniformly (fun N x ↦ finiteCompressionField N b x) b
      Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [huniformOn ε hε] with N hN
    intro x
    have hx : b x ∈ S := subset_closure ⟨x, rfl⟩
    have hdist := hN (b x) hx
    simpa [S, finiteCompressionField, finiteCompressionOperator,
      ZeroAtInftyContinuousMap.coe_mk, ContinuousLinearMap.comp_assoc,
      Subtype.dist_eq] using hdist
  exact (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly).2 huniform

/-- Over [the topological space X](hyp:X), the [matrix-entry field span](goal) consists
of finite complex linear combinations of fields obtained by multiplying a single standard
matrix unit by a continuous scalar function vanishing at infinity. -/
noncomputable def matrixEntryFieldSpan :
    Submodule ℂ (CompactOperatorFields X) :=
  Submodule.span ℂ (Set.range fun q : ScalarFunctions X × (ℕ × ℕ) ↦
    matrixEntryField q.1 q.2.1 q.2.2)

/-- For [a nonnegative integer N](hyp:N) and [a continuous compact-operator field b
vanishing at infinity](hyp:b), [the compression of b onto the first N coordinates belongs
to the complex linear span of the matrix-entry fields](goal). -/
lemma finiteCompressionField_mem_matrixEntryFieldSpan (N : ℕ)
    (b : CompactOperatorFields X) :
    finiteCompressionField N b ∈ matrixEntryFieldSpan (X := X) := by
  rw [finiteCompressionField_matrixExpansion]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.subset_span ⟨
    (operatorFieldCoefficient b i j, ((i : ℕ), (j : ℕ))), rfl⟩

/-- On a Hausdorff space, [every continuous compact-operator field vanishing at infinity
lies in the uniform operator-norm closure of the complex linear span of matrix-entry
fields](goal). -/
lemma matrixEntryFieldSpan_dense [T2Space X] :
    ∀ b : CompactOperatorFields X,
      b ∈ closure (matrixEntryFieldSpan (X := X) : Set (CompactOperatorFields X)) := by
  intro b
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hconv := Metric.tendsto_nhds.mp (finiteCompressionField_tendsto b) ε hε
  obtain ⟨N, hN⟩ := hconv.exists
  refine ⟨finiteCompressionField N b,
    finiteCompressionField_mem_matrixEntryFieldSpan N b, ?_⟩
  simpa only [dist_comm] using hN

/-- On a locally compact Hausdorff space, [the scalar corner is full: every closed
two-sided ideal of the compact-operator fields that contains the scalar corner is the
whole algebra](goal). -/
lemma scalarCornerEmbedding_full [T2Space X] [LocallyCompactSpace X] :
    Helpers.IsFullInclusion (scalarCornerEmbedding (X := X)) := by
  intro J hJ hcorner
  have hspan : ∀ b : CompactOperatorFields X,
      b ∈ matrixEntryFieldSpan (X := X) → b ∈ J := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨q, rfl⟩
      exact matrixEntryField_mem_closedIdeal_of_scalarCorner J hJ hcorner
        q.1 q.2.1 q.2.2
    | zero => exact J.zero_mem
    | add b₁ b₂ hb₁ hb₂ ih₁ ih₂ => exact J.add_mem ih₁ ih₂
    | smul c b hb ih =>
      exact Helpers.smul_mem_closedTwoSidedIdeal J hJ c b ih
  have hspanSubset :
      (matrixEntryFieldSpan (X := X) : Set (CompactOperatorFields X)) ⊆
        (J : Set (CompactOperatorFields X)) := by
    intro b hb
    exact hspan b hb
  apply le_antisymm
  · exact le_top
  · intro b hb
    exact closure_minimal hspanSubset hJ (matrixEntryFieldSpan_dense b)

/-- For [a locally compact Hausdorff space X](hyp:X), the [zero-extension map](goal)
sends each continuous complex-valued function vanishing at infinity to its continuous
extension on the one-point compactification, with value zero at infinity; it preserves
addition, multiplication, complex scalar multiplication, and complex conjugation. -/
noncomputable def scalarC0OnePointExtension [T2Space X] [LocallyCompactSpace X] :
    ScalarFunctions X →⋆ₙₐ[ℂ] C(OnePoint X, ℂ) where
  toFun f := OnePoint.continuousMapMk f.toContinuousMap 0 (by
    rw [Filter.coclosedCompact_eq_cocompact]
    exact zero_at_infty f)
  map_zero' := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp [OnePoint.continuousMapMk]
    | coe x => simp [OnePoint.continuousMapMk]

  map_add' f g := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp [OnePoint.continuousMapMk]
    | coe x => simp [OnePoint.continuousMapMk]
  map_mul' f g := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp [OnePoint.continuousMapMk]
    | coe x => simp [OnePoint.continuousMapMk]
  map_smul' c f := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp [OnePoint.continuousMapMk]
    | coe x => simp [OnePoint.continuousMapMk]
  map_star' f := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp [OnePoint.continuousMapMk]
    | coe x => simp [OnePoint.continuousMapMk]

/-- For [a locally compact Hausdorff space X](hyp:X), the [unitization map](goal)
identifies a pair consisting of a complex constant and a continuous function vanishing at
infinity with their sum on X and the constant at infinity, preserving the unital complex
algebra operations and complex conjugation. -/
noncomputable def scalarC0UnitizationMap [T2Space X] [LocallyCompactSpace X] :
    Unitization ℂ (ScalarFunctions X) →⋆ₐ[ℂ] C(OnePoint X, ℂ) :=
  Unitization.starLift (scalarC0OnePointExtension (X := X))

/-- On a locally compact Hausdorff space, for [an element z of the unitization of the
continuous scalar functions vanishing at infinity](hyp:z), [its associated continuous
function on the one-point compactification has value equal to the constant part of z at
infinity](goal). -/
@[simp] lemma scalarC0UnitizationMap_apply_infty [T2Space X] [LocallyCompactSpace X]
    (z : Unitization ℂ (ScalarFunctions X)) :
    scalarC0UnitizationMap z OnePoint.infty = z.fst := by
  simp [scalarC0UnitizationMap, scalarC0OnePointExtension, Unitization.starLift,
    NonUnitalAlgHom.toAlgHom, OnePoint.continuousMapMk]

/-- On a locally compact Hausdorff space, for [an element z of the unitization of the
continuous scalar functions vanishing at infinity](hyp:z) and [a point x of the original
space](hyp:x), [the associated function at x equals the constant part of z plus its
vanishing-at-infinity part evaluated at x](goal). -/
@[simp] lemma scalarC0UnitizationMap_apply_coe [T2Space X] [LocallyCompactSpace X]
    (z : Unitization ℂ (ScalarFunctions X)) (x : X) :
    scalarC0UnitizationMap z x = z.fst + z.snd x := by
  simp [scalarC0UnitizationMap, scalarC0OnePointExtension, Unitization.starLift,
    NonUnitalAlgHom.toAlgHom, OnePoint.continuousMapMk]

/-- On a locally compact Hausdorff space, [distinct elements of the unitization of the
continuous scalar functions vanishing at infinity give distinct continuous functions on
the one-point compactification](goal). -/
lemma scalarC0UnitizationMap_injective [T2Space X] [LocallyCompactSpace X] :
    Function.Injective (scalarC0UnitizationMap (X := X)) := by
  intro a b hab
  apply Unitization.ext
  · simpa only [scalarC0UnitizationMap_apply_infty] using
      congrArg (fun q : C(OnePoint X, ℂ) ↦ q OnePoint.infty) hab
  · ext x
    have hx : a.fst + a.snd x = b.fst + b.snd x := by
      simpa only [scalarC0UnitizationMap_apply_coe] using
        congrArg (fun q : C(OnePoint X, ℂ) ↦ q (x : OnePoint X)) hab
    have hc : a.fst = b.fst := by
      simpa only [scalarC0UnitizationMap_apply_infty] using
        congrArg (fun q : C(OnePoint X, ℂ) ↦ q OnePoint.infty) hab
    rw [hc] at hx
    exact add_left_cancel hx

/-- On a locally compact Hausdorff space, [every continuous complex-valued function on
the one-point compactification comes from an element of the unitization of the continuous
scalar functions vanishing at infinity](goal). -/
lemma scalarC0UnitizationMap_surjective [T2Space X] [LocallyCompactSpace X] :
    Function.Surjective (scalarC0UnitizationMap (X := X)) := by
  intro G
  let c : ℂ := G OnePoint.infty
  have hGlim : Tendsto (fun x : X ↦ G x) (coclosedCompact X) (nhds c) := by
    exact (OnePoint.continuousAt_infty' (f := G)).mp G.continuous.continuousAt
  let f : ScalarFunctions X :=
    { toFun := fun x ↦ G x - c
      continuous_toFun :=
        (G.continuous.comp OnePoint.continuous_coe).sub continuous_const
      zero_at_infty' := by
        rw [← Filter.coclosedCompact_eq_cocompact]
        simpa [c] using hGlim.sub_const c }
  refine ⟨Unitization.mk (c, f), ?_⟩
  ext z
  induction z using OnePoint.rec with
  | infty => simp [c, scalarC0UnitizationMap_apply_infty]
  | coe x => simp [c, f, scalarC0UnitizationMap_apply_coe]

-- keep: This equivalence identifies scalar C0 unitization with its one-point compactification.
/-- For [a locally compact Hausdorff space X](hyp:X), the [unitization equivalence](goal)
is the bijection preserving the unital complex algebra operations and complex conjugation
between the unitization of the continuous scalar functions vanishing at infinity and the
continuous complex-valued functions on the one-point compactification, given by adding
the constant part to the function part. -/
noncomputable def scalarC0UnitizationStarAlgEquiv [T2Space X] [LocallyCompactSpace X] :
    Unitization ℂ (ScalarFunctions X) ≃⋆ₐ[ℂ] C(OnePoint X, ℂ) :=
  StarAlgEquiv.ofBijective (scalarC0UnitizationMap (X := X))
    ⟨scalarC0UnitizationMap_injective, scalarC0UnitizationMap_surjective⟩

/-- In a nonzero complex C*-algebra, if [an element a](hyp:a) [is self-adjoint](hyp:ha)
and [differs from every real multiple of the identity](hyp:hscalar), then [its real
spectrum contains at least two distinct points](goal). -/
lemma selfAdjoint_spectrum_nontrivial_of_not_scalar
    {A : Type*} [CStarAlgebra A] [Nontrivial A] (a : A) (ha : IsSelfAdjoint a)
    (hscalar : ∀ r : ℝ, a ≠ algebraMap ℝ A r) : (spectrum ℝ a).Nontrivial := by
  by_contra hspec
  have hsub : ∀ x ∈ spectrum ℝ a, ∀ y ∈ spectrum ℝ a, x = y := by
    intro x hx y hy
    by_contra hxy
    exact hspec ⟨x, hx, y, hy, hxy⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ∈ spectrum ℝ a :=
    ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) a ha
  apply hscalar r
  apply CFC.eq_algebraMap_of_spectrum_subset_singleton a r
  intro x hx
  exact Set.mem_singleton_iff.mpr (hsub x hx r hr)

/-- On [a subset S of the real line](hyp:S), for [a real threshold c](hyp:c), the
[upper ramp](goal) is the continuous real-valued function equal to the larger of zero
and the amount by which its input exceeds c. -/
def cfcRampAbove {S : Set ℝ} (c : ℝ) : C(S, ℝ) where
  toFun x := max (x.1 - c) 0
  continuous_toFun :=
    (continuous_subtype_val.sub continuous_const).max continuous_const

/-- On [a subset S of the real line](hyp:S), for [a real threshold c](hyp:c), the
[lower ramp](goal) is the continuous real-valued function equal to the larger of zero
and the amount by which its input falls below c. -/
def cfcRampBelow {S : Set ℝ} (c : ℝ) : C(S, ℝ) where
  toFun x := max (c - x.1) 0
  continuous_toFun :=
    (continuous_const.sub continuous_subtype_val).max continuous_const

/-- If [a subset of the real line contains at least two distinct points](hyp:hS), then
[there are two nonzero continuous real-valued functions on it whose pointwise product is
identically zero](goal). -/
lemma exists_nonzero_disjoint_real_continuousMaps {S : Set ℝ} (hS : S.Nontrivial) :
    ∃ f g : C(S, ℝ), f ≠ 0 ∧ g ≠ 0 ∧ f * g = 0 := by
  obtain ⟨r, hr, s, hs, hrs⟩ := hS
  have hex : ∃ l u : ℝ, l ∈ S ∧ u ∈ S ∧ l < u := by
    rcases lt_or_gt_of_ne hrs with hlt | hlt
    · exact ⟨r, s, hr, hs, hlt⟩
    · exact ⟨s, r, hs, hr, hlt⟩
  obtain ⟨l, u, hl, hu, hlu⟩ := hex
  let c : ℝ := (l + u) / 2
  have hlc : l < c := by dsimp [c]; linarith
  have hcu : c < u := by dsimp [c]; linarith
  let f : C(S, ℝ) := cfcRampAbove (S := S) c
  let g : C(S, ℝ) := cfcRampBelow (S := S) c
  have hfval : f ⟨u, hu⟩ = u - c := by
    simp [f, cfcRampAbove, max_eq_left (le_of_lt (show 0 < u - c by linarith))]
  have hgval : g ⟨l, hl⟩ = c - l := by
    simp [g, cfcRampBelow, max_eq_left (le_of_lt (show 0 < c - l by linarith))]
  have hf : f ≠ 0 := by
    intro h
    have heval := congrArg (fun q : C(S, ℝ) ↦ q ⟨u, hu⟩) h
    rw [hfval] at heval
    exact (ne_of_gt (show 0 < u - c by linarith)) heval
  have hg : g ≠ 0 := by
    intro h
    have heval := congrArg (fun q : C(S, ℝ) ↦ q ⟨l, hl⟩) h
    rw [hgval] at heval
    exact (ne_of_gt (show 0 < c - l by linarith)) heval
  refine ⟨f, g, hf, hg, ?_⟩
  ext x
  by_cases hx : x.1 ≤ c
  · change max (x.1 - c) 0 * max (c - x.1) 0 = 0
    rw [max_eq_right (sub_nonpos.mpr hx)]
    simp
  · have hcx : c ≤ x.1 := le_of_not_ge hx
    change max (x.1 - c) 0 * max (c - x.1) 0 = 0
    rw [max_eq_right (sub_nonpos.mpr hcx)]
    simp

/-- For [a bounded linear operator T on a complex Hilbert space](hyp:T) that
[is self-adjoint](hyp:hT), and [continuous real-valued functions f and g on its real
spectrum](hyp:f,g) whose [pointwise product is zero](hyp:hfg), [applying f and g to T by
continuous functional calculus gives operators whose outputs are orthogonal](goal) for
[any input vectors x and y in the Hilbert space](hyp:x,y). -/
lemma cfcHom_ranges_orthogonal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (f g : C(spectrum ℝ T, ℝ)) (hfg : f * g = 0) (x y : H) :
    inner ℂ ((cfcHom hT f) x) ((cfcHom hT g) y) = 0 := by
  let F := cfcHom hT f
  let G := cfcHom hT g
  have hFsa : IsSelfAdjoint F := cfcHom_predicate hT f
  have hFG : F * G = 0 := by
    calc
      F * G = cfcHom hT (f * g) := ((cfcHom hT).map_mul f g).symm
      _ = 0 := by rw [hfg, map_zero]
  calc
    inner ℂ (F x) (G y) = inner ℂ x (F.adjoint (G y)) := by
      rw [← F.adjoint_inner_right]
    _ = inner ℂ x (F (G y)) := by rw [hFsa.adjoint_eq]
    _ = 0 := by
      have hzero : F (G y) = 0 := by
        have h := congrArg (fun Q : H →L[ℂ] H ↦ Q y) hFG
        simpa only [mul_apply_eq_comp, zero_apply] using h
      simp [hzero]

/-- For [an irreducible Hilbert-space representation of a complex C*-algebra](hyp:π)
in which [all elements commute](hyp:hmul), [an element a](hyp:a) that
[is self-adjoint](hyp:ha) [is represented by a real multiple of the identity
operator](goal). -/
lemma commutative_irreducible_rep_selfAdjoint_scalar
    {A : Type*} [CStarAlgebra A] (π : Helpers.HilbertRepresentation A)
    (hmul : ∀ a b : A, a * b = b * a) (a : A) (ha : IsSelfAdjoint a) :
    ∃ r : ℝ, π.ρ a = algebraMap ℝ (π.H →L[ℂ] π.H) r := by
  classical
  by_contra hscalar
  have hnotScalar : ∀ r : ℝ, π.ρ a ≠ algebraMap ℝ (π.H →L[ℂ] π.H) r := by
    intro r hr
    exact hscalar ⟨r, hr⟩
  letI : Nontrivial π.H := π.nontrivial
  have hT : IsSelfAdjoint (π.ρ a) := by
    change star (π.ρ a) = π.ρ a
    rw [← map_star, ha]
  have hspec := selfAdjoint_spectrum_nontrivial_of_not_scalar (π.ρ a) hT hnotScalar
  obtain ⟨f, g, hf, hg, hfg⟩ :=
    exists_nonzero_disjoint_real_continuousMaps (S := spectrum ℝ (π.ρ a)) hspec
  let F : π.H →L[ℂ] π.H := cfcHom hT f
  let G : π.H →L[ℂ] π.H := cfcHom hT g
  have hF : F ≠ 0 := by
    intro h
    apply hf
    apply cfcHom_injective hT
    simpa [F] using h
  have hG : G ≠ 0 := by
    intro h
    apply hg
    apply cfcHom_injective hT
    simpa [G] using h
  let R := LinearMap.range F.toLinearMap
  let W := R.topologicalClosure
  have hRinvariant (b : A) : R ∈ Module.End.invtSubmodule (π.ρ b) := by
    have hab : Commute a b := hmul a b
    have hTb : Commute (π.ρ a) (π.ρ b) := hab.map π.ρ
    have hFb : Commute F (π.ρ b) := hT.commute_cfcHom hT hTb f
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    rcases hx with ⟨y, rfl⟩
    refine ⟨π.ρ b y, ?_⟩
    have hpoint : π.ρ b (F y) = F (π.ρ b y) := by
      have h := congrArg (fun Q : π.H →L[ℂ] π.H ↦ Q y) hFb.eq.symm
      simpa only [mul_apply_eq_comp] using h
    exact hpoint.symm
  have hWinvariant : ∀ (b : A) (x : π.H), x ∈ W → π.ρ b x ∈ W := by
    intro b x hx
    have hWb := Submodule.topologicalClosure_mem_invtSubmodule
      (f := π.ρ b) (hRinvariant b)
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at hWb
    exact hWb x hx
  have hWclosed : IsClosed (W : Set π.H) := Submodule.isClosed_topologicalClosure R
  have hWnebot : W ≠ ⊥ := by
    intro hbot
    have hRW : R ≤ W := Submodule.le_topologicalClosure R
    have hRbot : R = ⊥ := by
      rw [hbot] at hRW
      exact le_antisymm hRW bot_le
    have hFzero : F = 0 := by
      ext x
      have hx : F x ∈ R := LinearMap.mem_range_self F.toLinearMap x
      rw [hRbot] at hx
      simpa using hx
    exact hF hFzero
  have hRangeOrth : LinearMap.range G.toLinearMap ≤ Rᗮ := by
    intro y hy
    rcases hy with ⟨v, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro x hx
    rcases hx with ⟨u, rfl⟩
    exact cfcHom_ranges_orthogonal (π.ρ a) hT f g hfg u v
  have hRangeOrthW : LinearMap.range G.toLinearMap ≤ Wᗮ := by
    rw [Submodule.orthogonal_closure]
    exact hRangeOrth
  rcases π.irreducible W hWclosed hWinvariant with hbot | htop
  · exact hWnebot hbot
  · have hGzero : G = 0 := by
      ext x
      have hx : G x ∈ LinearMap.range G.toLinearMap := LinearMap.mem_range_self G.toLinearMap x
      have hxbot : G x ∈ (⊥ : Submodule ℂ π.H) := by
        simpa [htop] using hRangeOrthW hx
      simpa using hxbot
    exact hG hGzero

/-- For [an irreducible Hilbert-space representation of a complex C*-algebra](hyp:π)
in which [all elements commute](hyp:hmul), [any element a of the algebra](hyp:a)
[is represented by a complex multiple of the identity operator](goal). -/
lemma commutative_irreducible_rep_scalar
    {A : Type*} [CStarAlgebra A] (π : Helpers.HilbertRepresentation A)
    (hmul : ∀ a b : A, a * b = b * a) (a : A) :
    ∃ z : ℂ, π.ρ a = algebraMap ℂ (π.H →L[ℂ] π.H) z := by
  obtain ⟨r, hr⟩ := commutative_irreducible_rep_selfAdjoint_scalar π hmul
    (ℜ a : A) (ℜ a).property
  obtain ⟨s, hs⟩ := commutative_irreducible_rep_selfAdjoint_scalar π hmul
    (ℑ a : A) (ℑ a).property
  refine ⟨(r : ℂ) + I * (s : ℂ), ?_⟩
  calc
    π.ρ a = π.ρ ((ℜ a : A) + I • (ℑ a : A)) := by
      rw [realPart_add_I_smul_imaginaryPart]
    _ = algebraMap ℝ (π.H →L[ℂ] π.H) r +
        I • algebraMap ℝ (π.H →L[ℂ] π.H) s := by rw [map_add, map_smul, hr, hs]
    _ = algebraMap ℂ (π.H →L[ℂ] π.H) ((r : ℂ) + I * (s : ℂ)) := by
      simp only [Algebra.algebraMap_eq_smul_one]
      calc
        r • (1 : π.H →L[ℂ] π.H) + I • (s • (1 : π.H →L[ℂ] π.H)) =
            (r : ℂ) • (1 : π.H →L[ℂ] π.H) +
              I • ((s : ℂ) • (1 : π.H →L[ℂ] π.H)) := by
          rw [← Complex.coe_smul r, ← Complex.coe_smul s]
        _ = ((r : ℂ) + I * (s : ℂ)) • (1 : π.H →L[ℂ] π.H) := by
          rw [add_smul, smul_smul]

lemma commutative_irreducible_rep_character
    {A : Type*} [CStarAlgebra A] (π : Helpers.HilbertRepresentation A)
    (hmul : ∀ a b : A, a * b = b * a) :
    ∃ χ : A →⋆ₐ[ℂ] ℂ, ∀ (a : A) (x : π.H), π.ρ a x = χ a • x := by
  classical
  letI : Nontrivial π.H := π.nontrivial
  let scalar : A → ℂ := fun a ↦ Classical.choose (commutative_irreducible_rep_scalar π hmul a)
  have hscalar (a : A) :
      π.ρ a = algebraMap ℂ (π.H →L[ℂ] π.H) (scalar a) :=
    Classical.choose_spec (commutative_irreducible_rep_scalar π hmul a)
  have hinj : Function.Injective (algebraMap ℂ (π.H →L[ℂ] π.H)) :=
    FaithfulSMul.algebraMap_injective ℂ (π.H →L[ℂ] π.H)
  let χAlg : A →ₐ[ℂ] ℂ :=
    { toFun := scalar
      map_one' := by
        apply hinj
        calc
          algebraMap ℂ (π.H →L[ℂ] π.H) (scalar 1) = π.ρ 1 := (hscalar 1).symm
          _ = 1 := representation_map_one π
          _ = algebraMap ℂ (π.H →L[ℂ] π.H) 1 := by simp
      map_mul' := by
        intro a b
        apply hinj
        calc
          algebraMap ℂ (π.H →L[ℂ] π.H) (scalar (a * b)) = π.ρ (a * b) :=
            (hscalar (a * b)).symm
          _ = π.ρ a * π.ρ b := map_mul _ _ _
          _ = algebraMap ℂ (π.H →L[ℂ] π.H) (scalar a * scalar b) := by
            rw [hscalar a, hscalar b, map_mul]
      map_zero' := by
        apply hinj
        calc
          algebraMap ℂ (π.H →L[ℂ] π.H) (scalar 0) = π.ρ 0 := (hscalar 0).symm
          _ = 0 := map_zero _
          _ = algebraMap ℂ (π.H →L[ℂ] π.H) 0 := by simp
      map_add' := by
        intro a b
        apply hinj
        calc
          algebraMap ℂ (π.H →L[ℂ] π.H) (scalar (a + b)) = π.ρ (a + b) :=
            (hscalar (a + b)).symm
          _ = π.ρ a + π.ρ b := map_add _ _ _
          _ = algebraMap ℂ (π.H →L[ℂ] π.H) (scalar a + scalar b) := by
            rw [hscalar a, hscalar b, map_add]
      commutes' r := by
        apply hinj
        calc
          algebraMap ℂ (π.H →L[ℂ] π.H) (scalar (algebraMap ℂ A r)) =
              π.ρ (algebraMap ℂ A r) := (hscalar _).symm
          _ = r • (π.ρ 1) := by
            rw [Algebra.algebraMap_eq_smul_one, map_smul]
          _ = algebraMap ℂ (π.H →L[ℂ] π.H) r := by
            rw [representation_map_one π]
            simpa only [Algebra.algebraMap_eq_smul_one]
    }
  let χ : A →⋆ₐ[ℂ] ℂ :=
    { χAlg with
      map_star' := by
        intro a
        apply hinj
        calc
          algebraMap ℂ (π.H →L[ℂ] π.H) (scalar (star a)) = π.ρ (star a) :=
            (hscalar (star a)).symm
          _ = star (π.ρ a) := map_star _ _
          _ = star (algebraMap ℂ (π.H →L[ℂ] π.H) (scalar a)) := by rw [hscalar a]
          _ = algebraMap ℂ (π.H →L[ℂ] π.H) (star (scalar a)) := by
            simp only [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    }
  refine ⟨χ, ?_⟩
  intro a x
  change (π.ρ a) x = χ a • x
  calc
    π.ρ a x = (algebraMap ℂ (π.H →L[ℂ] π.H) (scalar a)) x := by rw [hscalar a]
    _ = scalar a • x := by simp [Algebra.algebraMap_eq_smul_one]
    _ = χ a • x := rfl

open scoped Topology

universe u v

private lemma hilbertRepresentation_eq_zero_of_all_apply_eq_zero
    {A : Type u} [NonUnitalCStarAlgebra A]
    (π : Helpers.HilbertRepresentation.{u, v} A) {z : π.H}
    (h : ∀ a : A, π.ρ a z = 0) : z = 0 := by
  let R := ⨆ a : A, LinearMap.range (π.ρ a).toLinearMap
  have hzorthR : z ∈ Rᗮ := by
    change z ∈ (⨆ a : A, LinearMap.range (π.ρ a).toLinearMap)ᗮ
    rw [← Submodule.iInf_orthogonal]
    change z ∈ ⨅ a : A, (LinearMap.range (π.ρ a).toLinearMap)ᗮ
    rw [Submodule.mem_iInf]
    intro a
    rw [ContinuousLinearMap.orthogonal_range]
    apply LinearMap.mem_ker.mpr
    have hstar : π.ρ (star a) z = 0 := h (star a)
    rw [map_star, ContinuousLinearMap.star_eq_adjoint] at hstar
    change (π.ρ a).adjoint.toLinearMap z = 0 at hstar
    exact hstar
  have hzorth : z ∈ R.topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure]
    exact hzorthR
  rw [Helpers.HilbertRepresentation.nondegenerate_operatorRanges π,
    Submodule.top_orthogonal_eq_bot] at hzorth
  simpa using hzorth

/- The next lemma isolates the reverse-compression irreducibility argument.
`happrox` is the strong approximate-identity property on the scalar corner's
essential space; its concrete C₀(X) instance is not asserted here. -/
set_option maxHeartbeats 1000000 in
-- keep: This invariant-subspace criterion is reused in point-evaluation classification.
/-- On a locally compact Hausdorff space, let [an irreducible Hilbert-space representation
of the compact-operator fields](hyp:π) and [a sequence e of continuous scalar functions
vanishing at infinity](hyp:e) satisfy [that the represented scalar corners of e converge
to the identity on each vector in the scalar corner's essential space](hyp:happrox).
If [a linear subspace V of the representation space](hyp:V) [is closed](hyp:hV),
[is contained in that essential space](hyp:hVE), and [is invariant under every represented
scalar-corner function](hyp:hinv), then [V is either zero or the entire essential
space](goal). -/
lemma scalarCornerEssentialSpace_invariant_irreducible
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (e : ℕ → ScalarFunctions X)
    (happrox : ∀ z : π.H,
      z ∈ Helpers.hereditaryEssentialSpace (scalarCornerEmbedding (X := X)) π →
      Tendsto (fun n ↦ π.ρ (scalarCornerEmbedding (e n)) z) atTop (𝓝 z))
    (V : Submodule ℂ π.H) (hV : IsClosed (V : Set π.H))
    (hVE : V ≤ Helpers.hereditaryEssentialSpace (scalarCornerEmbedding (X := X)) π)
    (hinv : ∀ f : ScalarFunctions X, ∀ z ∈ V,
      π.ρ (scalarCornerEmbedding f) z ∈ V) :
    V = ⊥ ∨ V = Helpers.hereditaryEssentialSpace (scalarCornerEmbedding (X := X)) π := by
  classical
  let E := Helpers.hereditaryEssentialSpace (scalarCornerEmbedding (X := X)) π
  by_cases hbot : V = ⊥
  · exact Or.inl hbot
  right
  have hex : ∃ z : π.H, z ∈ V ∧ z ≠ 0 := by
    by_contra hn
    apply hbot
    apply le_antisymm _ bot_le
    intro z hz
    by_contra hzne
    exact hn ⟨z, hz, hzne⟩
  obtain ⟨z, hzV, hzne⟩ := hex
  let S : Submodule ℂ π.H := Submodule.span ℂ
    (Set.range fun a : CompactOperatorFields X ↦ π.ρ a z)
  let W := S.topologicalClosure
  have hWclosed : IsClosed (W : Set π.H) := Submodule.isClosed_topologicalClosure S
  have hWinv : ∀ a : CompactOperatorFields X, ∀ y ∈ W, π.ρ a y ∈ W := by
    intro a y hy
    have hle : S ≤ W.comap (π.ρ a).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b, rfl⟩
      change π.ρ a (π.ρ b z) ∈ W
      have hmul : π.ρ (a * b) z = π.ρ a (π.ρ b z) := by
        rw [map_mul, mul_apply_eq_comp]
      rw [← hmul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a * b, rfl⟩)
    have hclosed : IsClosed ((W.comap (π.ρ a).toLinearMap : Submodule ℂ π.H) : Set π.H) :=
      hWclosed.preimage (π.ρ a).continuous
    have hclosure := Submodule.topologicalClosure_minimal _ hle hclosed
    exact hclosure hy
  have hWtop : W = ⊤ := by
    rcases π.irreducible W hWclosed hWinv with hbot | htop
    · have hforall : ∀ a : CompactOperatorFields X, π.ρ a z = 0 := by
        intro a
        have hzW : π.ρ a z ∈ W := Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨a, rfl⟩)
        rw [hbot] at hzW
        simpa using hzW
      have hzero := hilbertRepresentation_eq_zero_of_all_apply_eq_zero π hforall
      exact False.elim (hzne hzero)
    · exact htop
  have hgenerator : ∀ f : ScalarFunctions X, ∀ a : CompactOperatorFields X,
      π.ρ (scalarCornerEmbedding f) (π.ρ a z) ∈ V := by
    intro f a
    let F : π.H →L[ℂ] π.H := (π.ρ (scalarCornerEmbedding f)).comp (π.ρ a)
    have hlimit : Tendsto
        (fun n ↦ F (π.ρ (scalarCornerEmbedding (e n)) z)) atTop (𝓝 (F z)) :=
      F.continuous.tendsto z |>.comp (happrox z (hVE hzV))
    have hseq : ∀ n, F (π.ρ (scalarCornerEmbedding (e n)) z) ∈ V := by
      intro n
      change π.ρ (scalarCornerEmbedding f)
        (π.ρ a (π.ρ (scalarCornerEmbedding (e n)) z)) ∈ V
      have hact : π.ρ (scalarCornerEmbedding f)
          (π.ρ a (π.ρ (scalarCornerEmbedding (e n)) z)) =
          π.ρ (scalarCornerEmbedding f * a * scalarCornerEmbedding (e n)) z := by
        simp only [map_mul, mul_apply_eq_comp]
      have htotal : π.ρ (scalarCornerEmbedding f)
          (π.ρ a (π.ρ (scalarCornerEmbedding (e n)) z)) =
          π.ρ (scalarCornerEmbedding (f * scalarCornerCoefficient a * e n)) z := by
        calc
          _ = π.ρ (scalarCornerEmbedding f * a * scalarCornerEmbedding (e n)) z := hact
          _ = π.ρ (scalarCornerEmbedding (f * scalarCornerCoefficient a * e n)) z :=
            congrArg (fun c : CompactOperatorFields X ↦ π.ρ c z)
              (scalarCornerEmbedding_sandwich f (e n) a)
      rw [htotal]
      exact hinv (f * scalarCornerCoefficient a * e n) z hzV
    have hmem := hV.mem_of_tendsto hlimit (Filter.Eventually.of_forall hseq)
    change π.ρ (scalarCornerEmbedding f) (π.ρ a z) ∈ V at hmem
    exact hmem
  have hall : ∀ f : ScalarFunctions X, ∀ y : π.H,
      π.ρ (scalarCornerEmbedding f) y ∈ V := by
    intro f y
    let T := π.ρ (scalarCornerEmbedding f)
    have hspan : S ≤ V.comap T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro v ⟨a, rfl⟩
      exact hgenerator f a
    have hclosed : IsClosed ((V.comap T.toLinearMap : Submodule ℂ π.H) : Set π.H) :=
      hV.preimage T.continuous
    have hclosure : S.topologicalClosure ≤ V.comap T.toLinearMap :=
      Submodule.topologicalClosure_minimal S hspan hclosed
    change W ≤ V.comap T.toLinearMap at hclosure
    rw [hWtop] at hclosure
    exact hclosure (by simp)
  have hE : E ≤ V := by
    change (⨆ f : ScalarFunctions X,
      LinearMap.range (π.ρ (scalarCornerEmbedding f)).toLinearMap).topologicalClosure ≤ V
    apply Submodule.topologicalClosure_minimal
    · apply iSup_le
      intro f
      rintro y ⟨u, rfl⟩
      exact hall f u
    · exact hV
  exact le_antisymm hVE hE

/-- On a locally compact Hausdorff space, for [a continuous complex-valued function g
vanishing at infinity](hyp:g) and [a real error tolerance ε](hyp:ε) that
[is strictly positive](hyp:hε), [there is a continuous complex-valued cutoff function
vanishing at infinity, with compact support and absolute value at most one everywhere,
such that multiplying g by this cutoff changes g by less than ε in the uniform norm](goal). -/
lemma scalarC0_compact_cutoff_approximation [T2Space X]
    [LocallyCompactSpace X] (g : ScalarFunctions X) (ε : ℝ) (hε : 0 < ε) :
    ∃ χ : ScalarFunctions X, HasCompactSupport χ ∧
      (∀ x, ‖χ x‖ ≤ 1) ∧ ‖g - χ * g‖ < ε := by
  classical
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have htail : ∀ᶠ x in cocompact X, dist (g x) 0 < δ :=
    Metric.tendsto_nhds.mp (zero_at_infty g) δ hδ
  obtain ⟨T, hTcompact, hTout⟩ := mem_cocompact.mp htail
  let K : Set X := {x | δ ≤ dist (g x) 0}
  have hKclosed : IsClosed K :=
    isClosed_Ici.preimage ((map_continuous g).dist continuous_const)
  have hKT : K ⊆ T := by
    intro x hx
    change δ ≤ dist (g x) 0 at hx
    by_contra hxT
    exact (not_lt_of_ge hx) (hTout hxT)
  have hKcompact : IsCompact K := hTcompact.of_isClosed_subset hKclosed hKT
  obtain ⟨u, huone, hucompact, _, hurange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hKcompact isOpen_univ
      (fun _ _ ↦ trivial)
  let q : X → ℂ := fun x ↦ (u x : ℂ)
  have hqsupport : tsupport q ⊆ tsupport u := by
    apply closure_mono
    intro x hx
    simpa only [Function.mem_support, q, ne_eq, Complex.ofReal_eq_zero] using hx
  have hqcompact : HasCompactSupport q :=
    hucompact.of_isClosed_subset (isClosed_tsupport q) hqsupport
  let χ : ScalarFunctions X := ⟨⟨q, by fun_prop⟩, hqcompact.is_zero_at_infty⟩
  have hχcompact : HasCompactSupport χ := hqcompact
  have hχnorm (x : X) : ‖χ x‖ ≤ 1 := by
    change ‖(u x : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hurange x).1]
    exact (hurange x).2
  have hχone {x : X} (hx : x ∈ K) : χ x = 1 := by
    change (u x : ℂ) = 1
    rw [huone hx]
    norm_num
  have hcoeff : ‖g - χ * g‖ ≤ 2 * δ := by
    change ‖(g - χ * g).toBCF‖ ≤ 2 * δ
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖g x - χ x * g x‖ ≤ 2 * δ
    by_cases hx : x ∈ K
    · rw [hχone hx]
      simp
      positivity
    · have hgsmall : ‖g x‖ < δ := by
        have hnot : ¬ δ ≤ dist (g x) 0 := by simpa [K] using hx
        have hdist := lt_of_not_ge hnot
        simpa only [dist_eq_norm, sub_zero] using hdist
      calc
        ‖g x - χ x * g x‖ ≤ ‖g x‖ + ‖χ x * g x‖ := norm_sub_le _ _
        _ = ‖g x‖ + ‖χ x‖ * ‖g x‖ := by rw [norm_mul]
        _ ≤ ‖g x‖ + 1 * ‖g x‖ := by gcongr; exact hχnorm x
        _ = 2 * ‖g x‖ := by ring
        _ ≤ 2 * δ := by nlinarith [norm_nonneg (g x)]
  refine ⟨χ, hχcompact, hχnorm, ?_⟩
  calc
    ‖g - χ * g‖ ≤ 2 * δ := hcoeff
    _ < ε := by dsimp [δ]; linarith

end Papers.LiminaryCharacterization20261113
