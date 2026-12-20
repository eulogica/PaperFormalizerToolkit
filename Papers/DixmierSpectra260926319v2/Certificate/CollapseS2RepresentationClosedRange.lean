module
public import Mathlib.Topology.Sequences
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2DenseCoordinateTopology
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2DenseCoordinatePointwiseCauchy
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PointwiseLimitOperator
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2RepresentationLimitMultiplication
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2RepresentationLimitLinearStar

/-!
PF-046 continuation: sequentially close the fixed-carrier representation image.

Given a convergent sequence of countable dense-coordinate evaluations of representations on one
fixed Hilbert space, the earlier PF-046 modules extend the limit to every algebra/vector pair.
The pointwise operator limits are then assembled into a unital complex-linear, multiplicative,
star-preserving map. This realizes the coordinate-product limit. Sequential closedness of the
image, and hence closedness when the countable product is first countable, follows.

This is only the fixed-H closed-range step. It does not establish irreducibility as a G_delta,
the projective intertwiner selector, or Lemma 2.6 as a whole. No literature result is assumed.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2RepresentationClosedRange

open Filter
open scoped Topology CStarAlgebra
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2DenseCoordinateTopology
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2DenseCoordinatePointwiseCauchy
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PointwiseLimitOperator
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2RepresentationLimitMultiplication
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2RepresentationLimitLinearStar

universe u v

variable {D : Type u} {H : Type v}
  [CStarAlgebra D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A₀ : Set D} {V₀ : Set H}

/-- The pointwise limit of a sequence of fixed-H representations at an unrestricted pair `(a,x)`.
The dense-coordinate convergence and density hypotheses ensure the limit exists. -/
noncomputable def representationLimitValue
    (π : ℕ → RepOn D H) (z : A₀ → V₀ → H)
    (hCoord : Tendsto (fun n => countableEval D H A₀ V₀ (π n)) atTop (𝓝 z))
    (hA₀ : Dense A₀) (hV₀ : Dense V₀) (a : D) (x : H) : H :=
  Classical.choose
    (exists_tendsto_eval_of_countableEval_tendsto π z hCoord hA₀ hV₀ a x)

theorem representationLimitValue_tendsto
    (π : ℕ → RepOn D H) (z : A₀ → V₀ → H)
    (hCoord : Tendsto (fun n => countableEval D H A₀ V₀ (π n)) atTop (𝓝 z))
    (hA₀ : Dense A₀) (hV₀ : Dense V₀) (a : D) (x : H) :
    Tendsto (fun n => π n a x) atTop
      (𝓝 (representationLimitValue π z hCoord hA₀ hV₀ a x)) :=
  Classical.choose_spec
    (exists_tendsto_eval_of_countableEval_tendsto π z hCoord hA₀ hV₀ a x)

/-- For each algebra element, the pointwise strong limit is represented by a continuous linear
operator. Its contractive estimate is supplied by the pointwise-limit operator module. -/
noncomputable def representationLimitOperator
    (π : ℕ → RepOn D H) (z : A₀ → V₀ → H)
    (hCoord : Tendsto (fun n => countableEval D H A₀ V₀ (π n)) atTop (𝓝 z))
    (hA₀ : Dense A₀) (hV₀ : Dense V₀) (a : D) : H →L[ℂ] H :=
  Classical.choose
    (exists_representation_eval_limit_operator π a
      (representationLimitValue π z hCoord hA₀ hV₀ a)
      (fun x => representationLimitValue_tendsto π z hCoord hA₀ hV₀ a x))

theorem representationLimitOperator_apply
    (π : ℕ → RepOn D H) (z : A₀ → V₀ → H)
    (hCoord : Tendsto (fun n => countableEval D H A₀ V₀ (π n)) atTop (𝓝 z))
    (hA₀ : Dense A₀) (hV₀ : Dense V₀) (a : D) (x : H) :
    representationLimitOperator π z hCoord hA₀ hV₀ a x =
      representationLimitValue π z hCoord hA₀ hV₀ a x :=
  (Classical.choose_spec
    (exists_representation_eval_limit_operator π a
      (representationLimitValue π z hCoord hA₀ hV₀ a)
      (fun y => representationLimitValue_tendsto π z hCoord hA₀ hV₀ a y))).1 x

theorem representationLimitOperator_tendsto
    (π : ℕ → RepOn D H) (z : A₀ → V₀ → H)
    (hCoord : Tendsto (fun n => countableEval D H A₀ V₀ (π n)) atTop (𝓝 z))
    (hA₀ : Dense A₀) (hV₀ : Dense V₀) (a : D) (x : H) :
    Tendsto (fun n => π n a x) atTop
      (𝓝 (representationLimitOperator π z hCoord hA₀ hV₀ a x)) := by
  rw [representationLimitOperator_apply]
  exact representationLimitValue_tendsto π z hCoord hA₀ hV₀ a x

/-- Assemble the unrestricted pointwise limits into a unital `*`-representation on the same
Hilbert space. Every algebraic field is proved by passing to the pointwise strong limit. -/
noncomputable def representationLimitRep
    (π : ℕ → RepOn D H) (z : A₀ → V₀ → H)
    (hCoord : Tendsto (fun n => countableEval D H A₀ V₀ (π n)) atTop (𝓝 z))
    (hA₀ : Dense A₀) (hV₀ : Dense V₀) : RepOn D H := by
  let T : D → H →L[ℂ] H := representationLimitOperator π z hCoord hA₀ hV₀
  have hT : ∀ a x, Tendsto (fun n => π n a x) atTop (𝓝 (T a x)) := by
    intro a x
    exact representationLimitOperator_tendsto π z hCoord hA₀ hV₀ a x
  exact
    { toFun := T
      map_zero' := by
        ext x
        exact pointwise_limit_map_zero π T hT x
      map_add' := by
        intro a b
        ext x
        exact pointwise_limit_map_add π T hT a b x
      map_one' := by
        ext x
        exact pointwise_limit_map_one π T hT x
      map_mul' := by
        intro a b
        ext x
        exact pointwise_limit_map_mul π T hT a b x
      commutes' := by
        intro c
        ext x
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        rw [pointwise_limit_map_smul π T hT c 1 x]
        rw [pointwise_limit_map_one π T hT x]
        simp
      map_star' := by
        intro a
        exact pointwise_limit_map_star π T hT a }

theorem countableEval_representationLimitRep_eq
    (π : ℕ → RepOn D H) (z : A₀ → V₀ → H)
    (hCoord : Tendsto (fun n => countableEval D H A₀ V₀ (π n)) atTop (𝓝 z))
    (hA₀ : Dense A₀) (hV₀ : Dense V₀) :
    countableEval D H A₀ V₀ (representationLimitRep π z hCoord hA₀ hV₀) = z := by
  funext a x
  have hCoordEval : Continuous (fun w : A₀ → V₀ → H => w a x) :=
    (continuous_apply x).comp (continuous_apply a)
  have hLeft : Tendsto (fun n => π n (a : D) (x : H)) atTop (𝓝 (z a x)) := by
    simpa [Function.comp_def, countableEval] using
      (hCoordEval.tendsto z).comp hCoord
  have hRight : Tendsto (fun n => π n (a : D) (x : H)) atTop
      (𝓝 (representationLimitRep π z hCoord hA₀ hV₀ a x)) := by
    exact representationLimitOperator_tendsto π z hCoord hA₀ hV₀ a x
  exact (tendsto_nhds_unique hLeft hRight).symm

/-- A convergent sequence in the countable-coordinate image has its limit in the image.
This sequential closedness theorem is the core fixed-carrier range result. -/
theorem countableEval_range_isSeqClosed
    [Countable A₀] [Countable V₀] [PolishSpace H]
    (hA₀ : Dense A₀) (hV₀ : Dense V₀) :
    IsSeqClosed (Set.range (countableEval D H A₀ V₀)) := by
  intro f p hf hlim
  classical
  let π : ℕ → RepOn D H := fun n => Classical.choose (hf n)
  have hπ : ∀ n, countableEval D H A₀ V₀ (π n) = f n := by
    intro n
    exact Classical.choose_spec (hf n)
  have hCoord : Tendsto (fun n => countableEval D H A₀ V₀ (π n)) atTop (𝓝 p) := by
    have hEq : (fun n => countableEval D H A₀ V₀ (π n)) = f := funext hπ
    rw [hEq]
    exact hlim
  refine ⟨representationLimitRep π p hCoord hA₀ hV₀, ?_⟩
  exact countableEval_representationLimitRep_eq π p hCoord hA₀ hV₀

/-- For countable dense coordinate sets and Polish `H`, the image of fixed-H representations in
the coordinate product is closed. The product is first countable, so sequential closedness
suffices. -/
theorem countableEval_range_isClosed
    [Countable A₀] [Countable V₀] [PolishSpace H]
    (hA₀ : Dense A₀) (hV₀ : Dense V₀) :
    IsClosed (Set.range (countableEval D H A₀ V₀)) := by
  haveI : FirstCountableTopology (A₀ → V₀ → H) := inferInstance
  exact (isSeqClosed_iff_isClosed).mp (countableEval_range_isSeqClosed hA₀ hV₀)

/-- Under the explicit pointwise-SOT topology, the fixed-H representation space is Polish when
its countable dense-coordinate image is closed. Here closedness is supplied by
`countableEval_range_isClosed`; this theorem does not assert the irreducible Gδ or the full
Lemma 2.6 selector conclusion. -/
theorem polish_representationSpace_pointwiseSOT
    [Countable A₀] [Countable V₀] [PolishSpace H]
    (hA₀ : Dense A₀) (hV₀ : Dense V₀) :
    @PolishSpace (RepOn D H) (pointwiseSOTTopology D H) := by
  letI : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
  have hEmbed :
      @Topology.IsEmbedding (RepOn D H) (A₀ → V₀ → H)
        (pointwiseSOTTopology D H) inferInstance (countableEval D H A₀ V₀) := by
    refine ⟨⟨?_⟩, ?_⟩
    · simpa [countableCoordinateTopology] using
        pointwiseSOTTopology_eq_countableCoordinateTopology D H A₀ V₀ hA₀ hV₀
    · exact countableEval_injective D H hA₀ hV₀
  have hClosedRange : IsClosed (Set.range (countableEval D H A₀ V₀)) :=
    countableEval_range_isClosed hA₀ hV₀
  have hClosedEmbedding :
      @Topology.IsClosedEmbedding (RepOn D H) (A₀ → V₀ → H)
        (pointwiseSOTTopology D H) inferInstance (countableEval D H A₀ V₀) :=
    ⟨hEmbed, hClosedRange⟩
  exact polish_pointwiseSOT_of_closedEmbedding D H hClosedEmbedding
end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2RepresentationClosedRange

end
