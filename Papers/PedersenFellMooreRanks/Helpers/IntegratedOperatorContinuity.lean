module
public import Papers.PedersenFellMooreRanks.Helpers.FullGroupCStarAlgebra
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Integrated coefficients of converging unitary operators

Pointwise strong convergence of unitary operators on a fixed Hilbert carrier gives convergence
of integrated Haar-L1 coefficients by dominated convergence. Contractivity gives a uniform
Lipschitz bound in the C*-algebra variable, so the dense L1 image extends the conclusion to
every full group C*-algebra element. The Hilbert carrier need not be finite-dimensional.
-/

@[expose] public section

universe u v
namespace Papers.PedersenFellMooreRanks
open Filter MeasureTheory
open scoped Topology InnerProductSpace CStarAlgebra
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For [a locally compact group](hyp:G), [a complex Hilbert space](hyp:E), and
[a multiplicative family of bounded linear operators](hyp:R) whose operators
[are unitary](hyp:hU) and [depend continuously on the group element when applied to
each vector](hyp:hcont), the [associated strongly continuous unitary representation](goal)
has this Hilbert space and these operators. -/
def operatorRepresentationOn (R : G →* (E →L[ℂ] E))
    (hU : ∀ g, star (R g) * R g = 1 ∧ R g * star (R g) = 1)
    (hcont : ∀ ξ, Continuous (fun g ↦ R g ξ)) :
    StronglyContinuousUnitaryRepresentation.{u, v} G where
  H := E
  op := R
  map_one := R.map_one
  map_mul := R.map_mul
  isUnitary := hU
  stronglyContinuous := hcont

/-- If [a bounded linear operator followed by its adjoint gives the identity](hyp:hT),
then [applying the operator to any vector
preserves its norm](goal). -/
lemma unitaryOperator_norm (T : E →L[ℂ] E) (hT : star T * T = 1) (ξ : E) : ‖T ξ‖ = ‖ξ‖ := by
  exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).mpr hT ξ

/-- If [the representing operators are unitary](hyp:hU) and [their action on each
vector is continuous in the group element](hyp:hcont), then [the matrix coefficient
of the operator integrated against an integrable function equals the Haar integral
of that function times the corresponding matrix coefficient of the group operators](goal). -/
lemma integratedOperatorOn_coefficient (R : G →* (E →L[ℂ] E))
    (hU : ∀ g, star (R g) * R g = 1 ∧ R g * star (R g) = 1)
    (hcont : ∀ ξ, Continuous (fun g ↦ R g ξ))
    (f : HaarL1 G) (ξ η : E) :
    ⟪η, (integratedL1Form G (operatorRepresentationOn G E R hU hcont) f) ξ⟫_ℂ =
      ∫ g, f g * ⟪η, R g ξ⟫_ℂ ∂Measure.haar (G := G) := by
  let hf : HaarL1Representative G f :=
    ⟨fun g ↦ f g, Filter.EventuallyEq.rfl, (Lp.memLp f).aestronglyMeasurable⟩
  let D := Classical.choice (blackadar_integrated_l1_form_exists G
    (fullGroupCStarConstruction G).l1 (operatorRepresentationOn G E R hU hcont))
  exact D.coefficient_formula f hf ξ η

/-- Suppose [all operators in a sequence and its limiting representation are
unitary](hyp:hU), [each representation acts continuously on every vector](hyp:hcont),
and [the operators converge on every group element and vector](hyp:hR). Then
[integrating against any fixed Haar-integrable function gives convergent matrix
coefficients for every fixed pair of vectors](goal). -/
lemma integratedOperatorOn_coefficient_tendsto
    (R : Option ℕ → G →* (E →L[ℂ] E))
    (hU : ∀ i g, star (R i g) * R i g = 1 ∧ R i g * star (R i g) = 1)
    (hcont : ∀ i ξ, Continuous (fun g ↦ R i g ξ))
    (hR : ∀ g ξ, Tendsto (fun n ↦ R (some n) g ξ) atTop (𝓝 (R none g ξ)))
    (f : HaarL1 G) (ξ η : E) :
    Tendsto (fun n ↦ ⟪η, (integratedL1Form G
      (operatorRepresentationOn G E (R (some n)) (hU (some n)) (hcont (some n))) f) ξ⟫_ℂ) atTop
      (𝓝 ⟪η, (integratedL1Form G
        (operatorRepresentationOn G E (R none) (hU none) (hcont none)) f) ξ⟫_ℂ) := by
  have hbound_int : Integrable (fun g ↦ ‖f g‖ * ‖η‖ * ‖ξ‖) (Measure.haar (G := G)) :=
    ((L1.integrable_coeFn f).norm.mul_const ‖η‖).mul_const ‖ξ‖
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun g ↦ f g * ⟪η, R (some n) g ξ⟫_ℂ) (Measure.haar (G := G)) :=
    (Lp.memLp f).aestronglyMeasurable.mul
      (continuous_const.inner (hcont (some n) ξ)).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ g ∂Measure.haar (G := G),
      ‖f g * ⟪η, R (some n) g ξ⟫_ℂ‖ ≤ ‖f g‖ * ‖η‖ * ‖ξ‖ := by
    apply Filter.Eventually.of_forall
    intro g
    rw [norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_inner_le_norm η (R (some n) g ξ)).trans_eq
      (congrArg (fun r : ℝ ↦ ‖η‖ * r) (unitaryOperator_norm E _ (hU (some n) g).1 ξ))
  have hlim : ∀ᵐ g ∂Measure.haar (G := G),
      Tendsto (fun n ↦ f g * ⟪η, R (some n) g ξ⟫_ℂ) atTop
        (𝓝 (f g * ⟪η, R none g ξ⟫_ℂ)) :=
    Filter.Eventually.of_forall (fun g ↦ tendsto_const_nhds.mul
      (tendsto_const_nhds.inner (hR g ξ)))
  have h := tendsto_integral_of_dominated_convergence
    (fun g ↦ ‖f g‖ * ‖η‖ * ‖ξ‖) hmeas hbound_int hbound hlim
  convert h using 1
  · funext n
    exact integratedOperatorOn_coefficient G E _ _ _ f ξ η
  · exact congrArg (𝓝 ·) (integratedOperatorOn_coefficient G E _ _ _ f ξ η)


/-- If [the representing operators are unitary](hyp:hU) and [act continuously on
each vector as the group element varies](hyp:hcont), then [the absolute value of
each integrated matrix coefficient is at most the product of the two vector norms
and the norm of the full group C*-algebra element](goal). -/
lemma integratedOperatorOn_coefficient_bound (R : G →* (E →L[ℂ] E))
    (hU : ∀ g, star (R g) * R g = 1 ∧ R g * star (R g) = 1)
    (hcont : ∀ ξ, Continuous (fun g ↦ R g ξ))
    (a : FullGroupCStarAlgebra G) (ξ η : E) :
    ‖⟪η, (integratedForm G (operatorRepresentationOn G E R hU hcont) a) ξ⟫_ℂ‖ ≤
      (‖η‖ * ‖ξ‖) * ‖a‖ := by
  let π := operatorRepresentationOn G E R hU hcont
  calc
    _ ≤ ‖η‖ * ‖(integratedForm G π a) ξ‖ := norm_inner_le_norm _ _
    _ ≤ ‖η‖ * (‖integratedForm G π a‖ * ‖ξ‖) :=
      mul_le_mul_of_nonneg_left ((integratedForm G π a).le_opNorm ξ) (norm_nonneg _)
    _ ≤ ‖η‖ * (‖a‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le (integratedForm G π) a)
        (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- If [the representing operators are unitary](hyp:hU) and [act continuously on
each vector as the group element varies](hyp:hcont), then [the integrated matrix
coefficient for two fixed vectors is a Lipschitz function of the full group
C*-algebra element, with constant equal to the product of the vector norms](goal). -/
lemma integratedOperatorOn_coefficient_lipschitz (R : G →* (E →L[ℂ] E))
    (hU : ∀ g, star (R g) * R g = 1 ∧ R g * star (R g) = 1)
    (hcont : ∀ ξ, Continuous (fun g ↦ R g ξ)) (ξ η : E) :
    LipschitzWith (‖η‖₊ * ‖ξ‖₊)
      (fun a : FullGroupCStarAlgebra G ↦
        ⟪η, (integratedForm G (operatorRepresentationOn G E R hU hcont) a) ξ⟫_ℂ) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, dist_eq_norm]
  have hsub :
      ⟪η, (integratedForm G (operatorRepresentationOn G E R hU hcont) a) ξ⟫_ℂ -
        ⟪η, (integratedForm G (operatorRepresentationOn G E R hU hcont) b) ξ⟫_ℂ =
      ⟪η, (integratedForm G (operatorRepresentationOn G E R hU hcont) (a - b)) ξ⟫_ℂ := by
    calc
      _ = ⟪η, (integratedForm G (operatorRepresentationOn G E R hU hcont) a) ξ -
          (integratedForm G (operatorRepresentationOn G E R hU hcont) b) ξ⟫_ℂ :=
        (inner_sub_right _ _ _).symm
      _ = _ := congrArg (fun T : E →L[ℂ] E ↦ ⟪η, T ξ⟫_ℂ)
        (map_sub (integratedForm G (operatorRepresentationOn G E R hU hcont)) a b).symm
  rw [hsub]
  simpa only [NNReal.coe_mul, coe_nnnorm] using
    integratedOperatorOn_coefficient_bound G E R hU hcont (a - b) ξ η

/-- [The canonical map from Haar-integrable functions into the full group
C*-algebra has dense image](goal). -/
lemma fullGroupCStarL1_denseRange : DenseRange (fun f : HaarL1 G ↦
    fullGroupCStarCompletionMap G
      (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)) := by
  let N := (fullGroupCStarConstruction G).completion.nullSubmodule
  have hrange : Set.range (fun f : HaarL1 G ↦
      fullGroupCStarCompletionMap G (Submodule.mkQ N f)) =
      Set.range (fullGroupCStarCompletionMap G) := by
    ext x
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨Submodule.mkQ N f, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective N q
      exact ⟨f, rfl⟩
  change Dense _
  rw [hrange]
  exact (fullGroupCStarConstruction G).completion.dense_range

/-- Suppose [all operators in a sequence and its limiting representation are
unitary](hyp:hU), [each representation acts continuously on every vector](hyp:hcont),
and [the operators converge on every group element and vector](hyp:hR). Then
[the integrated matrix coefficients converge for every fixed full group C*-algebra
element and pair of vectors](goal). -/
lemma integratedOperatorOn_full_coefficient_tendsto
    (R : Option ℕ → G →* (E →L[ℂ] E))
    (hU : ∀ i g, star (R i g) * R i g = 1 ∧ R i g * star (R i g) = 1)
    (hcont : ∀ i ξ, Continuous (fun g ↦ R i g ξ))
    (hR : ∀ g ξ, Tendsto (fun n ↦ R (some n) g ξ) atTop (𝓝 (R none g ξ)))
    (a : FullGroupCStarAlgebra G) (ξ η : E) :
    Tendsto (fun n ↦ ⟪η, (integratedForm G
      (operatorRepresentationOn G E (R (some n)) (hU (some n)) (hcont (some n))) a) ξ⟫_ℂ) atTop
      (𝓝 ⟪η, (integratedForm G
        (operatorRepresentationOn G E (R none) (hU none) (hcont none)) a) ξ⟫_ℂ) := by
  let C (i : Option ℕ) (b : FullGroupCStarAlgebra G) : ℂ :=
    ⟪η, (integratedForm G (operatorRepresentationOn G E (R i) (hU i) (hcont i)) b) ξ⟫_ℂ
  have hLip (i : Option ℕ) : LipschitzWith (‖η‖₊ * ‖ξ‖₊) (C i) :=
    integratedOperatorOn_coefficient_lipschitz G E (R i) (hU i) (hcont i) ξ η
  have hEqui : Equicontinuous (fun n : ℕ ↦ C (some n)) :=
    (LipschitzWith.uniformEquicontinuous _ _ (fun n ↦ hLip (some n))).equicontinuous
  have hclosed : IsClosed {b : FullGroupCStarAlgebra G |
      Tendsto (fun n ↦ C (some n) b) atTop (𝓝 (C none b))} :=
    hEqui.isClosed_setOfPred_tendsto (hLip none).continuous
  have hsubset : Set.range (fun f : HaarL1 G ↦ fullGroupCStarCompletionMap G
      (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)) ⊆
      {b : FullGroupCStarAlgebra G | Tendsto (fun n ↦ C (some n) b) atTop (𝓝 (C none b))} := by
    rintro b ⟨f, rfl⟩
    have hcoef (i : Option ℕ) : C i (fullGroupCStarCompletionMap G
        (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)) =
        ⟪η, (integratedL1Form G
          (operatorRepresentationOn G E (R i) (hU i) (hcont i)) f) ξ⟫_ℂ :=
      congrArg (fun T : E →L[ℂ] E ↦ ⟪η, T ξ⟫_ℂ)
        (integratedForm_agrees G (operatorRepresentationOn G E (R i) (hU i) (hcont i)) f)
    change Tendsto _ atTop (𝓝 _)
    simpa only [hcoef] using
      integratedOperatorOn_coefficient_tendsto G E R hU hcont hR f ξ η
  apply closure_minimal hsubset hclosed
  rw [(show Dense _ from fullGroupCStarL1_denseRange G).closure_eq]
  trivial

end Papers.PedersenFellMooreRanks
