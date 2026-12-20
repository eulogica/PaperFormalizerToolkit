module
public import Papers.PedersenFellMooreRanks.Helpers.FullGroupCStarAlgebra
public import Papers.PedersenFellMooreRanks.Helpers.SeminormCompletionMaps
public import Papers.PedersenFellMooreRanks.Helpers.HaarFiberIntegral
public import Papers.PedersenFellMooreRanks.Helpers.HaarSplitCoordinates
public import Papers.PedersenFellMooreRanks.Helpers.External.OAI.Pontryagin.Translation

/-!
# Full group C*-algebra maps from split Haar coordinates

The actual fiber integral has the integrated inflation profile. Integrated operators detect
universal-null defects, so it induces a C*-homomorphism without an assumed convolution-Fubini
identity. An integral-one kernel supplies a bounded linear section in full seminorms, proving
surjectivity on the completed algebras. The kernel is scaled by the reciprocal Haar scalar;
the integrated tensor factorization proves the required bound for every unitary representation.

The only additional mathematical postulates used here are the project's two registered Haar
L1-algebra and integrated-L1-form source leaves. Completion, surjectivity, Haar normalization,
fiber integration, and the tensor bound are proved in Lean.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped CStarAlgebra
namespace Papers.PedersenFellMooreRanks
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [LocallyCompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

/-- For [a group homomorphism from G to K](hyp:q) that [is continuous](hyp:hq) and
[a strongly continuous unitary representation of K](hyp:π), the
[pulled-back representation of G](goal) acts by applying the representation to the image
of each group element. -/
noncomputable def fullGroupInflation (q : G →* K) (hq : Continuous q)
    (π : StronglyContinuousUnitaryRepresentation.{v, w} K) :
    StronglyContinuousUnitaryRepresentation.{u, w} G where
  H := π.H
  op g := π.op (q g)
  map_one := by rw [q.map_one, π.map_one]
  map_mul g h := by rw [q.map_mul, π.map_mul]
  isUnitary g := π.isUnitary (q g)
  stronglyContinuous ξ := (π.stronglyContinuous ξ).comp hq

/-- If [every unitary representation integrates an integrable function to the zero
operator](hyp:hf), [the function has full group C*-seminorm zero](goal). -/
lemma fullGroupSeminorm_eq_zero_of_integrated_zero (f : HaarL1 K)
    (hf : ∀ π : StronglyContinuousUnitaryRepresentation.{v, v} K,
      integratedL1Form K π f = 0) :
    HaarUniversal.seminorm K (haarL1GroupAlgebra K) f = 0 := by
  apply le_antisymm _ (apply_nonneg _ _)
  apply HaarUniversal.seminorm_le K (haarL1GroupAlgebra K) (le_refl 0)
  intro π
  change ‖integratedL1Form K π f‖ ≤ 0
  rw [hf π, norm_zero]

/-- Suppose [the group homomorphism is continuous](hyp:hq) and
[the linear map on integrable functions intertwines integration with pulling back every
unitary representation of K](hyp:hT). Then [the map does not increase the full group
C*-seminorm](goal). -/
lemma fullGroupMap_seminorm_le (q : G →* K) (hq : Continuous q)
    (T : HaarL1 G →ₗ[ℂ] HaarL1 K)
    (hT : ∀ (π : StronglyContinuousUnitaryRepresentation.{v, v} K) f,
      integratedL1Form K π (T f) = integratedL1Form G (fullGroupInflation q hq π) f)
    (f : HaarL1 G) :
    HaarUniversal.seminorm K (haarL1GroupAlgebra K) (T f) ≤
      HaarUniversal.seminorm G (haarL1GroupAlgebra G) f := by
  apply HaarUniversal.seminorm_le K (haarL1GroupAlgebra K) (apply_nonneg _ _)
  intro π
  change ‖integratedL1Form K π (T f)‖ ≤ _
  rw [hT]
  exact HaarUniversal.operator_le_anyUniverse G _ _ f

/-- If [the group homomorphism is continuous](hyp:hq) and [the linear map intertwines
integration with pulling back every unitary representation of K](hyp:hT), then
[mapping a convolution and convolving the mapped functions differ by an element of full
group C*-seminorm zero](goal). -/
lemma fullGroupMap_mul_defect_zero (q : G →* K) (hq : Continuous q)
    (T : HaarL1 G →ₗ[ℂ] HaarL1 K)
    (hT : ∀ (π : StronglyContinuousUnitaryRepresentation.{v, v} K) f,
      integratedL1Form K π (T f) = integratedL1Form G (fullGroupInflation q hq π) f)
    (f g : HaarL1 G) :
    HaarUniversal.seminorm K (haarL1GroupAlgebra K)
      (T ((haarL1GroupAlgebra G).convolution f g) -
        (haarL1GroupAlgebra K).convolution (T f) (T g)) = 0 := by
  apply fullGroupSeminorm_eq_zero_of_integrated_zero
  intro π
  rw [map_sub, hT]
  have hg := (Classical.choice (blackadar_integrated_l1_form_exists G
    (haarL1GroupAlgebra G) (fullGroupInflation q hq π))).preserves_convolution f g
  have hk := (Classical.choice (blackadar_integrated_l1_form_exists K
    (haarL1GroupAlgebra K) π)).preserves_convolution (T f) (T g)
  change integratedL1Form G (fullGroupInflation q hq π)
    ((haarL1GroupAlgebra G).convolution f g) =
      integratedL1Form G (fullGroupInflation q hq π) f *
        integratedL1Form G (fullGroupInflation q hq π) g at hg
  change integratedL1Form K π ((haarL1GroupAlgebra K).convolution (T f) (T g)) =
    integratedL1Form K π (T f) * integratedL1Form K π (T g) at hk
  rw [hg, hk, hT, hT, sub_self]

/-- If [the group homomorphism is continuous](hyp:hq) and [the linear map intertwines
integration with pulling back every unitary representation of K](hyp:hT), then
[mapping the involution of a function and taking the involution of its image differ by an
element of full group C*-seminorm zero](goal). -/
lemma fullGroupMap_star_defect_zero (q : G →* K) (hq : Continuous q)
    (T : HaarL1 G →ₗ[ℂ] HaarL1 K)
    (hT : ∀ (π : StronglyContinuousUnitaryRepresentation.{v, v} K) f,
      integratedL1Form K π (T f) = integratedL1Form G (fullGroupInflation q hq π) f)
    (f : HaarL1 G) :
    HaarUniversal.seminorm K (haarL1GroupAlgebra K)
      (T ((haarL1GroupAlgebra G).involution f) -
        (haarL1GroupAlgebra K).involution (T f)) = 0 := by
  apply fullGroupSeminorm_eq_zero_of_integrated_zero
  intro π
  rw [map_sub, hT]
  have hg := (Classical.choice (blackadar_integrated_l1_form_exists G
    (haarL1GroupAlgebra G) (fullGroupInflation q hq π))).preserves_involution f
  have hk := (Classical.choice (blackadar_integrated_l1_form_exists K
    (haarL1GroupAlgebra K) π)).preserves_involution (T f)
  change integratedL1Form G (fullGroupInflation q hq π)
    ((haarL1GroupAlgebra G).involution f) =
      star (integratedL1Form G (fullGroupInflation q hq π) f) at hg
  change integratedL1Form K π ((haarL1GroupAlgebra K).involution (T f)) =
    star (integratedL1Form K π (T f)) at hk
  rw [hg, hk, hT, sub_self]


/-- For [a group homomorphism from G to K](hyp:q) that [is continuous](hyp:hq) and
[a complex-linear map between their Haar integrable function spaces](hyp:T) that
[intertwines integration with pulling back every unitary representation of K](hyp:hT),
the [induced homomorphism of full group C*-algebras](goal) is obtained by
[regarding the linear map as a map of the convolution algebras](step:1) and
[extending it to their C*-completions](step:2). -/
noncomputable def fullGroupCStarMap (q : G →* K) (hq : Continuous q)
    (T : HaarL1 G →ₗ[ℂ] HaarL1 K)
    (hT : ∀ (π : StronglyContinuousUnitaryRepresentation.{v, v} K) f,
      integratedL1Form K π (T f) = integratedL1Form G (fullGroupInflation q hq π) f) :
    FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] FullGroupCStarAlgebra K := by
  let Tg : HaarUniversal.Algebra G (haarL1GroupAlgebra G) →ₗ[ℂ]
      HaarUniversal.Algebra K (haarL1GroupAlgebra K) :=
    { toFun := T, map_add' := map_add T, map_smul' := map_smul T }
  exact CanonicalCStarCompletion.mapLinear
    (HaarUniversal.data G (haarL1GroupAlgebra G)) (HaarUniversal.data K (haarL1GroupAlgebra K))
    Tg (fullGroupMap_mul_defect_zero q hq T hT)
    (fullGroupMap_star_defect_zero q hq T hT) (fullGroupMap_seminorm_le q hq T hT)

/-- If [the group homomorphism is continuous](hyp:hq) and [the linear map intertwines
integration with pulling back every unitary representation of K](hyp:hT), then
[the induced C*-algebra map sends the canonical image of any integrable function to the
canonical image of its linear-map image](goal). -/
lemma fullGroupCStarMap_denseImage (q : G →* K) (hq : Continuous q)
    (T : HaarL1 G →ₗ[ℂ] HaarL1 K)
    (hT : ∀ (π : StronglyContinuousUnitaryRepresentation.{v, v} K) f,
      integratedL1Form K π (T f) = integratedL1Form G (fullGroupInflation q hq π) f)
    (f : HaarL1 G) :
    fullGroupCStarMap q hq T hT (fullGroupCStarCompletionMap G
      (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)) =
      fullGroupCStarCompletionMap K
        (Submodule.mkQ (fullGroupCStarConstruction K).completion.nullSubmodule (T f)) :=
  CanonicalCStarCompletion.mapLinear_of
    (HaarUniversal.data G (haarL1GroupAlgebra G))
    (HaarUniversal.data K (haarL1GroupAlgebra K))
    {toFun := T, map_add' := map_add T, map_smul' := map_smul T}
    (fullGroupMap_mul_defect_zero q hq T hT)
    (fullGroupMap_star_defect_zero q hq T hT) (fullGroupMap_seminorm_le q hq T hT) f

-- keep: Preserve the verified public fullGroupCStarMap_integrated interface in FullGroupCStarQuotient from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- If [the group homomorphism is continuous](hyp:hq) and [the linear map intertwines
integration with pulling back every unitary representation of K](hyp:hT), then
[composing an integrated representation with the induced C*-algebra map gives the
integrated pulled-back representation](goal). -/
lemma fullGroupCStarMap_integrated (q : G →* K) (hq : Continuous q)
    (T : HaarL1 G →ₗ[ℂ] HaarL1 K)
    (hT : ∀ (π : StronglyContinuousUnitaryRepresentation.{v, v} K) f,
      integratedL1Form K π (T f) = integratedL1Form G (fullGroupInflation q hq π) f)
    (π : StronglyContinuousUnitaryRepresentation.{v, v} K) :
    (integratedForm K π).comp (fullGroupCStarMap q hq T hT) =
      integratedForm G (fullGroupInflation q hq π) := by
  apply integratedForm_unique G (fullGroupInflation q hq π)
  intro f
  change integratedForm K π (fullGroupCStarMap q hq T hT _) = _
  rw [fullGroupCStarMap_denseImage, integratedForm_agrees, hT]

/-- Suppose [the group homomorphism is continuous](hyp:hq), [the linear map has the
integration identity for all unitary representations in the defining universe](hyp:hT),
and [the same identity holds for the representation under consideration](hyp:hπ).
Then [its integrated representation composed with the induced C*-algebra map equals
the integrated pulled-back representation](goal). -/
lemma fullGroupCStarMap_integrated_of_profile (q : G →* K) (hq : Continuous q)
    (T : HaarL1 G →ₗ[ℂ] HaarL1 K)
    (hT : ∀ (π : StronglyContinuousUnitaryRepresentation.{v, v} K) f,
      integratedL1Form K π (T f) = integratedL1Form G (fullGroupInflation q hq π) f)
    (π : StronglyContinuousUnitaryRepresentation.{v, w} K)
    (hπ : ∀ f, integratedL1Form K π (T f) =
      integratedL1Form G (fullGroupInflation q hq π) f) :
    (integratedForm K π).comp (fullGroupCStarMap q hq T hT) =
      integratedForm G (fullGroupInflation q hq π) := by
  apply integratedForm_unique G (fullGroupInflation q hq π)
  intro f
  change integratedForm K π (fullGroupCStarMap q hq T hT _) = _
  rw [fullGroupCStarMap_denseImage, integratedForm_agrees, hπ]

/-- Suppose [the group homomorphism is continuous](hyp:hq) and [the linear map
intertwines integration with pulling back unitary representations](hyp:hT).
If [a reverse linear map increases full C*-seminorm by at most a fixed real
factor](hyp:hS) and [composing it with the original map gives the identity](hyp:hTS),
then [the induced map of full group C*-algebras is surjective](goal). -/
lemma fullGroupCStarMap_surjective_of_bounded_section (q : G →* K) (hq : Continuous q)
    (T : HaarL1 G →ₗ[ℂ] HaarL1 K)
    (hT : ∀ (π : StronglyContinuousUnitaryRepresentation.{v, v} K) f,
      integratedL1Form K π (T f) = integratedL1Form G (fullGroupInflation q hq π) f)
    (S : HaarL1 K →ₗ[ℂ] HaarL1 G) (C : ℝ)
    (hS : ∀ f, HaarUniversal.seminorm G (haarL1GroupAlgebra G) (S f) ≤
      C * HaarUniversal.seminorm K (haarL1GroupAlgebra K) f)
    (hTS : ∀ f, T (S f) = f) : Function.Surjective (fullGroupCStarMap q hq T hT) := by
  apply CanonicalCStarCompletion.mapLinear_surjective_of_bounded_section
    (p := HaarUniversal.data G (haarL1GroupAlgebra G))
    (q := HaarUniversal.data K (haarL1GroupAlgebra K))
    (s := {toFun := S, map_add' := map_add S, map_smul' := map_smul S}) (C := C)
  · exact fullGroupMap_seminorm_le q hq T hT
  · exact hS
  · exact hTS

open MeasureTheory Measure
open scoped InnerProductSpace
/-- [The matrix coefficient of an integrated representation is the Haar integral of the
function multiplied by the corresponding matrix coefficient of the group
representation](goal). -/
lemma fullGroupIntegratedL1_coefficient (π : StronglyContinuousUnitaryRepresentation.{u, w} G)
    (f : HaarL1 G) (ξ η : π.H) :
    inner ℂ η (integratedL1Form G π f ξ) =
      ∫ g, f g * inner ℂ η (π.op g ξ) ∂haar (G := G) := by
  let hf : HaarL1Representative G f :=
    ⟨fun g ↦ f g, Filter.EventuallyEq.rfl, (Lp.memLp f).aestronglyMeasurable⟩
  exact (Classical.choice (blackadar_integrated_l1_form_exists G
    (fullGroupCStarConstruction G).l1 π)).coefficient_formula f hf ξ η

/-- Suppose [the coordinate identification carries the product measure to Haar
measure](hyp:he), [the group homomorphism is continuous](hyp:hq), and
[in these coordinates it returns the K coordinate](hyp:hqe). Then
[integrating the fiber integral in a representation of K equals integrating the original
function in the pulled-back representation of G](goal). -/
lemma coordinateL1FiberIntegral_integrated {N : Type*} [MeasurableSpace N]
    (μN : Measure N) [SFinite μN] [SFinite (haar (G := K))]
    (e : N × K ≃ᵐ G)
    (he : MeasurePreserving e (μN.prod (haar (G := K))) (haar (G := G)))
    (q : G →* K) (hq : Continuous q) (hqe : ∀ n k, q (e (n, k)) = k)
    (π : StronglyContinuousUnitaryRepresentation.{v, w} K) (f : HaarL1 G) :
    integratedL1Form K π
      (coordinateL1FiberIntegral μN (haar (G := K)) (haar (G := G)) e he f) =
        integratedL1Form G (fullGroupInflation q hq π) f := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_left ℂ
  intro η
  have hc : Continuous (fun k : K ↦ inner ℂ η (π.op k ξ)) :=
    continuous_const.inner (π.stronglyContinuous ξ)
  have hb (k : K) : ‖inner ℂ η (π.op k ξ)‖ ≤ ‖η‖*‖ξ‖ :=
    (norm_inner_le_norm η (π.op k ξ)).trans_eq
      (congrArg (fun r : ℝ ↦ ‖η‖*r) ((π.op k).norm_map_of_mem_unitary (π.isUnitary k) ξ))
  exact (fullGroupIntegratedL1_coefficient π _ ξ η).trans
    ((coordinateL1FiberIntegral_coefficient μN (haar (G := K)) (haar (G := G))
      e he q hqe f _ hc.aestronglyMeasurable (‖η‖*‖ξ‖) hb).trans
        (fullGroupIntegratedL1_coefficient (fullGroupInflation q hq π) f ξ η).symm)


open scoped NNReal
universe z
variable {N : Type z} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [LocallyCompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]

/-- For [a nonnegative scale factor](hyp:c) and [a Haar integrable kernel on N](hyp:φ),
the [rescaled kernel](goal) is the original kernel divided by the scale factor, viewed as
an integrable function for Haar measure multiplied by that factor. -/
noncomputable def scaledHaarKernel (c : ℝ≥0) (φ : HaarL1 N) :
    Lp ℂ 1 (c • haar (G := N)) :=
  (((L1.integrable_coeFn φ).const_mul (((c : ℝ) : ℂ)⁻¹)).smul_measure_nnreal (c := c)).toL1
    (fun n ↦ (((c : ℝ) : ℂ)⁻¹) * φ n)

omit [T2Space N] in
/-- For [a nonnegative Haar scale](hyp:c), [the rescaled kernel equals the original kernel
divided by the scale factor almost everywhere for the scaled Haar measure](goal). -/
lemma scaledHaarKernel_ae (c : ℝ≥0) (φ : HaarL1 N) :
    scaledHaarKernel c φ =ᵐ[c • haar (G := N)] (fun n ↦ (((c : ℝ) : ℂ)⁻¹) * φ n) :=
  Integrable.coeFn_toL1 _

omit [T2Space N] in
/-- For [a nonnegative Haar scale](hyp:c), if [the scale factor is positive](hyp:hc) and
[the original kernel has Haar integral one](hyp:hφ), then [the rescaled kernel has integral
one for the scaled Haar measure](goal). -/
lemma scaledHaarKernel_integral (c : ℝ≥0) (hc : 0 < c) (φ : HaarL1 N)
    (hφ : ∫ n, φ n ∂haar (G := N) = 1) :
    (∫ n, scaledHaarKernel c φ n ∂c • haar (G := N)) = 1 := by
  rw [integral_congr_ae (scaledHaarKernel_ae c φ), integral_smul_nnreal_measure,
    integral_const_mul, hφ]
  have hcc : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  change ((c : ℝ) : ℂ) * (((c : ℝ) : ℂ)⁻¹ * 1) = 1
  simp [hcc]

/-- For [a nonnegative Haar scale](hyp:c), if [the scale factor is positive](hyp:hc), then
[integrating the rescaled kernel against a representation's matrix coefficient using scaled
Haar measure gives the matrix
coefficient of the original kernel's integrated operator](goal). -/
lemma scaledHaarKernel_coefficient (c : ℝ≥0) (hc : 0 < c) (φ : HaarL1 N)
    (π : StronglyContinuousUnitaryRepresentation.{z, u} N) (ξ η : π.H) :
    (∫ n, scaledHaarKernel c φ n * inner ℂ η (π.op n ξ) ∂c • haar (G := N)) =
      inner ℂ η (integratedL1Form N π φ ξ) := by
  calc
    _ = ∫ n, ((((c : ℝ) : ℂ)⁻¹) * φ n) * inner ℂ η (π.op n ξ) ∂c • haar (G := N) := by
      apply integral_congr_ae
      filter_upwards [scaledHaarKernel_ae c φ] with n hn
      rw [hn]
    _ = _ := by
      rw [integral_smul_nnreal_measure]
      simp_rw [mul_assoc]
      rw [integral_const_mul, ← fullGroupIntegratedL1_coefficient]
      have hcc : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      change ((c : ℝ) : ℂ) * (((c : ℝ) : ℂ)⁻¹ * _) = _
      rw [← mul_assoc, mul_inv_cancel₀ hcc, one_mul]
/-- For [a nonnegative Haar scale](hyp:c), suppose [the scale is positive](hyp:hc),
[the coordinate identification preserves scaled product Haar measure](hyp:he),
[the homomorphism from N is continuous](hyp:hn),
[the homomorphism from K is continuous](hyp:hs), and [each coordinate pair maps to the
product of its two homomorphism images](hyp:heq). Then [integrating the coordinate tensor
of the rescaled kernel and a function on K gives the composition of their integrated
operators, with the K operator applied first](goal). -/
lemma coordinateL1Tensor_integrated_factorization [SFinite (haar (G := N))]
    [SFinite (haar (G := K))]
    (c : ℝ≥0) (hc : 0 < c) (φ : HaarL1 N)
    (e : N × K ≃ᵐ G)
    (he : MeasurePreserving e ((c • haar (G := N)).prod (haar (G := K)))
      (haar (G := G)))
    (n : N →* G) (hn : Continuous n) (s : K →* G) (hs : Continuous s)
    (heq : ∀ a b, e (a, b) = n a * s b)
    (σ : StronglyContinuousUnitaryRepresentation.{u, u} G) (f : HaarL1 K) :
    integratedL1Form G σ
      (coordinateL1Tensor (c • haar (G := N)) (haar (G := K)) (haar (G := G))
        e he (scaledHaarKernel c φ) f) =
      (show σ.H →L[ℂ] σ.H from integratedL1Form N (fullGroupInflation n hn σ) φ).comp
        (show σ.H →L[ℂ] σ.H from integratedL1Form K (fullGroupInflation s hs σ) f) := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_left ℂ
  intro η
  let A : σ.H →L[ℂ] σ.H := integratedL1Form N (fullGroupInflation n hn σ) φ
  have hχ : Continuous (fun g : G ↦ inner ℂ η (σ.op g ξ)) :=
    continuous_const.inner (σ.stronglyContinuous ξ)
  have hbound (g : G) : ‖inner ℂ η (σ.op g ξ)‖ ≤ ‖η‖ * ‖ξ‖ :=
    (norm_inner_le_norm η (σ.op g ξ)).trans_eq
      (congrArg (fun r : ℝ ↦ ‖η‖ * r)
        ((σ.op g).norm_map_of_mem_unitary (σ.isUnitary g) ξ))
  calc
    _ = ∫ b, f b * (∫ a, scaledHaarKernel c φ a *
        inner ℂ η (σ.op (e (a, b)) ξ) ∂c • haar (G := N)) ∂haar (G := K) :=
      (fullGroupIntegratedL1_coefficient σ _ ξ η).trans
        (coordinateL1Tensor_coefficient (c • haar (G := N)) (haar (G := K))
          (haar (G := G)) e he _ f _ hχ.aestronglyMeasurable _ hbound)
    _ = ∫ b, f b * inner ℂ η (A (σ.op (s b) ξ)) ∂haar (G := K) := by
      congr 1
      funext b
      congr 1
      have h := scaledHaarKernel_coefficient c hc φ
        (fullGroupInflation n hn σ) (σ.op (s b) ξ) η
      convert h using 1
      · congr 1
        funext a
        rw [heq, σ.map_mul]
        rfl
      · rfl
    _ = ∫ b, f b * inner ℂ (A.adjoint η) (σ.op (s b) ξ) ∂haar (G := K) := by
      simp_rw [A.adjoint_inner_left]
    _ = inner ℂ (A.adjoint η)
        (integratedL1Form K (fullGroupInflation s hs σ) f ξ) :=
      (fullGroupIntegratedL1_coefficient (fullGroupInflation s hs σ) f ξ
        (A.adjoint η)).symm
    _ = _ := A.adjoint_inner_left _ _
/-- For [a nonnegative Haar scale](hyp:c), suppose [the scale is positive](hyp:hc),
[the coordinates preserve scaled product Haar measure](hyp:he),
[the homomorphism from N is continuous](hyp:hn),
[the homomorphism from K is continuous](hyp:hs), and
[the coordinates are the product of their images](hyp:heq).
Then [the full C*-seminorm of the coordinate tensor with the rescaled kernel is at most
the original kernel's L1 norm times the function's full C*-seminorm on K](goal). -/
lemma coordinateL1Tensor_fullSeminorm_le [SFinite (haar (G := N))]
    [SFinite (haar (G := K))]
    (c : ℝ≥0) (hc : 0 < c) (φ : HaarL1 N)
    (e : N × K ≃ᵐ G)
    (he : MeasurePreserving e ((c • haar (G := N)).prod (haar (G := K)))
      (haar (G := G)))
    (n : N →* G) (hn : Continuous n) (s : K →* G) (hs : Continuous s)
    (heq : ∀ a b, e (a, b) = n a * s b) (f : HaarL1 K) :
    HaarUniversal.seminorm G (haarL1GroupAlgebra G)
      (coordinateL1Tensor (c • haar (G := N)) (haar (G := K)) (haar (G := G))
        e he (scaledHaarKernel c φ) f) ≤
      ‖φ‖ * HaarUniversal.seminorm K (haarL1GroupAlgebra K) f := by
  apply HaarUniversal.seminorm_le G (haarL1GroupAlgebra G)
    (mul_nonneg (norm_nonneg φ) (apply_nonneg _ _))
  intro σ
  change ‖integratedL1Form G σ _‖ ≤ _
  rw [coordinateL1Tensor_integrated_factorization c hc φ e he n hn s hs heq σ f]
  let A : σ.H →L[ℂ] σ.H := integratedL1Form N (fullGroupInflation n hn σ) φ
  let B : σ.H →L[ℂ] σ.H := integratedL1Form K (fullGroupInflation s hs σ) f
  have hA : ‖A‖ ≤ ‖φ‖ := by
    exact_mod_cast (Classical.choice (blackadar_integrated_l1_form_exists N
      (fullGroupCStarConstruction N).l1 (fullGroupInflation n hn σ))).norm_le φ
  have hB : ‖B‖ ≤ HaarUniversal.seminorm K (haarL1GroupAlgebra K) f :=
    HaarUniversal.operator_le_anyUniverse K _ (fullGroupInflation s hs σ) f
  exact (A.opNorm_comp_le B).trans (mul_le_mul hA hB (norm_nonneg B) (norm_nonneg φ))

/-- For [a nonnegative Haar scale](hyp:c), [a measurable coordinate identification
between N times K and G](hyp:e) that [preserves scaled product Haar measure](hyp:he),
and [a homomorphism from G to K](hyp:q) that [is continuous](hyp:hq) and
[returns the K coordinate](hyp:hqe), the [coordinate-induced map of full group
C*-algebras](goal) is the homomorphism induced by integration over the N coordinate. -/
noncomputable def coordinateFullGroupCStarMap [SFinite (haar (G := N))]
    [SFinite (haar (G := K))] (c : ℝ≥0)
    (e : N × K ≃ᵐ G)
    (he : MeasurePreserving e ((c • haar (G := N)).prod (haar (G := K)))
      (haar (G := G)))
    (q : G →* K) (hq : Continuous q) (hqe : ∀ n k, q (e (n, k)) = k) :
    FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] FullGroupCStarAlgebra K :=
  fullGroupCStarMap q hq
    (coordinateL1FiberIntegral (c • haar (G := N)) (haar (G := K))
      (haar (G := G)) e he)
    (coordinateL1FiberIntegral_integrated (c • haar (G := N)) e he q hq hqe)

omit [T2Space N] in
/-- For [a nonnegative Haar scale](hyp:c), if [the coordinates preserve scaled product Haar
measure](hyp:he), [the group homomorphism is continuous](hyp:hq), and
[it returns the K coordinate](hyp:hqe), then
[composing any integrated representation of K with the coordinate-induced C*-algebra
map gives its integrated pullback to G](goal). -/
lemma coordinateFullGroupCStarMap_integrated [SFinite (haar (G := N))]
    [SFinite (haar (G := K))] (c : ℝ≥0)
    (e : N × K ≃ᵐ G)
    (he : MeasurePreserving e ((c • haar (G := N)).prod (haar (G := K)))
      (haar (G := G)))
    (q : G →* K) (hq : Continuous q) (hqe : ∀ n k, q (e (n, k)) = k)
    (π : StronglyContinuousUnitaryRepresentation.{v, w} K) :
    (integratedForm K π).comp (coordinateFullGroupCStarMap c e he q hq hqe) =
      integratedForm G (fullGroupInflation q hq π) :=
  fullGroupCStarMap_integrated_of_profile q hq _ _ π
    (coordinateL1FiberIntegral_integrated (c • haar (G := N)) e he q hq hqe π)

/-- For [a nonnegative Haar scale](hyp:c), suppose [the scale is positive](hyp:hc),
[the kernel has Haar integral one](hyp:hφ),
[the coordinates preserve scaled product Haar measure](hyp:he),
[the quotient homomorphism is continuous](hyp:hq) and [returns the K coordinate](hyp:hqe),
[the homomorphism from N is continuous](hyp:hn), [the homomorphism from K is
continuous](hyp:hs), and
[the coordinates are the product of their images](hyp:heq). Then [the coordinate-induced
map of full group C*-algebras is surjective](goal). -/
lemma coordinateFullGroupCStarMap_surjective [SFinite (haar (G := N))]
    [SFinite (haar (G := K))]
    (c : ℝ≥0) (hc : 0 < c) (φ : HaarL1 N)
    (hφ : ∫ n, φ n ∂haar (G := N) = 1)
    (e : N × K ≃ᵐ G)
    (he : MeasurePreserving e ((c • haar (G := N)).prod (haar (G := K)))
      (haar (G := G)))
    (q : G →* K) (hq : Continuous q) (hqe : ∀ n k, q (e (n, k)) = k)
    (n : N →* G) (hn : Continuous n) (s : K →* G) (hs : Continuous s)
    (heq : ∀ a b, e (a, b) = n a * s b) :
    Function.Surjective (coordinateFullGroupCStarMap c e he q hq hqe) := by
  apply fullGroupCStarMap_surjective_of_bounded_section q hq
    (coordinateL1FiberIntegral (c • haar (G := N)) (haar (G := K))
      (haar (G := G)) e he)
    (coordinateL1FiberIntegral_integrated (c • haar (G := N)) e he q hq hqe)
    (coordinateL1Tensor (c • haar (G := N)) (haar (G := K))
      (haar (G := G)) e he (scaledHaarKernel c φ)) ‖φ‖
  · exact coordinateL1Tensor_fullSeminorm_le c hc φ e he n hn s hs heq
  · exact coordinateL1FiberIntegral_tensor (c • haar (G := N)) (haar (G := K))
      (haar (G := G)) e he (scaledHaarKernel c φ) (scaledHaarKernel_integral c hc φ hφ)

/-- [Every locally compact Hausdorff commutative group has a complex Haar integrable
function whose integral is one](goal). -/
lemma exists_normalizedHaarL1Kernel (M : Type*) [CommGroup M] [TopologicalSpace M]
    [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] :
    ∃ φ : HaarL1 M, ∫ n, φ n ∂haar (G := M) = 1 := by
  obtain ⟨h, hcont, hcomp, _, _, hint⟩ :=
    OAI.Topology.Pontryagin.Translation.MeasureTheory.exists_normalized_bump
      (haar (G := M)) Set.univ (by simp)
  have hi : Integrable (fun n ↦ (h n : ℂ)) (haar (G := M)) :=
    (hcont.integrable_of_hasCompactSupport hcomp).ofReal
  refine ⟨hi.toL1 _, ?_⟩
  rw [integral_congr_ae (Integrable.coeFn_toL1 hi), integral_complex_ofReal, hint]
  rfl
/-- Suppose [left translation in G preserves product Haar measure in the given
coordinates](hyp:hleft), [the homomorphism to K is continuous](hyp:hq) and
[returns the K coordinate](hyp:hqe), [the homomorphism from the commutative factor is
continuous](hyp:hn), [the homomorphism from K is continuous](hyp:hs), and
[the coordinates are the product of their
images](hyp:heq). Then [there is a surjective homomorphism from the full group C*-algebra
of G to that of K whose composition with every integrated representation of K is the
integrated pulled-back representation](goal). -/
lemma fullGroupCStarQuotient_of_splitHaarCoordinates
    (M : Type z) [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M]
    [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology K] [SecondCountableTopology G]
    (e : M × K ≃ₜ G)
    (hleft : ∀ g : G, MeasurePreserving (fun x : M × K ↦ e.symm (g * e x))
      ((haar (G := M)).prod (haar (G := K))) ((haar (G := M)).prod (haar (G := K))))
    (q : G →* K) (hq : Continuous q) (hqe : ∀ n k, q (e (n, k)) = k)
    (n : M →* G) (hn : Continuous n) (s : K →* G) (hs : Continuous s)
    (heq : ∀ a b, e (a, b) = n a * s b) :
    ∃ P : FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] FullGroupCStarAlgebra K,
      Function.Surjective P ∧
      ∀ π : StronglyContinuousUnitaryRepresentation.{v, w} K,
        (integratedForm K π).comp P = integratedForm G (fullGroupInflation q hq π) := by
  obtain ⟨c, hc, he⟩ := haarProduct_coordinates_normalization e hleft
  obtain ⟨φ, hφ⟩ := exists_normalizedHaarL1Kernel M
  let em := e.toMeasurableEquiv
  refine ⟨coordinateFullGroupCStarMap c em he q hq hqe, ?_, ?_⟩
  · exact coordinateFullGroupCStarMap_surjective c hc φ hφ em he q hq hqe
      n hn s hs heq
  · exact coordinateFullGroupCStarMap_integrated c em he q hq hqe

end Papers.PedersenFellMooreRanks
