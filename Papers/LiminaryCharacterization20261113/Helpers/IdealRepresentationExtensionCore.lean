module
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Papers.LiminaryCharacterization20261113.Helpers.IdealRepresentationRestriction

/-!
# Constructing the ambient operators of an ideal representation

For a nondegenerate representation of a closed ideal, each ambient element acts on the
dense span of represented ideal vectors by left multiplication.  Contractive bounds from
the actual increasing approximate unit let the bounded operator extend to the same Hilbert
space.  The estimates below use the C*-algebra norm and do not add extension axioms.
-/

@[expose] public section

open Set Filter Topology
open scoped CStarAlgebra

universe u v

namespace Papers.LiminaryCharacterization20261113.Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
variable (σ : HilbertRepresentation.{u, v} (idealSubalgebra I hI))

/-- For [a two-sided ideal](hyp:I) [that is closed](hyp:hI) and
[an element of the ambient algebra](hyp:a), the [bounded complex-linear left
multiplication map](goal) sends each ideal element to its product with that ambient element. -/
noncomputable def idealLeftMultiplication (a : A) :
    idealSubalgebra I hI →L[ℂ] idealSubalgebra I hI :=
  ({ toFun := fun b ↦ ⟨a * (b : A), I.mul_mem_left a (b : A) b.2⟩
     map_add' := fun b c ↦ Subtype.ext (mul_add a (b : A) (c : A))
     map_smul' := fun r b ↦ Subtype.ext (mul_smul_comm r a (b : A)) } :
      idealSubalgebra I hI →ₗ[ℂ] idealSubalgebra I hI).mkContinuous
    ‖a‖ (fun b ↦ norm_mul_le a (b : A))

/-- For a closed ideal, [left multiplication by an ambient element on an ideal
element agrees, in the ambient algebra, with their product](goal). -/
@[simp]
theorem idealLeftMultiplication_apply (a : A) (b : idealSubalgebra I hI) :
    (idealLeftMultiplication I hI a b : A) = a * (b : A) := rfl

/-- For [a two-sided ideal](hyp:I) [that is closed](hyp:hI) and [an irreducible,
nondegenerate representation of it](hyp:σ), the [core synthesis map](goal) turns each finite
formal linear combination of ideal-element and vector pairs into the corresponding linear
combination of represented vectors. -/
noncomputable def idealRepresentationCoreMap :
    ((idealSubalgebra I hI × σ.H) →₀ ℂ) →ₗ[ℂ] σ.H :=
  Finsupp.linearCombination ℂ (fun p ↦ σ.ρ p.1 p.2)

/-- For [a two-sided ideal](hyp:I) [that is closed](hyp:hI), [an irreducible, nondegenerate
representation of it](hyp:σ), and [an ambient algebra element](hyp:a), the
[extension core map](goal) evaluates finite formal combinations of ideal-element and vector
pairs after multiplying each ideal element on the left by the ambient element. -/
noncomputable def idealExtensionCoreMap (a : A) :
    ((idealSubalgebra I hI × σ.H) →₀ ℂ) →ₗ[ℂ] σ.H :=
  Finsupp.linearCombination ℂ (fun p ↦ σ.ρ (idealLeftMultiplication I hI a p.1) p.2)

/-- For [a two-sided ideal](hyp:I) [that is closed](hyp:hI), [an irreducible, nondegenerate
representation of it](hyp:σ), [an ambient algebra element](hyp:a), and
[an ideal element indexing the net](hyp:e), the [extension net operator](goal) is the
represented product of the ambient element with that ideal element. -/
noncomputable def idealExtensionNet (a : A) (e : idealSubalgebra I hI) :
    σ.H →L[ℂ] σ.H := σ.ρ (idealLeftMultiplication I hI a e)

/-- For a closed ideal, [the finite linear combinations of vectors obtained
by applying represented ideal elements are dense in the representation's Hilbert space](goal). -/
theorem idealRepresentationCoreMap_denseRange :
    DenseRange (idealRepresentationCoreMap I hI σ) := by
  have hs : (⨆ b : idealSubalgebra I hI, (σ.ρ b).range) ≤
      (idealRepresentationCoreMap I hI σ).range := by
    apply iSup_le
    intro b y hy
    obtain ⟨x, rfl⟩ := hy
    refine ⟨Finsupp.single (b, x) 1, ?_⟩
    simp [idealRepresentationCoreMap]
  have hcl := Submodule.topologicalClosure_mono hs
  rw [σ.nondegenerate_operatorRanges] at hcl
  have htop : ⊤ ≤ (idealRepresentationCoreMap I hI σ).range.topologicalClosure := hcl
  change Dense (Set.range (idealRepresentationCoreMap I hI σ))
  rw [dense_iff_closure_eq]
  exact congrArg (fun V : Submodule ℂ σ.H ↦ (V : Set σ.H)) (top_unique htop)

section Ordered

variable [PartialOrder (idealSubalgebra I hI)] [StarOrderedRing (idealSubalgebra I hI)]

/-- For a closed ideal, [the operators representing the product of an ambient
element with the ideal's approximate unit eventually have norm at most the norm of the
ambient element](goal). -/
theorem idealExtensionNet_eventually_norm_le (a : A) :
    ∀ᶠ e in CStarAlgebra.approximateUnit (idealSubalgebra I hI),
      ‖idealExtensionNet I hI σ a e‖ ≤ ‖a‖ := by
  have hBound :=
    (CStarAlgebra.increasingApproximateUnit (idealSubalgebra I hI)).eventually_norm
  filter_upwards [hBound] with e he
  calc
    ‖idealExtensionNet I hI σ a e‖ ≤ ‖idealLeftMultiplication I hI a e‖ :=
      NonUnitalStarAlgHom.norm_apply_le σ.ρ _
    _ ≤ ‖a‖ * ‖(e : A)‖ := norm_mul_le a (e : A)
    _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left he (norm_nonneg a)
    _ = ‖a‖ := mul_one _

/-- For a closed ideal, [applying the extension net to a vector obtained by
representing an ideal element converges to applying the represented left product of the
ambient element and that ideal element to the original vector](goal), as the net index
follows the ideal's approximate unit. -/
theorem idealExtensionNet_tendsto_generator (a : A)
    (b : idealSubalgebra I hI) (x : σ.H) :
    Tendsto (fun e ↦ idealExtensionNet I hI σ a e (σ.ρ b x))
      (CStarAlgebra.approximateUnit (idealSubalgebra I hI))
      (𝓝 (σ.ρ (idealLeftMultiplication I hI a b) x)) := by
  have hApprox := CStarAlgebra.increasingApproximateUnit (idealSubalgebra I hI)
  have hm := hApprox.tendsto_mul_right b
  have hL := (idealLeftMultiplication I hI a).continuous.tendsto b
  have hRep := (ContinuousLinearMap.apply ℂ σ.H x).continuous.comp
    (map_continuous σ.ρ)
  have ht := (hRep.tendsto (idealLeftMultiplication I hI a b)).comp (hL.comp hm)
  change Tendsto (fun e ↦ σ.ρ (idealLeftMultiplication I hI a (e * b)) x)
      (CStarAlgebra.approximateUnit (idealSubalgebra I hI))
      (𝓝 (σ.ρ (idealLeftMultiplication I hI a b) x)) at ht
  have hprod (e : idealSubalgebra I hI) :
      idealLeftMultiplication I hI a (e * b) =
        idealLeftMultiplication I hI a e * b :=
    Subtype.ext (mul_assoc a (e : A) (b : A)).symm
  simpa only [Function.comp_def, hprod, map_mul, mul_apply_eq_comp,
    idealExtensionNet] using ht

/-- For a closed ideal, [the extension net applied to the vector synthesized
from any finite formal combination converges to the extension core map evaluated on that
same combination](goal), along the ideal's approximate unit. -/
theorem idealExtensionNet_tendsto_core (a : A)
    (ξ : (idealSubalgebra I hI × σ.H) →₀ ℂ) :
    Tendsto (fun e ↦ idealExtensionNet I hI σ a e (idealRepresentationCoreMap I hI σ ξ))
      (CStarAlgebra.approximateUnit (idealSubalgebra I hI))
      (𝓝 (idealExtensionCoreMap I hI σ a ξ)) := by
  classical
  have ht := tendsto_finsetSum ξ.support (fun p _ ↦
    (idealExtensionNet_tendsto_generator I hI σ a p.1 p.2).const_smul (ξ p))
  simpa only [idealRepresentationCoreMap, idealExtensionCoreMap,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul] using ht

end Ordered

/-- For a closed ideal, [the norm of the extension core map on a finite formal
combination is at most the norm of the ambient element times the norm of the vector
synthesized from that combination](goal). -/
theorem idealExtensionCoreMap_norm_le (a : A)
    (ξ : (idealSubalgebra I hI × σ.H) →₀ ℂ) :
    ‖idealExtensionCoreMap I hI σ a ξ‖ ≤
      ‖a‖ * ‖idealRepresentationCoreMap I hI σ ξ‖ := by
  let _ : PartialOrder (idealSubalgebra I hI) :=
    CStarAlgebra.spectralOrder (idealSubalgebra I hI)
  let _ : StarOrderedRing (idealSubalgebra I hI) :=
    CStarAlgebra.spectralOrderedRing (idealSubalgebra I hI)
  apply le_of_tendsto (idealExtensionNet_tendsto_core I hI σ a ξ).norm
  filter_upwards [idealExtensionNet_eventually_norm_le I hI σ a] with e he
  exact ((idealExtensionNet I hI σ a e).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))

/-- For [a two-sided ideal](hyp:I) [that is closed](hyp:hI), [an irreducible, nondegenerate
representation of it](hyp:σ), and [an ambient algebra element](hyp:a), the
[ambient extension operator](goal) is the bounded linear extension of the left-multiplication
rule from finite combinations of represented ideal vectors to the whole Hilbert space. -/
noncomputable def idealExtensionOperator (a : A) : σ.H →L[ℂ] σ.H :=
  (idealExtensionCoreMap I hI σ a).extendOfNorm (idealRepresentationCoreMap I hI σ)

/-- For a closed ideal, [the ambient extension operator applied to a vector
synthesized from a finite formal combination equals the extension core map evaluated on
that combination](goal). -/
theorem idealExtensionOperator_apply_core (a : A)
    (ξ : (idealSubalgebra I hI × σ.H) →₀ ℂ) :
    idealExtensionOperator I hI σ a (idealRepresentationCoreMap I hI σ ξ) =
      idealExtensionCoreMap I hI σ a ξ :=
  LinearMap.extendOfNorm_eq (idealRepresentationCoreMap_denseRange I hI σ)
    ⟨‖a‖, idealExtensionCoreMap_norm_le I hI σ a⟩ ξ

/-- For a closed ideal, [applying the ambient extension operator to a represented
ideal element acting on a vector gives the represented left product of the ambient element
and that ideal element acting on the same vector](goal). -/
theorem idealExtensionOperator_apply_generator (a : A)
    (b : idealSubalgebra I hI) (x : σ.H) :
    idealExtensionOperator I hI σ a (σ.ρ b x) =
      σ.ρ (idealLeftMultiplication I hI a b) x := by
  simpa [idealRepresentationCoreMap, idealExtensionCoreMap] using
    idealExtensionOperator_apply_core I hI σ a (Finsupp.single (b, x) 1)

/-- For a closed ideal, [the norm of the ambient extension operator is at most
the norm of the ambient element defining it](goal). -/
theorem idealExtensionOperator_norm_le (a : A) :
    ‖idealExtensionOperator I hI σ a‖ ≤ ‖a‖ :=
  LinearMap.opNorm_extendOfNorm_le (idealRepresentationCoreMap_denseRange I hI σ)
    (norm_nonneg a) (idealExtensionCoreMap_norm_le I hI σ a)

/-- For a closed ideal, [the extension net applied to any Hilbert-space vector
converges to the ambient extension operator applied to that vector](goal), along the ideal's
approximate unit. -/
theorem idealExtensionOperator_strong
    [PartialOrder (idealSubalgebra I hI)] [StarOrderedRing (idealSubalgebra I hI)]
    (a : A) (x : σ.H) :
    Tendsto (fun e ↦ idealExtensionNet I hI σ a e x)
      (CStarAlgebra.approximateUnit (idealSubalgebra I hI))
      (𝓝 (idealExtensionOperator I hI σ a x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hC : 0 < ‖a‖ + 1 := by positivity
  obtain ⟨y, ⟨ξ, rfl⟩, hxy⟩ := Metric.mem_closure_iff.mp
    (idealRepresentationCoreMap_denseRange I hI σ x) (ε / (4 * (‖a‖ + 1))) (by positivity)
  have ht := idealExtensionNet_tendsto_core I hI σ a ξ
  rw [← idealExtensionOperator_apply_core I hI σ a ξ] at ht
  have hnear := Metric.tendsto_nhds.mp ht (ε / 2) (by positivity)
  filter_upwards [idealExtensionNet_eventually_norm_le I hI σ a, hnear] with e he hiy
  have hsmall : (‖a‖ + 1) * dist x (idealRepresentationCoreMap I hI σ ξ) < ε / 4 := by
    calc
      _ < (‖a‖ + 1) * (ε / (4 * (‖a‖ + 1))) := mul_lt_mul_of_pos_left hxy hC
      _ = ε / 4 := by field_simp
  have h1 : dist (idealExtensionNet I hI σ a e x)
      (idealExtensionNet I hI σ a e (idealRepresentationCoreMap I hI σ ξ)) ≤
      ‖a‖ * dist x (idealRepresentationCoreMap I hI σ ξ) := by
    simp only [dist_eq_norm, ← map_sub]
    exact ((idealExtensionNet I hI σ a e).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have h2 : dist (idealExtensionOperator I hI σ a
      (idealRepresentationCoreMap I hI σ ξ)) (idealExtensionOperator I hI σ a x) ≤
      ‖a‖ * dist x (idealRepresentationCoreMap I hI σ ξ) := by
    rw [dist_comm x]
    simp only [dist_eq_norm, ← map_sub]
    exact ((idealExtensionOperator I hI σ a).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (idealExtensionOperator_norm_le I hI σ a) (norm_nonneg _))
  have htri := dist_triangle (idealExtensionNet I hI σ a e x)
    (idealExtensionNet I hI σ a e (idealRepresentationCoreMap I hI σ ξ))
    (idealExtensionOperator I hI σ a x)
  have htri' := dist_triangle (idealExtensionNet I hI σ a e
      (idealRepresentationCoreMap I hI σ ξ))
    (idealExtensionOperator I hI σ a (idealRepresentationCoreMap I hI σ ξ))
    (idealExtensionOperator I hI σ a x)
  nlinarith [dist_nonneg (x := x)
    (y := idealRepresentationCoreMap I hI σ ξ)]

end Papers.LiminaryCharacterization20261113.Helpers
