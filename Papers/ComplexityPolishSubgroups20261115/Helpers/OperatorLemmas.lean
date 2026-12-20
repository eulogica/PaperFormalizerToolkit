module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.Dual

/-! # Comparison of Banach completions via the adjoint ranges -/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.CompletionUniqueness

noncomputable section

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The norm-continuous precomposition map on the strong dual. -/
def adjoint (j : E →L[ℝ] F) : StrongDual ℝ F →L[ℝ] StrongDual ℝ E :=
  (ContinuousLinearMap.compL ℝ E F ℝ).flip j

theorem adjoint_apply (j : E →L[ℝ] F) (f : StrongDual ℝ F) (x : E) :
    adjoint j f x = f (j x) := rfl

theorem adjoint_injective (j : E →L[ℝ] F) (hj : DenseRange j) :
    Function.Injective (adjoint j) := by
  intro f g h
  apply ContinuousLinearMap.ext
  intro y
  exact congrFun (hj.equalizer f.continuous g.continuous
    (funext fun x ↦ congrArg (fun k : StrongDual ℝ E ↦ k x) h)) y

/-- Inclusion of adjoint ranges gives a bounded comparison of the norms on the common domain. -/
theorem norm_bound_of_adjoint_range_subset [CompleteSpace F] [CompleteSpace G]
    (j₁ : E →L[ℝ] F) (j₂ : E →L[ℝ] G) (hj₂ : DenseRange j₂)
    (h : Set.range (adjoint j₁) ⊆ Set.range (adjoint j₂)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖j₁ x‖ ≤ C * ‖j₂ x‖ := by
  let d₁ := adjoint j₁
  let d₂ := adjoint j₂
  let e := LinearEquiv.ofInjective d₂.toLinearMap (adjoint_injective j₂ hj₂)
  let d₁' : StrongDual ℝ F →ₗ[ℝ] d₂.toLinearMap.range :=
    d₁.toLinearMap.codRestrict _ (fun f ↦ h ⟨f, rfl⟩)
  let u : StrongDual ℝ F →ₗ[ℝ] StrongDual ℝ G := e.symm.toLinearMap.comp d₁'
  have hu (f : StrongDual ℝ F) : d₂ (u f) = d₁ f :=
    LinearEquiv.ofInjective_symm_apply d₂.toLinearMap
      (h := adjoint_injective j₂ hj₂) (d₁' f)
  have hgraph :
      (u.graph : Set (StrongDual ℝ F × StrongDual ℝ G)) = {p | d₂ p.2 = d₁ p.1} := by
    ext p
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq]
    constructor
    · intro hp
      exact (congrArg d₂ hp).trans (hu p.1)
    · intro hp
      exact adjoint_injective j₂ hj₂ (hp.trans (hu p.1).symm)
  let U := ContinuousLinearMap.ofIsClosedGraph
    (g := u) (hgraph ▸ isClosed_eq (d₂.continuous.comp continuous_snd)
      (d₁.continuous.comp continuous_fst))
  refine ⟨‖U‖ + 1, by positivity, fun x ↦ ?_⟩
  obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' ℝ (j₁ x)
  have hval : U f (j₂ x) = f (j₁ x) :=
    congrArg (fun k : StrongDual ℝ E ↦ k x) (hu f)
  calc
    ‖j₁ x‖ = ‖U f (j₂ x)‖ := by
      rw [hval, hfx]
      change ‖j₁ x‖ = ‖(‖j₁ x‖ : ℝ)‖
      exact (Real.norm_of_nonneg (norm_nonneg (j₁ x))).symm
    _ ≤ ‖U f‖ * ‖j₂ x‖ := (U f).le_opNorm _
    _ ≤ ‖U‖ * ‖j₂ x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (U.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg U) hf)
    _ ≤ (‖U‖ + 1) * ‖j₂ x‖ := by
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

/-- Lemma 12.4. The two pulled back norms are equivalent, and the Banach spaces are
linearly homeomorphic by a map that identifies the two given dense copies of the domain. -/
theorem equivalent_norms_and_completion [CompleteSpace F] [CompleteSpace G]
    (j₁ : E →L[ℝ] F) (j₂ : E →L[ℝ] G)
    (hj₁ : DenseRange j₁) (hj₂ : DenseRange j₂)
    (h : Set.range (adjoint j₁) = Set.range (adjoint j₂)) :
    (∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ x, ‖j₁ x‖ ≤ C * ‖j₂ x‖ ∧ ‖j₂ x‖ ≤ D * ‖j₁ x‖) ∧
    ∃ e : F ≃L[ℝ] G, ∀ x, e (j₁ x) = j₂ x := by
  obtain ⟨C, hC, hc⟩ := norm_bound_of_adjoint_range_subset j₁ j₂ hj₂ (le_of_eq h)
  obtain ⟨D, hD, hd⟩ := norm_bound_of_adjoint_range_subset j₂ j₁ hj₁ (le_of_eq h.symm)
  refine ⟨⟨C, D, hC, hD, fun x ↦ ⟨hc x, hd x⟩⟩, ?_⟩
  let I := LinearEquiv.refl ℝ E
  have hd' : ∃ K : ℝ, ∀ x, ‖j₂.toLinearMap (I x)‖ ≤ K * ‖j₁.toLinearMap x‖ := ⟨D, hd⟩
  have hc' : ∃ K : ℝ, ∀ x, ‖j₁.toLinearMap (I.symm x)‖ ≤ K * ‖j₂.toLinearMap x‖ := ⟨C, hc⟩
  exact ⟨I.extend j₁.toLinearMap j₂.toLinearMap hj₁ hd' hj₂ hc',
    fun x ↦ I.extend_eq j₁.toLinearMap j₂.toLinearMap hj₁ hd' hj₂ hc' x⟩

end

end Papers.ComplexityPolishSubgroups20261115.CompletionUniqueness

namespace Papers.ComplexityPolishSubgroups20261115

open CompletionUniqueness

/-- Lemma 12.4. Equal adjoint ranges give equivalent norms on the common domain
and an isomorphism between the two Banach completions that preserves the dense copy. -/
-- @node: lem:add-lem-uniqueness
lemma add_lem_uniqueness {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
    (j₁ : E →L[ℝ] F₁) (j₂ : E →L[ℝ] F₂)
    (_hi₁ : Function.Injective j₁) (_hi₂ : Function.Injective j₂)
    (hd₁ : DenseRange j₁) (hd₂ : DenseRange j₂)
    (hr : Set.range (adjoint j₁) = Set.range (adjoint j₂)) :
    (∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ x, ‖j₁ x‖ ≤ C * ‖j₂ x‖ ∧ ‖j₂ x‖ ≤ D * ‖j₁ x‖) ∧
    ∃ e : F₂ ≃L[ℝ] F₁, ∀ x, e (j₂ x) = j₁ x := by
  obtain ⟨h_norm, e, he⟩ := equivalent_norms_and_completion j₁ j₂ hd₁ hd₂ hr
  refine ⟨h_norm, e.symm, fun x ↦ ?_⟩
  rw [← he x, e.symm_apply_apply]

end Papers.ComplexityPolishSubgroups20261115

#print axioms Papers.ComplexityPolishSubgroups20261115.add_lem_uniqueness

namespace Papers.ComplexityPolishSubgroups20261115
namespace BidualSeparability

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Precomposition on strong duals, as a continuous linear map. -/
abbrev pullback (f : X →L[ℝ] Y) : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X :=
  CompletionUniqueness.adjoint f

/-- A uniformly bounded choice of preimages gives the associated lower norm bound on duals. -/
theorem pullback_bound_of_preimages (f : X →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (hpre : ∀ y, ∃ x, f x = y ∧ ‖x‖ ≤ C * ‖y‖) (g : StrongDual ℝ Y) :
    ‖g‖ ≤ C * ‖pullback f g‖ := by
  apply g.opNorm_le_bound (mul_nonneg hC (norm_nonneg _))
  intro y
  obtain ⟨x, hx, hnx⟩ := hpre y
  calc
    ‖g y‖ = ‖(pullback f g) x‖ := by change ‖g y‖ = ‖g (f x)‖; rw [hx]
    _ ≤ ‖pullback f g‖ * ‖x‖ := (pullback f g).le_opNorm x
    _ ≤ ‖pullback f g‖ * (C * ‖y‖) := mul_le_mul_of_nonneg_left hnx (norm_nonneg _)
    _ = C * ‖pullback f g‖ * ‖y‖ := by ring

/-- A functional pulls back from the target of a map bounded below, with the same
norm control as the inverse map on its range. -/
theorem pullback_preimage_of_bound (f : X →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, ‖x‖ ≤ C * ‖f x‖) (g : StrongDual ℝ X) :
    ∃ z : StrongDual ℝ Y, pullback f z = g ∧ ‖z‖ ≤ C * ‖g‖ := by
  have hf : Function.Injective f := by
    intro x y hxy
    have hnorm : ‖x - y‖ ≤ 0 := by
      simpa only [map_sub, hxy, sub_self, norm_zero, mul_zero] using hbound (x - y)
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
  let e := LinearEquiv.ofInjective f.toLinearMap hf
  let l := g.toLinearMap.comp e.symm.toLinearMap
  have hl (y : f.toLinearMap.range) : ‖l y‖ ≤ (C * ‖g‖) * ‖y‖ := by
    have he : f (e.symm y) = (y : Y) :=
      LinearEquiv.ofInjective_symm_apply f.toLinearMap (h := hf) y
    have hb : ‖e.symm y‖ ≤ C * ‖y‖ := by
      simpa only [he, Submodule.norm_coe] using hbound (e.symm y)
    calc
      ‖l y‖ ≤ ‖g‖ * ‖e.symm y‖ := g.le_opNorm _
      _ ≤ ‖g‖ * (C * ‖y‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = C * ‖g‖ * ‖y‖ := by ring
  let k := l.mkContinuous (C * ‖g‖) hl
  obtain ⟨z, hrestrict, hnorm⟩ := exists_extension_norm_eq f.toLinearMap.range k
  refine ⟨z, ?_, hnorm.trans_le (k.opNorm_le_bound (mul_nonneg hC (norm_nonneg _)) hl)⟩
  ext x
  change z (f x) = g x
  calc
    z (f x) = k (e x) := hrestrict (e x)
    _ = g (e.symm (e x)) := rfl
    _ = g x := by rw [e.symm_apply_apply]

/-- The second adjoint of a surjection of real Banach spaces is surjective. -/
theorem doublePullback_surjective [CompleteSpace X] [CompleteSpace Y] (f : X →L[ℝ] Y)
    (hf : Function.Surjective f) : Function.Surjective (pullback (pullback f)) := by
  obtain ⟨C, hC, hpre⟩ := f.exists_preimage_norm_le hf
  intro g
  obtain ⟨z, hz, _⟩ := pullback_preimage_of_bound (pullback f) hC.le
    (pullback_bound_of_preimages f hC.le hpre) g
  exact ⟨z, hz⟩

/-- A Banach quotient inherits separability of the bidual of the domain. -/
theorem quotient_bidual_separable [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ X))]
    (f : X →L[ℝ] Y) (hf : Function.Surjective f) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ Y)) :=
  (doublePullback_surjective f hf).denseRange.separableSpace (pullback (pullback f)).continuous

/-- The bidual of an isometric subspace is separable if the ambient bidual is separable. -/
theorem subspace_bidual_separable
    [TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ Y))]
    (f : X →ₗᵢ[ℝ] Y) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ X)) := by
  let p := pullback f.toContinuousLinearMap
  let q := pullback p
  have h : ∀ g, ‖g‖ ≤ (1 : ℝ) * ‖q g‖ := pullback_bound_of_preimages p zero_le_one
    (pullback_preimage_of_bound f.toContinuousLinearMap zero_le_one (fun x ↦ by simp))
  have ha : AntilipschitzWith 1 q := q.antilipschitz_of_bound (by simpa using h)
  exact (ha.isUniformEmbedding q.uniformContinuous).isEmbedding.separableSpace

end

end BidualSeparability
end Papers.ComplexityPolishSubgroups20261115

#print axioms Papers.ComplexityPolishSubgroups20261115.BidualSeparability.quotient_bidual_separable
#print axioms Papers.ComplexityPolishSubgroups20261115.BidualSeparability.subspace_bidual_separable

namespace Papers.ComplexityPolishSubgroups20261115

open CanonicalModels BidualSeparability

attribute [local instance] instDualAdd instDualNorm instDoubleDualAdd instDoubleDualNorm
  pMDomainAddCommGroup pMDomainModule pMDomainNormedAddCommGroup pMDomainNormedSpace instMPerpClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed linear range of the evaluation map in the annihilator quotient. -/
noncomputable abbrev quotientCompletionRange (M : Submodule ℝ (StrongDual ℝ E)) :=
  (LinearMap.range (quotientEval M).toLinearMap).topologicalClosure

/-- Lemma 12.3. The completion has the prescribed isometry preserving each evaluation point,
its adjoint image is the first derived set, and fourth-dual separability descends to its bidual. -/
-- @node: lem:add-lem-quotient
lemma add_lem_quotient [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (M : Submodule ℝ (StrongDual ℝ E)) (hM : MTotal M) :
    letI : Fact (MTotal M) := ⟨hM⟩
    (Function.Injective (jM M) ∧ DenseRange (jM M)) ∧
    (∃ e : UniformSpace.Completion (PMDomain E M) ≃ₗᵢ[ℝ] quotientCompletionRange M,
      ∀ x : E, (e (jM M x) : StrongDual ℝ (StrongDual ℝ E) ⧸ MPerp M) = quotientEval M x) ∧
    Set.range (jMstar M) = WeakStarDerivative.first (pMWeakSubspace M) ∧
    (TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ E)))) →
      TopologicalSpace.SeparableSpace
        (StrongDual ℝ (StrongDual ℝ (UniformSpace.Completion (PMDomain E M))))) := by
  letI : Fact (MTotal M) := ⟨hM⟩
  let Q := StrongDual ℝ (StrongDual ℝ E) ⧸ MPerp M
  let S := quotientCompletionRange M
  let f := quotientEvalPMCompletionIsometry M
  have hinj : Function.Injective (jM M) := by
    intro x y h
    rw [jM_apply, jM_apply] at h
    have hs := UniformSpace.Completion.coe_injective (α := PMDomain E M) h
    simpa only [PMDomain.toE_ofE] using congrArg (PMDomain.toE (M := M)) hs
  have hdense : DenseRange (jM M) := by
    have H : Set.range (jM M) = Set.range ((↑) : PMDomain E M → UniformSpace.Completion (PMDomain E M)) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨PMDomain.ofE (M := M) x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨PMDomain.toE (M := M) x, by rw [jM_apply, PMDomain.ofE_toE]⟩
    change Dense (Set.range (jM M))
    rw [H]
    exact UniformSpace.Completion.isDenseInducing_coe.dense
  refine ⟨⟨hinj, hdense⟩, ?_, range_jMstar_eq_first M, ?_⟩
  · have hRange : (S : Set Q) = Set.range f := by
      change ((LinearMap.range (quotientEval M).toLinearMap).topologicalClosure : Set Q) = _
      rw [Submodule.topologicalClosure_coe]
      exact (quotientEvalPMCompletion_range_eq_closure M).symm
    let fS : UniformSpace.Completion (PMDomain E M) →ₗᵢ[ℝ] S :=
      { toLinearMap := f.toLinearMap.codRestrict S fun x ↦ by
          change f x ∈ (S : Set Q)
          rw [hRange]
          exact ⟨x, rfl⟩
        norm_map' := f.norm_map }
    have hsurj : Function.Surjective fS := by
      intro y
      obtain ⟨x, hx⟩ : (y : Q) ∈ Set.range f := hRange ▸ y.property
      exact ⟨x, Subtype.ext hx⟩
    refine ⟨LinearIsometryEquiv.ofSurjective fS hsurj, fun x ↦ ?_⟩
    change quotientEvalPMCompletion M (jM M x) = quotientEval M x
    rw [jM_apply, quotientEvalPMCompletion_coe]
    rfl
  · intro hE4
    letI := hE4
    letI : TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ Q)) :=
      quotient_bidual_separable (Y := Q) (MPerp M).mkQL (MPerp M).mkQ_surjective
    exact subspace_bidual_separable f

end Papers.ComplexityPolishSubgroups20261115

#print axioms Papers.ComplexityPolishSubgroups20261115.add_lem_quotient
