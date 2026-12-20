module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CanonicalModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiConsequences
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRelativeExtension

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set TopologicalSpace BorelHierarchy CanonicalModels
open scoped Ordinal

universe u

section ImageTransport

variable {X Y : Type u}

/-- An image trace on the range is the preimage by the actual inverse. -/
theorem image_trace_eq_modelRangeInverse_preimage {f : X → Y} (hf : Function.Injective f)
    (C : Set X) : Subtype.val ⁻¹' (f '' C) = modelRangeInverse f ⁻¹' C := by
  ext y
  change (y : Y) ∈ f '' C ↔ modelRangeInverse f y ∈ C
  constructor
  · rintro ⟨x, hx, hxy⟩
    have h : modelRangeInverse f y = x := hf ((modelRangeInverse_apply_spec f y).trans hxy.symm)
    rwa [h]
  · intro hy
    exact ⟨modelRangeInverse f y, hy, modelRangeInverse_apply_spec f y⟩

variable [TopologicalSpace Y]

private theorem isPi_image_of_range_and_trace [PseudoMetrizableSpace Y] {f : X → Y}
    {α : Ordinal.{0}} (hα : 0 < α) {C : Set X}
    (hRange : IsPi Y α (range f)) (hRel : IsPi (range f) α (Subtype.val ⁻¹' (f '' C))) :
    IsPi Y α (f '' C) := by
  obtain ⟨D, hD, hEq⟩ := hRel.exists_ambient
  have hImage : f '' C = range f ∩ D := by
    ext y
    constructor
    · intro hy
      have hyRange : y ∈ range f := image_subset_range f C hy
      have hyTrace : (⟨y, hyRange⟩ : range f) ∈ Subtype.val ⁻¹' (f '' C) := hy
      rw [← hEq] at hyTrace
      exact ⟨hyRange, hyTrace⟩
    · rintro ⟨hyRange, hyD⟩
      have hyTrace : (⟨y, hyRange⟩ : range f) ∈ Subtype.val ⁻¹' D := hyD
      rw [hEq] at hyTrace
      exact hyTrace
  let _ : PseudoMetricSpace Y := pseudoMetrizableSpacePseudoMetric Y
  rw [hImage]
  exact IsPi.inter_of_pos hα hRange hD

variable [TopologicalSpace X]

/-- A closed set has an image of the same multiplicative degree as the inverse bound,
provided that the whole range already has that ambient degree. This is the limit transport
in the bounded-image argument. -/
theorem isPi_image_of_closed_inverse_and_range [PseudoMetrizableSpace Y] {f : X → Y}
    (hf : Function.Injective f) (ξ : CountableOrdinal)
    (hInv : InverseBorelClassLE (modelRangeInverse f) ξ)
    (hRange : IsPi Y (1 + ξ.val) (range f)) {C : Set X} (hC : IsClosed C) :
    IsPi Y (1 + ξ.val) (f '' C) := by
  apply isPi_image_of_range_and_trace (zero_lt_one.trans_le le_self_add) hRange
  rw [image_trace_eq_modelRangeInverse_preimage hf]
  exact hInv C hC

/-- A `Gδ` set raises the bound by one because it is a countable intersection of open sets.
The relative bound is intersected with the actual range in the original ambient topology. -/
theorem isPi_image_of_isGδ_inverse_and_range [PseudoMetrizableSpace Y] {f : X → Y}
    (hf : Function.Injective f) (ξ : CountableOrdinal)
    (hInv : InverseBorelClassLE (modelRangeInverse f) ξ)
    (hRange : IsPi Y (1 + ξ.val + 1) (range f)) {C : Set X} (hC : IsGδ C) :
    IsPi Y (1 + ξ.val + 1) (f '' C) := by
  have hPos : (0 : Ordinal) < 1 + ξ.val := zero_lt_one.trans_le le_self_add
  apply isPi_image_of_range_and_trace (hPos.trans (lt_add_one _)) hRange
  rw [image_trace_eq_modelRangeInverse_preimage hf]
  obtain ⟨O, hO, hEq⟩ := hC.eq_iInter_nat
  let g := modelRangeInverse f
  have hAdd (n : ℕ) : IsSigma (range f) (1 + ξ.val) (g ⁻¹' O n) := by
    simpa only [IsPi, preimage_compl, compl_compl] using hInv (O n)ᶜ (hO n).isClosed_compl
  change IsSigma (range f) (1 + ξ.val + 1) (g ⁻¹' C)ᶜ
  rw [hEq, preimage_iInter, compl_iInter]
  exact IsSigma.lowerUnion (fun _ ↦ 1 + ξ.val) (fun n ↦ (g ⁻¹' O n)ᶜ)
    (fun _ ↦ ⟨hPos, lt_add_one _⟩) (fun n ↦ by simpa only [compl_compl] using hAdd n)

end ImageTransport

section CanonicalSuccessor

attribute [local instance] SeparableFrechetSpace.instAddCommGroup SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace SeparableFrechetSpace.instSeparableSpace

theorem boundedImages_model_isTopologicalAddGroup (X : SeparableFrechetSpace.{u}) :
    IsTopologicalAddGroup X.Carrier := by
  rw [X.topology_eq_uniform]
  infer_instance

theorem boundedImages_model_continuousSMul (X : SeparableFrechetSpace.{u}) :
    ContinuousSMul ℝ X.Carrier := by
  rw [X.topology_eq_uniform]
  infer_instance

theorem boundedImages_model_t2Space (X : SeparableFrechetSpace.{u}) : T2Space X.Carrier := by
  rw [X.topology_eq_uniform]
  infer_instance

theorem boundedImages_model_polynormableSpace (X : SeparableFrechetSpace.{u}) :
    PolynormableSpace ℝ X.Carrier := by
  rw [X.topology_eq_uniform]
  let _ : TopologicalSpace X.Carrier := X.instUniformSpace.toTopologicalSpace
  exact LocallyConvexSpace.toPolynormableSpace

attribute [local instance] boundedImages_model_isTopologicalAddGroup boundedImages_model_continuousSMul
  boundedImages_model_t2Space boundedImages_model_polynormableSpace

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bundled transpose range and the ordinary weakified adjoint range name the same
continuous functionals. -/
theorem modelTransposeRange_eq_ordinary_adjoint (X : SeparableFrechetSpace.{u})
    (r : DomainToModelCLM (E := E) X) :
    ModelTransposeRange X r = WeakStarDerivative.adjointImage r := by
  ext φ
  constructor
  · rintro ⟨ψ, hψ⟩
    exact ⟨ψ, ContinuousLinearMap.ext hψ⟩
  · rintro ⟨ψ, hψ⟩
    exact ⟨ψ, DFunLike.congr_fun hψ⟩

variable [TopologicalSpace.SeparableSpace E] [BanachTree.FrechetSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]
  [TopologicalSpace.SeparableSpace F] [PolynormableSpace ℝ F]

omit [TopologicalSpace.SeparableSpace E] [BanachTree.FrechetSpace E]
  [TopologicalSpace.SeparableSpace F] [PolynormableSpace ℝ F] in
theorem boundedImages_operator_range_metrizable (A : E →L[ℝ] F) :
    MetrizableSpace (LinearMap.range A.toLinearMap) :=
  MetrizableSpace.subtype (LinearMap.range A.toLinearMap : Set F)

attribute [local instance] boundedImages_operator_range_metrizable

/-- The first weak-star derivative of the adjoint of the canonical `rδ` is exactly the
next weak-star adjoint-derived set of the original operator. -/
theorem canonical_first_adjoint_eq_succ (A : E →L[ℝ] F) (hA : Function.Injective A)
    (M : OperatorSaintRaymondPackage A hA) (δ : CountableOrdinal) :
    let _ : MetrizableSpace (LinearMap.range A.toLinearMap) := boundedImages_operator_range_metrizable A
    WeakStarDerivative.first (WeakStarDerivative.adjointImage (M.model31.r δ)) =
      WeakStarDerivative.transfinite (WeakStarDerivative.adjointImage A) δ.succ := by
  let _ : MetrizableSpace (LinearMap.range A.toLinearMap) := boundedImages_operator_range_metrizable A
  dsimp only
  rw [← modelTransposeRange_eq_ordinary_adjoint (M.model31.N δ),
    operatorModelTransposeRange_eq_adjointDerived A hA M δ,
    WeakStarDerivative.transfinite_succ_eq_first]

omit [TopologicalSpace.SeparableSpace F] [PolynormableSpace ℝ F] in
/-- At zero the actual ambient model map has closed range equal to the closure of the
original image. This uses the diagonal coherence of the single model family. -/
theorem canonical_model_zero_ambient_range (A : E →L[ℝ] F) (hA : Function.Injective A)
    (M : OperatorSaintRaymondPackage A hA) :
    range (operatorModelToAmbient A hA M CountableOrdinal.zero) = closure (range A) := by
  let _ : MetrizableSpace (LinearMap.range A.toLinearMap) := boundedImages_operator_range_metrizable A
  let v := operatorModelToAmbient A hA M CountableOrdinal.zero
  let e := operatorModelZeroEquiv A hA M
  have hv (x : (M.model31.N CountableOrdinal.zero).Carrier) : v x = zeroIndexV A (e x) := by
    change zeroIndexV A (e (M.model31.v CountableOrdinal.zero CountableOrdinal.zero _ x)) = _
    rw [M.model31.v_refl A.rangeRestrict (rangeRestrict_bijective_of_injective A hA)]
  have hRange : range v = range (zeroIndexV A) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, (hv x).symm⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective z
      exact ⟨x, hv x⟩
  rw [hRange, zeroIndexV_range_eq, zeroIndexModelSpace, Submodule.topologicalClosure_coe]
  rfl

/-- The successor image conclusion from the model-range bound and the first-stage
bounded-image implication. The model inverse and the identity of the two derived sets
are supplied by the checked canonical-model API. -/
theorem isPi_bounded_image_successor_of_model_range_and_first (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA) (δ : CountableOrdinal)
    (hDerived : WeakStarDerivative.transfinite (WeakStarDerivative.adjointImage A) δ.succ = univ)
    (hRange : IsPi F (1 + δ.val + 1) (range (operatorModelToAmbient A hA M δ)))
    {C : Set E} :
    let _ : MetrizableSpace (LinearMap.range A.toLinearMap) := boundedImages_operator_range_metrizable A
    (WeakStarDerivative.first (WeakStarDerivative.adjointImage (M.model31.r δ)) = univ →
      IsGδ ((M.model31.r δ) '' C)) →
    IsPi F (1 + δ.succ.val) (A '' C) := by
  let _ : MetrizableSpace (LinearMap.range A.toLinearMap) := boundedImages_operator_range_metrizable A
  dsimp only
  intro hFirst
  let v := operatorModelToAmbient A hA M δ
  let r := M.model31.r δ
  have hFirstDerived : WeakStarDerivative.first (WeakStarDerivative.adjointImage r) = univ :=
    (canonical_first_adjoint_eq_succ A hA M δ).trans hDerived
  have hG : IsGδ (r '' C) := hFirst hFirstDerived
  have hV := isPi_image_of_isGδ_inverse_and_range
    (operatorModelToAmbient_injective A hA M δ) δ
    (operatorModelToAmbient_inverseBorelClassLE A hA M δ) hRange hG
  have hEq : v '' (r '' C) = A '' C := by
    rw [image_image]
    congr 1
    funext x
    exact operatorModelToAmbient_factorization_apply A hA M δ x
  rw [CountableOrdinal.succ_val, ← add_assoc, ← hEq]
  exact hV

end CanonicalSuccessor

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

/-- Separable bidual supplies the separability required by the canonical model constructor. -/
theorem separableSpace_of_separable_bidual (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ E))] :
    TopologicalSpace.SeparableSpace E :=
  (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).isometry.isEmbedding.separableSpace

end Papers.ComplexityPolishSubgroups20261115
