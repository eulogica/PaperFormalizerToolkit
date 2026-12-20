module
public import Papers.PedersenFellMooreRanks.Helpers.InducedCore
public import Mathlib.LinearAlgebra.Dimension.Basic

/-! # Continuous intertwiners, adjoints, and algebraic transport -/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]
/-- [The adjoint of the operator representing a group element is the operator representing
its inverse](goal). -/
lemma unitaryOperator_adjoint (π : GroupUnitaryRepresentation G) (g : G) :
    (π.op g).adjoint = π.op g⁻¹ := by
  change star (π.op g) = π.op g⁻¹
  have hinv : π.op g * π.op g⁻¹ = 1 := by rw [← π.map_mul, mul_inv_cancel, π.map_one]
  calc
    star (π.op g) = star (π.op g) * 1 := (mul_one _).symm
    _ = star (π.op g) * (π.op g * π.op g⁻¹) := by rw [hinv]
    _ = (star (π.op g) * π.op g) * π.op g⁻¹ := (mul_assoc _ _ _).symm
    _ = π.op g⁻¹ := by rw [(π.isUnitary g).1, one_mul]

/-- If [a continuous linear map intertwines two unitary representations](hyp:hT),
[its adjoint intertwines them in the reverse direction](goal). -/
lemma intertwiner_adjoint_mem (π σ : GroupUnitaryRepresentation G)
    (T : π.H →L[ℂ] σ.H) (hT : T ∈ intertwinerSpace π σ) :
    T.adjoint ∈ intertwinerSpace σ π := by
  apply (Classical.choose_spec (intertwinerSpace_exists σ π) T.adjoint).mpr
  have hTi := (Classical.choose_spec (intertwinerSpace_exists π σ) T).mp hT
  intro g ξ
  have ht : T.comp (π.op g⁻¹) = (σ.op g⁻¹).comp T := by
    apply ContinuousLinearMap.ext
    intro η
    exact hTi g⁻¹ η
  have hπ : (π.op g⁻¹).adjoint = π.op g :=
    (unitaryOperator_adjoint π g⁻¹).trans (congrArg π.op (inv_inv g))
  have hσ : (σ.op g⁻¹).adjoint = σ.op g :=
    (unitaryOperator_adjoint σ g⁻¹).trans (congrArg σ.op (inv_inv g))
  have had := congrArg ContinuousLinearMap.adjoint ht
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hπ, hσ] at had
  exact (congrArg (fun S : σ.H →L[ℂ] π.H ↦ S ξ) had).symm

/-- For [a topological group](hyp:G) and [two unitary representations](hyp:π,σ), taking
adjoints defines [an additive bijection between their spaces of continuous intertwiners
in opposite directions](goal). -/
noncomputable def intertwinerSpaceAdjointAddEquiv (π σ : GroupUnitaryRepresentation G) :
    intertwinerSpace π σ ≃+ intertwinerSpace σ π where
  toFun T := ⟨T.1.adjoint, intertwiner_adjoint_mem π σ T.1 T.2⟩
  invFun T := ⟨T.1.adjoint, intertwiner_adjoint_mem σ π T.1 T.2⟩
  left_inv T := Subtype.ext (ContinuousLinearMap.adjoint_adjoint T.1)
  right_inv T := Subtype.ext (ContinuousLinearMap.adjoint_adjoint T.1)
  map_add' T S := Subtype.ext (map_add ContinuousLinearMap.adjoint T.1 S.1)

/-- [Taking the adjoint of a scalar multiple of an intertwiner multiplies its adjoint
by the complex conjugate of that scalar](goal). -/
lemma intertwinerSpaceAdjointAddEquiv_smul (π σ : GroupUnitaryRepresentation G)
    (c : ℂ) (T : intertwinerSpace π σ) :
    intertwinerSpaceAdjointAddEquiv π σ (c • T) =
      (starRingEnd ℂ c) • intertwinerSpaceAdjointAddEquiv π σ T := by
  apply Subtype.ext
  exact ContinuousLinearMap.adjoint.map_smulₛₗ c T.1

/-- [The spaces of continuous intertwiners between two unitary representations in opposite
directions have equal complex finite rank](goal).

Here finite rank is recorded as zero for an infinite-dimensional space. -/
lemma intertwinerSpace_finrank_symm (π σ : GroupUnitaryRepresentation G) :
    Module.finrank ℂ (intertwinerSpace π σ) = Module.finrank ℂ (intertwinerSpace σ π) := by
  have hr := rank_eq_of_equiv_equiv (starRingEnd ℂ) (intertwinerSpaceAdjointAddEquiv π σ)
    (Function.Involutive.bijective (fun c : ℂ ↦ star_star c))
    (intertwinerSpaceAdjointAddEquiv_smul π σ)
  exact congrArg Cardinal.toNat hr



/-- For [a topological group](hyp:G) and [unitary representations with finite-dimensional
source space](hyp:π,σ), forgetting continuity gives [a complex-linear bijection between
continuous intertwiners and algebraic intertwiners](goal). -/
noncomputable def intertwinerSpaceAlgebraicEquiv (π σ : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] :
    intertwinerSpace π σ ≃ₗ[ℂ]
      (unitaryToCont π).toRepresentation.IntertwiningMap (unitaryToCont σ).toRepresentation where
  toFun T := {
    toLinearMap := T.1.toLinearMap
    isIntertwining' g := by
      apply LinearMap.ext
      intro ξ
      exact (Classical.choose_spec (intertwinerSpace_exists π σ) T.1).mp T.2 g ξ }
  invFun T := ⟨T.toLinearMap.toContinuousLinearMap,
    (Classical.choose_spec (intertwinerSpace_exists π σ) T.toLinearMap.toContinuousLinearMap).mpr
      (fun g ξ ↦ LinearMap.congr_fun (T.isIntertwining' g) ξ)⟩
  left_inv T := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro ξ
    rfl
  right_inv T := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro ξ
    rfl
  map_add' T S := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro ξ
    rfl
  map_smul' c T := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro ξ
    rfl

/-- For two finite-dimensional unitary representations, [the complex vector space of
continuous intertwiners is finite-dimensional](goal). -/
lemma intertwinerSpace_finiteDimensional (π σ : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ σ.H] :
    FiniteDimensional ℂ (intertwinerSpace π σ) := by
  let f : intertwinerSpace π σ →ₗ[ℂ] (π.H →ₗ[ℂ] σ.H) := {
    toFun T := T.1.toLinearMap
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  apply FiniteDimensional.of_injective f
  intro T S hTS
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro ξ
  exact LinearMap.congr_fun hTS ξ

/-- For two finite-dimensional unitary representations, [the multiplicity measured by
the dimension of their intertwiner space is unchanged when their order is reversed](goal). -/
lemma unitaryMultiplicity_symm (π σ : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ σ.H] :
    unitaryMultiplicity π σ = unitaryMultiplicity σ π := by
  have hfd₁ := intertwinerSpace_finiteDimensional π σ
  have hfd₂ := intertwinerSpace_finiteDimensional σ π
  simp only [unitaryMultiplicity, linearDimension, if_pos hfd₁, if_pos hfd₂]
  exact congrArg (fun n : ℕ ↦ (n : ℕ∞)) (intertwinerSpace_finrank_symm π σ)



/-- Given a complex-linear bijection between two vector spaces, [their dimensions agree,
with every infinite dimension recorded as infinity](goal). -/
lemma linearDimension_congr {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (e : E ≃ₗ[ℂ] F) : linearDimension E = linearDimension F := by
  classical
  by_cases hE : FiniteDimensional ℂ E
  · let : FiniteDimensional ℂ E := hE
    have hF : FiniteDimensional ℂ F := e.finiteDimensional
    simp only [linearDimension, if_pos hE, if_pos hF]
    exact congrArg (fun n : ℕ ↦ (n : ℕ∞)) e.finrank_eq
  · have hF : ¬ FiniteDimensional ℂ F := by
      intro hF
      let : FiniteDimensional ℂ F := hF
      exact hE e.symm.finiteDimensional
    simp only [linearDimension, if_neg hE, if_neg hF]



/-- Given [an equivalence between two source representations](hyp:e) and [an equivalence
between two target representations](hyp:f), composition with these equivalences gives
[a complex-linear bijection between the corresponding spaces of algebraic
intertwiners](goal). -/
noncomputable def representationHomCongr
    {G U₁ U₂ V₁ V₂ : Type u} [Group G]
    [AddCommGroup U₁] [Module ℂ U₁] [AddCommGroup U₂] [Module ℂ U₂]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {s₁ : Representation ℂ G U₁} {s₂ : Representation ℂ G U₂}
    {t₁ : Representation ℂ G V₁} {t₂ : Representation ℂ G V₂}
    (e : s₁.Equiv s₂) (f : t₁.Equiv t₂) :
    s₁.IntertwiningMap t₁ ≃ₗ[ℂ] s₂.IntertwiningMap t₂ where
  toFun T := f.toIntertwiningMap.comp (T.comp e.symm.toIntertwiningMap)
  invFun T := f.symm.toIntertwiningMap.comp (T.comp e.toIntertwiningMap)
  left_inv T := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change f.symm (f (T (e.symm (e x)))) = T x
    simp only [Representation.Equiv.symm_apply_apply]
  right_inv T := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change f (f.symm (T (e (e.symm x)))) = T x
    simp only [Representation.Equiv.apply_symm_apply]
  map_add' T S := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change f (T (e.symm x) + S (e.symm x)) = f (T (e.symm x)) + f (S (e.symm x))
    exact map_add f _ _
  map_smul' c T := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change f (c • T (e.symm x)) = c • f (T (e.symm x))
    exact map_smul f c _


end Papers.PedersenFellMooreRanks

