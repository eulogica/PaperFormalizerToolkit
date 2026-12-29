module

public import Papers.DixmierSpectra260926319v2.Certificate.RegularDiscreteGroupExactness
public import Papers.DixmierSpectra260926319v2.Certificate.RegularTensorSections
public import Papers.DixmierSpectra260926319v2.Certificate.SpatialExactSequence
public import Toolkit.Foundations.Operator.TensorDensity
public import Toolkit.Staging.CStarTensorNorms.FaithfulRepresentation

/-!
# Exactness of crossed products by exact groups

Let Γ be a discrete group whose reduced crossed products preserve exact sequences, and let Γ act on
an exact C*-algebra A. Then the reduced crossed product of A by Γ is exact. For an exact sequence
from I to D to Q, the spatial tensor products of A with I, D and Q form an exact sequence of
C*-algebras with actions of Γ, so their reduced crossed products form an exact sequence. The norm of
an algebraic tensor in the tensor product of the crossed product with D is its norm in the crossed
product of the tensor product, so the tensors lift with a bound on the norm. -/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity UniformSpace
open scoped CStarAlgebra TensorProduct

universe u a v w

variable {Γ : Type u} [Group Γ] [DecidableEq Γ] {A : Type a} [NonUnitalCStarAlgebra A]

/-- The linear map of algebraic tensor products with the identity of the second factor. -/
def tensorMap {X W : Type*} [AddCommGroup X] [Module ℂ X] [NonUnitalCStarAlgebra W] (D : Type*)
    [NonUnitalCStarAlgebra D] (e : X →ₗ[ℂ] W) : X ⊗[ℂ] D →ₗ[ℂ] W ⊗[ℂ] D := LinearMap.rTensor D e

lemma lTensor_tensorMap {X W D E : Type*} [AddCommGroup X] [Module ℂ X] [NonUnitalCStarAlgebra W]
    [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E] (e : X →ₗ[ℂ] W) (f : D →ₗ[ℂ] E)
    (y : X ⊗[ℂ] D) : LinearMap.lTensor W f (tensorMap D e y) =
      tensorMap E e (LinearMap.lTensor X f y) := by
  rw [tensorMap, tensorMap, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

namespace FaithfulRegularSystem

variable (s : FaithfulRegularSystem.{u, a, w} Γ A) {D E : Type v} [NonUnitalCStarAlgebra D]
  [NonUnitalCStarAlgebra E] {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] {ρ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K)} (hρ : Function.Injective ρ)
  {L : Type v} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {τ : E →⋆ₙₐ[ℂ] (L →L[ℂ] L)} (hτ : Function.Injective τ)

/-- The spatial tensor product with D, with the action on the first factor. -/
def tensor : FaithfulRegularSystem.{u, max w v, max w v} Γ (SpatialAlgebra s.representation ρ) where
  H := Completion (s.H ⊗[ℂ] K)
  action :=
    { toFun := fun g ↦ SpatialAlgebra.map s.faithful hρ s.faithful hρ (s.action g)
        (NonUnitalStarAlgHom.id ℂ D)
      map_one' := SpatialAlgebra.starHom_ext fun z ↦ by
        rw [SpatialAlgebra.map_of, map_one]
        exact congrArg _ (LinearMap.congr_fun TensorProduct.map_id z)
      map_mul' := fun g h ↦ SpatialAlgebra.starHom_ext fun z ↦ by
        change _ = SpatialAlgebra.map s.faithful hρ s.faithful hρ (s.action g)
          (NonUnitalStarAlgHom.id ℂ D) (SpatialAlgebra.map s.faithful hρ s.faithful hρ (s.action h)
            (NonUnitalStarAlgHom.id ℂ D) _)
        rw [SpatialAlgebra.map_of, SpatialAlgebra.map_of, SpatialAlgebra.map_of, map_mul,
          ← LinearMap.comp_apply, ← TensorProduct.map_comp]
        rfl }
  representation := NonUnitalStarSubalgebraClass.subtype _
  faithful := Subtype.val_injective

omit [DecidableEq Γ] in
lemma tensor_action_of (g : Γ) (z : A ⊗[ℂ] D) :
    (s.tensor hρ).action g (SpatialAlgebra.of s.representation ρ z) =
      SpatialAlgebra.of s.representation ρ (LinearMap.rTensor D (s.action g : A →ₗ[ℂ] A) z) :=
  SpatialAlgebra.map_of s.faithful hρ s.faithful hρ (s.action g) (NonUnitalStarAlgHom.id ℂ D) z

/-- A tensor of finitely supported functions and elements of D, as a function with values in the
spatial tensor product. -/
def tensorFunction (ρ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    (Γ →₀ A) ⊗[ℂ] D →ₗ[ℂ] Γ →₀ SpatialAlgebra s.representation ρ :=
  Finsupp.mapRange.linearMap (SpatialAlgebra.of s.representation ρ : A ⊗[ℂ] D →ₗ[ℂ] _) ∘ₗ
    tensorCoefficients

lemma tensorFunction_apply (z : (Γ →₀ A) ⊗[ℂ] D) (g : Γ) :
    s.tensorFunction ρ z g = SpatialAlgebra.of s.representation ρ (tensorCoefficients z g) := rfl

/-- The least norm of a tensor of finite sums is the norm of a finite sum in the crossed product of
the spatial tensor product. -/
theorem minimalNorm_finite (z : (Γ →₀ A) ⊗[ℂ] D) :
    minimalCStarTensorNorm s.Algebra D (tensorMap D s.finite z) =
      ‖(s.tensor hρ).finite (s.tensorFunction ρ z)‖ := by
  let σ : s.Algebra →⋆ₙₐ[ℂ] (RegularHilbertL2 Γ s.H →L[ℂ] RegularHilbertL2 Γ s.H) :=
    NonUnitalStarSubalgebraClass.subtype _
  have h1 : minimalCStarTensorNorm s.Algebra D (tensorMap D s.finite z) =
      ‖tensorAction σ ρ (LinearMap.rTensor D s.finite z)‖ :=
    DFunLike.congr_fun (eq_of_isLeastCStarTensorNorm (isLeast_minimalCStarTensorNorm s.Algebra D)
      (isLeast_spatialNorm (π := σ) Subtype.val_injective hρ)) _
  rw [h1]
  refine norm_tensorAction_eq_norm_regular (α := s.action) (π := s.representation) ρ (σ := σ)
    (e := s.finite) (fun _ ↦ rfl) z (s.tensorFunction ρ z) (β := (s.tensor hρ).action)
    (τ := (s.tensor hρ).representation) fun t g ↦ ?_
  rw [tensorFunction_apply, tensor_action_of]
  rfl

/-- The monomials depend continuously on the coefficient. -/
lemma continuous_monomial (g : Γ) : Continuous (s.monomial g) := by
  have h1 : Continuous (regularHilbertCoefficientLinear s.action s.representation) :=
    AddMonoidHomClass.continuous_of_bound _ 1 fun a ↦ by
      rw [one_mul]
      exact norm_regularOperatorDiagonal_le _ _ _ _
  exact Continuous.subtype_mk (h1.mul continuous_const) _

/-- A subspace of the crossed product which contains the monomials with coefficients in a dense set
is dense. -/
lemma denseRange_of_monomial {X Y : Type*} [AddCommGroup Y] [Module ℂ Y] {e : X → A}
    (he : DenseRange e) {L : Y →ₗ[ℂ] s.Algebra} (hL : ∀ g x, ∃ y, L y = s.monomial g (e x)) :
    DenseRange L := by
  have hfin : DenseRange s.monomials.finiteSum := by
    rw [s.finiteSum_monomials]
    exact s.denseRange_finite
  have hS : IsClosed ((LinearMap.range L).topologicalClosure : Set s.Algebra) :=
    Submodule.isClosed_topologicalClosure _
  refine fun x ↦ s.monomials.mem_of_monomials hfin hS (fun g y ↦ ?_) x
  rw [s.monomials_toLinear]
  exact DenseRange.induction_on (p := fun y ↦ s.monomial g y ∈
    (LinearMap.range L).topologicalClosure) he y (hS.preimage (s.continuous_monomial g))
    fun x ↦ Submodule.le_topologicalClosure _ (hL g x)

/-- The finite sums with coefficients in the algebraic tensor product are dense in the crossed
product of the spatial tensor product. -/
theorem denseRange_finite_tensorFunction :
    DenseRange fun z ↦ (s.tensor hρ).finite (s.tensorFunction ρ z) := by
  refine (s.tensor hρ).denseRange_of_monomial (SpatialAlgebra.denseRange_of s.representation ρ)
    (L := (s.tensor hρ).finite ∘ₗ s.tensorFunction ρ) fun g z ↦
      ⟨(TensorProduct.finsuppLeft ℂ ℂ A D Γ).symm (Finsupp.single g z), ?_⟩
  rw [← finite_single]
  refine congrArg (s.tensor hρ).finite (Finsupp.ext fun h ↦ ?_)
  rw [tensorFunction_apply, tensorCoefficients, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · rfl
  · exact map_zero (SpatialAlgebra.of s.representation ρ)

omit [DecidableEq Γ] in
/-- A *-homomorphism of the second factor is equivariant. -/
lemma equivariant_spatialTensorRight (f : D →⋆ₙₐ[ℂ] E) :
    (s.tensor hρ).Equivariant (s.tensor hτ) (spatialTensorRight s.faithful hρ hτ f) := by
  intro g x
  let Φ := spatialTensorRight s.faithful hρ hτ f
  refine DFunLike.congr_fun (SpatialAlgebra.starHom_ext (Φ := Φ.comp ((s.tensor hρ).action g))
    (Ψ := ((s.tensor hτ).action g).comp Φ) fun z ↦ ?_) x
  change Φ ((s.tensor hρ).action g _) = (s.tensor hτ).action g (Φ _)
  rw [tensor_action_of, spatialTensorRight_of, spatialTensorRight_of, tensor_action_of,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

omit [Group Γ] in
lemma tensorCoefficients_lTensor (f : D →ₗ[ℂ] E) (z : (Γ →₀ A) ⊗[ℂ] D) (g : Γ) :
    tensorCoefficients (LinearMap.lTensor (Γ →₀ A) f z) g =
      LinearMap.lTensor A f (tensorCoefficients z g) := by
  induction z with
  | zero => simp only [map_zero, Finsupp.zero_apply]
  | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
  | tmul a d =>
    rw [LinearMap.lTensor_tmul]
    refine (TensorProduct.finsuppLeft_apply_tmul_apply _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (TensorProduct.finsuppLeft_apply_tmul_apply _ _ _).symm)
    rw [LinearMap.lTensor_tmul]

lemma mapRange_tensorFunction (f : D →⋆ₙₐ[ℂ] E) (z : (Γ →₀ A) ⊗[ℂ] D) :
    (s.tensorFunction ρ z).mapRange (spatialTensorRight s.faithful hρ hτ f) (map_zero _) =
      s.tensorFunction τ (LinearMap.lTensor (Γ →₀ A) (f : D →ₗ[ℂ] E) z) := by
  refine Finsupp.ext fun g ↦ ?_
  rw [Finsupp.mapRange_apply, tensorFunction_apply, tensorFunction_apply, spatialTensorRight_of,
    tensorCoefficients_lTensor]

/-- The tensors of finite sums and elements of D are dense for the least norm. -/
lemma exists_minimalNorm_sub_finite_lt (z : s.Algebra ⊗[ℂ] D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : (Γ →₀ A) ⊗[ℂ] D,
      minimalDist s.Algebra D z (tensorMap D s.finite y) < δ := by
  have hG := isLeast_minimalCStarTensorNorm s.Algebra D
  obtain ⟨w', hw', hww⟩ := exists_mem_map₂_sub_lt hG.1.isCStarSeminorm
    (S := LinearMap.range s.finite) (T := ⊤) s.denseRange_finite
    (by rw [Submodule.top_coe]; exact dense_univ) z hδ
  obtain ⟨y, rfl⟩ : w' ∈ LinearMap.range (tensorMap D s.finite) := by
    refine (Submodule.map₂_le (p := LinearMap.range s.finite) (q := ⊤)).mpr ?_ hw'
    rintro _ ⟨a, rfl⟩ d -
    exact ⟨a ⊗ₜ d, rfl⟩
  exact ⟨y, hww⟩

omit [NonUnitalCStarAlgebra E] in
lemma IsInducedMap.apply_finite {B : Type*} [NonUnitalCStarAlgebra B]
    {s : FaithfulRegularSystem Γ A} {t : FaithfulRegularSystem Γ B} {f : A →⋆ₙₐ[ℂ] B}
    {F : s.Algebra →⋆ₙₐ[ℂ] t.Algebra}
    (hF : s.IsInducedMap t f F) (a : Γ →₀ A) :
    F (s.finite a) = t.finite (a.mapRange f (map_zero f)) := by
  induction a using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapRange_zero, map_zero, map_zero, map_zero]
  | add a b ha hb => rw [Finsupp.mapRange_add (map_add f), map_add, map_add, map_add, ha, hb]
  | single g a => rw [Finsupp.mapRange_single, finite_single, finite_single, hF]

omit [Group Γ] [DecidableEq Γ] in
lemma minimalNorm_rTensor_sub {W : Type*} [NonUnitalCStarAlgebra W] (e : (Γ →₀ A) →ₗ[ℂ] W)
    (y z : (Γ →₀ A) ⊗[ℂ] E) :
    minimalDist W E (tensorMap E e y) (tensorMap E e z) =
      minimalCStarTensorNorm W E (tensorMap E e (y - z)) := by
  rw [minimalDist, map_sub (tensorMap E e)]

lemma norm_finite_sub {T U Y Z : Type*} [NonUnitalCStarAlgebra T] [NonUnitalCStarAlgebra U]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z] {t : FaithfulRegularSystem Γ T}
    {r : FaithfulRegularSystem Γ U} {F : t.Algebra →⋆ₙₐ[ℂ] r.Algebra} {b : Y →ₗ[ℂ] Γ →₀ U}
    {c : Z →ₗ[ℂ] Γ →₀ T} {j : Z →ₗ[ℂ] Y} (hF : ∀ z, F (t.finite (c z)) = r.finite (b (j z)))
    (y : Y) (z : Z) :
    ‖r.finite (b y) - F (t.finite (c z))‖ = ‖r.finite (b (y - j z))‖ := by
  rw [hF, map_sub, map_sub]

variable {f : D →⋆ₙₐ[ℂ] E} {F : (s.tensor hρ).Algebra →⋆ₙₐ[ℂ] (s.tensor hτ).Algebra}

/-- The map of the crossed products induced by a map of the second factor. -/
lemma induced_finite_tensorFunction
    (hF : (s.tensor hρ).IsInducedMap (s.tensor hτ) (spatialTensorRight s.faithful hρ hτ f) F)
    (y : (Γ →₀ A) ⊗[ℂ] D) : F ((s.tensor hρ).finite (s.tensorFunction ρ y)) =
      (s.tensor hτ).finite (s.tensorFunction τ (LinearMap.lTensor (Γ →₀ A) (f : D →ₗ[ℂ] E) y)) := by
  rw [hF.apply_finite, mapRange_tensorFunction]

/-- The norm of the image of a tensor of finite sums. -/
lemma norm_induced_finite
    (hF : (s.tensor hρ).IsInducedMap (s.tensor hτ) (spatialTensorRight s.faithful hρ hτ f) F)
    (y : (Γ →₀ A) ⊗[ℂ] D) : ‖F ((s.tensor hρ).finite (s.tensorFunction ρ y))‖ =
      minimalCStarTensorNorm s.Algebra E (LinearMap.lTensor s.Algebra (f : D →ₗ[ℂ] E)
        (tensorMap D s.finite y)) := by
  rw [s.induced_finite_tensorFunction hρ hτ hF, lTensor_tensorMap, s.minimalNorm_finite hτ]

/-- The distance of a tensor of finite sums from the image of another one. -/
lemma norm_finite_sub_induced
    (hF : (s.tensor hρ).IsInducedMap (s.tensor hτ) (spatialTensorRight s.faithful hρ hτ f) F)
    (y : (Γ →₀ A) ⊗[ℂ] E) (z : (Γ →₀ A) ⊗[ℂ] D) :
    ‖(s.tensor hτ).finite (s.tensorFunction τ y) -
        F ((s.tensor hρ).finite (s.tensorFunction ρ z))‖ =
      minimalDist s.Algebra E (tensorMap E s.finite y)
        (LinearMap.lTensor s.Algebra (f : D →ₗ[ℂ] E) (tensorMap D s.finite z)) := by
  refine (norm_finite_sub (s.induced_finite_tensorFunction hρ hτ hF) y z).trans ?_
  refine (s.minimalNorm_finite hτ _).symm.trans ?_
  rw [lTensor_tensorMap, minimalNorm_rTensor_sub]

include hρ hτ in
/-- Tensors of finite sums have approximate lifts. -/
lemma exists_finite_lift_lt {I : Type v} [NonUnitalCStarAlgebra I] {J : Type v}
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] {π : I →⋆ₙₐ[ℂ] (J →L[ℂ] J)}
    (hπ : Function.Injective π) (hΓ : RegularDiscreteGroupExact.{u, max w v, max w v} Γ)
    {i : I →⋆ₙₐ[ℂ] D} {q : D →⋆ₙₐ[ℂ] E} (h : CStarShortExactPair i q) (hA : HasBoundedLifts A q)
    (y : (Γ →₀ A) ⊗[ℂ] D) {δ : ℝ} (hδ : 0 < δ) : ∃ w : s.Algebra ⊗[ℂ] I,
      minimalDist s.Algebra D (tensorMap D s.finite y)
        (LinearMap.lTensor s.Algebra (i : I →ₗ[ℂ] D) w) <
      minimalCStarTensorNorm s.Algebra E (LinearMap.lTensor s.Algebra (q : D →ₗ[ℂ] E)
        (tensorMap D s.finite y)) + δ := by
  obtain ⟨iR, qR, hiR, hqR, -, -, hker⟩ := hΓ _ _ _ (s.tensor hπ) (s.tensor hρ) (s.tensor hτ)
    (spatialTensorRight s.faithful hπ hρ i) (spatialTensorRight s.faithful hρ hτ q)
    (s.equivariant_spatialTensorRight hπ hρ i) (s.equivariant_spatialTensorRight hρ hτ q)
    (spatial_shortExact s.faithful hπ hρ hτ h hA)
  obtain ⟨v, hv⟩ := exists_norm_sub_apply_lt (fun x hx ↦ (hker x).mp hx)
    (s.denseRange_finite_tensorFunction hπ) ((s.tensor hρ).finite (s.tensorFunction ρ y)) hδ
  refine ⟨tensorMap I s.finite v, ?_⟩
  have h1 := s.norm_finite_sub_induced hπ hρ hiR y v
  have h2 := s.norm_induced_finite hρ hτ hqR y
  exact h1.symm.trans_lt (hv.trans_eq (congrArg (· + δ) h2))

/-- **Lifting tensors with a bound on the norm**: this holds for the crossed product of an exact
C*-algebra by a group whose reduced crossed products preserve exact sequences. -/
theorem hasBoundedLifts {I : Type v} [NonUnitalCStarAlgebra I]
    (hΓ : RegularDiscreteGroupExact.{u, max w v, max w v} Γ) {i : I →⋆ₙₐ[ℂ] D} {q : D →⋆ₙₐ[ℂ] E}
    (h : CStarShortExactPair i q) (hA : HasBoundedLifts A q) : HasBoundedLifts s.Algebra q := by
  obtain ⟨⟨HI, πI⟩, hI⟩ := exists_faithful_hilbertRepresentation I
  obtain ⟨⟨HD, πD⟩, hD⟩ := exists_faithful_hilbertRepresentation D
  obtain ⟨⟨HE, πE⟩, hE⟩ := exists_faithful_hilbertRepresentation E
  refine hasBoundedLifts_of_dense (i := i) h.2.1 (fun x ↦ (h.2.2 _).mpr ⟨x, rfl⟩)
    (P := Set.range (tensorMap D s.finite)) (fun z δ hδ ↦ ?_) ?_
  · obtain ⟨y, hy⟩ := s.exists_minimalNorm_sub_finite_lt z hδ
    exact ⟨_, ⟨y, rfl⟩, hy⟩
  · rintro _ ⟨y, rfl⟩ δ hδ
    exact s.exists_finite_lift_lt hD hE hI hΓ h hA y hδ

/-- **Exactness of crossed products**: the reduced crossed product of an exact C*-algebra by a group
whose reduced crossed products preserve exact sequences is exact. -/
theorem cstarExact_algebra (hΓ : RegularDiscreteGroupExact.{u, max w v, max w v} Γ)
    (hA : CStarExact.{a, v} A) : CStarExact.{max u w, v} s.Algebra := by
  rw [cstarExact_iff_hasBoundedLifts] at hA ⊢
  exact fun I D Q _ _ _ i q h ↦ s.hasBoundedLifts hΓ h (hA I D Q i q h)

end FaithfulRegularSystem

end Papers.DixmierSpectra260926319v2.Certificate
