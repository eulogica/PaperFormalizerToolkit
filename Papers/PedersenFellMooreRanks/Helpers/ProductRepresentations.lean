module
public import Papers.PedersenFellMooreRanks.Helpers.Induced
public import Papers.PedersenFellMooreRanks.Helpers.MaximalCStarTensorProduct
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Group products: the direct Choi bridges
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open scoped TensorProduct InnerProductSpace CStarAlgebra
-- @env: S3
variable (G L : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L]

/-- For [groups G](hyp:G) and [L](hyp:L), with [a unitary representation of G](hyp:π)
and [a unitary representation of L](hyp:σ), the [tensor Hilbert space](goal) is the
completion of the algebraic tensor product of their Hilbert spaces. -/
abbrev TensorHilbert (π : GroupUnitaryRepresentation G) (σ : GroupUnitaryRepresentation L) :=
  UniformSpace.Completion (π.H ⊗[ℂ] σ.H)
/-- For [groups G](hyp:G) and [L](hyp:L), [representations of G](hyp:π) and [L](hyp:σ),
and [a vector in the first representation space](hyp:ξ) and
[a vector in the second](hyp:η), their [pure tensor](goal) is their elementary tensor
viewed in the completed tensor Hilbert space. -/
noncomputable def pureTensor (π : GroupUnitaryRepresentation G) (σ : GroupUnitaryRepresentation L)
    (ξ : π.H) (η : σ.H) : TensorHilbert G L π σ :=
  ((ξ ⊗ₜ[ℂ] η : π.H ⊗[ℂ] σ.H) : UniformSpace.Completion (π.H ⊗[ℂ] σ.H))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma groupUnitary_isometry (π : GroupUnitaryRepresentation G) (g : G) :
    Isometry (π.op g) := by
  rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
  apply ContinuousLinearMap.ext
  intro ξ
  have hx := congrArg (fun T : π.H →L[ℂ] π.H => T ξ) (π.isUnitary g).1
  simpa [ContinuousLinearMap.star_eq_adjoint] using hx

private noncomputable def tensorActionMap (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation L) (g : G × L) :
    (π.H ⊗[ℂ] σ.H) →L[ℂ] (π.H ⊗[ℂ] σ.H) :=
  TensorProduct.mapL (π.op g.1) (σ.op g.2)

private noncomputable def completedTensorAction (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation L) (g : G × L) :
    TensorHilbert G L π σ →L[ℂ] TensorHilbert G L π σ :=
  (tensorActionMap G L π σ g).completion

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] in
private lemma tensorActionMap_isometry (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation L) (g : G × L) :
    Isometry (tensorActionMap G L π σ g) := by
  have hπ := groupUnitary_isometry G π g.1
  have hσ := groupUnitary_isometry L σ g.2
  let f : π.H →ₗᵢ[ℂ] π.H :=
    { toLinearMap := (π.op g.1).toLinearMap
      norm_map' := fun x ↦ by simpa using hπ.dist_eq x 0 }
  let k : σ.H →ₗᵢ[ℂ] σ.H :=
    { toLinearMap := (σ.op g.2).toLinearMap
      norm_map' := fun x ↦ by simpa using hσ.dist_eq x 0 }
  have hf : f.toContinuousLinearMap = π.op g.1 := by ext x; rfl
  have hk : k.toContinuousLinearMap = σ.op g.2 := by ext x; rfl
  have heq : (TensorProduct.mapIsometry f k).toContinuousLinearMap =
      tensorActionMap G L π σ g := by
    rw [TensorProduct.toContinuousLinearMap_mapIsometry, hf, hk]
    rfl
  rw [← heq]
  exact (TensorProduct.mapIsometry f k).isometry

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] in
private lemma completedTensorAction_isometry (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation L) (g : G × L) :
    Isometry (completedTensorAction G L π σ g) := by
  simpa only [completedTensorAction, ContinuousLinearMap.coe_completion] using
    (tensorActionMap_isometry G L π σ g).completion_map

private lemma completedTensorAction_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f g : E →L[ℂ] E) :
    f.completion ∘L g.completion = (f ∘L g).completion := by
  ext x
  have h := congrArg (fun k : UniformSpace.Completion E → UniformSpace.Completion E => k x)
    (UniformSpace.Completion.map_comp f.uniformContinuous g.uniformContinuous)
  simpa only [ContinuousLinearMap.coe_completion, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply] using h

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] in
private lemma tensorActionMap_one (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation L) : tensorActionMap G L π σ 1 = 1 := by
  change TensorProduct.mapL (π.op 1) (σ.op 1) = 1
  rw [π.map_one, σ.map_one]
  exact TensorProduct.mapL_id_id

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] in
private lemma tensorActionMap_mul (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation L) (g h : G × L) :
    tensorActionMap G L π σ (g * h) =
      tensorActionMap G L π σ g * tensorActionMap G L π σ h := by
  change TensorProduct.mapL (π.op (g.1 * h.1)) (σ.op (g.2 * h.2)) = _
  rw [π.map_mul, σ.map_mul]
  simpa only [ContinuousLinearMap.mul_def, tensorActionMap] using
    TensorProduct.mapL_comp (π.op g.1) (π.op h.1) (σ.op g.2) (σ.op h.2)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] in
private lemma completedTensorAction_one (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation L) : completedTensorAction G L π σ 1 = 1 := by
  ext x
  simp [completedTensorAction, tensorActionMap_one, ContinuousLinearMap.coe_completion]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] in
private lemma completedTensorAction_mul (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation L) (g h : G × L) :
    completedTensorAction G L π σ (g * h) =
      completedTensorAction G L π σ g * completedTensorAction G L π σ h := by
  rw [completedTensorAction, completedTensorAction, completedTensorAction,
    tensorActionMap_mul, ContinuousLinearMap.mul_def]
  exact (completedTensorAction_comp _ _).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] in
private lemma tensorActionMap_orbit_continuous (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation L) (x : π.H ⊗[ℂ] σ.H) :
    Continuous (fun g : G × L ↦ tensorActionMap G L π σ g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simpa [tensorActionMap] using continuous_const
  | tmul ξ η =>
      change Continuous (fun g : G × L ↦ π.op g.1 ξ ⊗ₜ[ℂ] σ.op g.2 η)
      exact TensorProduct.continuous_tmul.comp
        (Continuous.prodMk ((π.stronglyContinuous ξ).comp continuous_fst)
          ((σ.stronglyContinuous η).comp continuous_snd))
  | add x y hx hy =>
      have h : (fun g : G × L ↦ tensorActionMap G L π σ g (x + y)) =
          (fun g ↦ tensorActionMap G L π σ g x) + fun g ↦ tensorActionMap G L π σ g y := by
        funext g
        simp [tensorActionMap]
      rw [h]
      exact hx.add hy

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] in
private lemma completedTensorAction_orbit_continuous (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation L) (ξ : TensorHilbert G L π σ) :
    Continuous (fun g : G × L ↦ completedTensorAction G L π σ g ξ) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  change Filter.Tendsto (fun g : G × L ↦ completedTensorAction G L π σ g ξ)
    (nhds g₀) (nhds (completedTensorAction G L π σ g₀ ξ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hx⟩ := (Metric.denseRange_iff.mp
    (UniformSpace.Completion.denseRange_coe :
      DenseRange (fun x : π.H ⊗[ℂ] σ.H ↦ (x : TensorHilbert G L π σ))))
      ξ (ε / 3) (by positivity)
  have hmiddle : ∀ᶠ g in nhds g₀,
      dist (tensorActionMap G L π σ g x) (tensorActionMap G L π σ g₀ x) < ε / 3 := by
    have h : ContinuousAt (fun g : G × L ↦ tensorActionMap G L π σ g x) g₀ :=
      (tensorActionMap_orbit_continuous G L π σ x).continuousAt
    change Filter.Tendsto (fun g : G × L ↦ tensorActionMap G L π σ g x)
      (nhds g₀) (nhds (tensorActionMap G L π σ g₀ x)) at h
    rw [Metric.tendsto_nhds] at h
    exact h (ε / 3) (by positivity)
  filter_upwards [hmiddle] with g hg
  have hleft : dist (completedTensorAction G L π σ g ξ)
      (completedTensorAction G L π σ g (x : TensorHilbert G L π σ)) < ε / 3 := by
    rw [(completedTensorAction_isometry G L π σ g).dist_eq]
    exact hx
  have hright : dist (completedTensorAction G L π σ g₀ (x : TensorHilbert G L π σ))
      (completedTensorAction G L π σ g₀ ξ) < ε / 3 := by
    rw [(completedTensorAction_isometry G L π σ g₀).dist_eq]
    simpa [dist_comm] using hx
  have hmid : dist (completedTensorAction G L π σ g (x : TensorHilbert G L π σ))
      (completedTensorAction G L π σ g₀ (x : TensorHilbert G L π σ)) < ε / 3 := by
    simpa [completedTensorAction, ContinuousLinearMap.completion_apply_coe] using hg
  calc
    dist (completedTensorAction G L π σ g ξ) (completedTensorAction G L π σ g₀ ξ) ≤
        dist (completedTensorAction G L π σ g ξ)
            (completedTensorAction G L π σ g (x : TensorHilbert G L π σ)) +
          (dist (completedTensorAction G L π σ g (x : TensorHilbert G L π σ))
            (completedTensorAction G L π σ g₀ (x : TensorHilbert G L π σ)) +
          dist (completedTensorAction G L π σ g₀ (x : TensorHilbert G L π σ))
            (completedTensorAction G L π σ g₀ ξ)) := by
      exact le_trans
        (dist_triangle (completedTensorAction G L π σ g ξ)
          (completedTensorAction G L π σ g (x : TensorHilbert G L π σ))
          (completedTensorAction G L π σ g₀ ξ))
        (add_le_add (le_rfl)
          (dist_triangle (completedTensorAction G L π σ g (x : TensorHilbert G L π σ))
            (completedTensorAction G L π σ g₀ (x : TensorHilbert G L π σ))
            (completedTensorAction G L π σ g₀ ξ)))
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- For unitary representations of two groups, [there exists a multiplicative action of the
product group on the completed tensor Hilbert space by unitary operators, with continuous
vector orbits, which acts on pure tensors by applying each factor representation to its
corresponding vector](goal). -/
lemma tensorGroupAction_exists (π : GroupUnitaryRepresentation G) (σ :
  GroupUnitaryRepresentation L) :
    ∃ R : G × L →* (TensorHilbert G L π σ →L[ℂ] TensorHilbert G L π σ),
      (∀ g, star (R g) * R g = 1 ∧ R g * star (R g) = 1) ∧
      (∀ ξ, Continuous (fun g ↦ R g ξ)) ∧
      ∀ g ξ η, R g (pureTensor G L π σ ξ η) =
        pureTensor G L π σ (π.op g.1 ξ) (σ.op g.2 η) := by
  classical
  let R : G × L →* (TensorHilbert G L π σ →L[ℂ] TensorHilbert G L π σ) :=
    { toFun := completedTensorAction G L π σ
      map_one' := completedTensorAction_one G L π σ
      map_mul' := completedTensorAction_mul G L π σ }
  refine ⟨R, ?_, ?_, ?_⟩
  · intro g
    have hleft : R g * R g⁻¹ = 1 := by simpa using (R.map_mul g g⁻¹).symm
    have hright : R g⁻¹ * R g = 1 := by simpa using (R.map_mul g⁻¹ g).symm
    have hiso : Isometry (R g) := by
      change Isometry (completedTensorAction G L π σ g)
      exact completedTensorAction_isometry G L π σ g
    let u : TensorHilbert G L π σ →ₗᵢ[ℂ] TensorHilbert G L π σ :=
      { toLinearMap := (R g).toLinearMap
        norm_map' := fun x ↦ by simpa using hiso.dist_eq x 0 }
    have hu : u.toContinuousLinearMap = R g := by ext x; rfl
    have hsurj : Function.Surjective u := by
      intro x
      refine ⟨R g⁻¹ x, ?_⟩
      change (R g) (R g⁻¹ x) = x
      have hx := congrArg (fun T : TensorHilbert G L π σ →L[ℂ] TensorHilbert G L π σ => T x)
        hleft
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using hx
    let U := LinearIsometryEquiv.ofSurjective u hsurj
    have hinj : Function.Injective (R g) := by
      intro x y hxy
      apply dist_eq_zero.mp
      calc
        dist x y = dist (R g x) (R g y) := (hiso.dist_eq x y).symm
        _ = 0 := by rw [hxy]; simp
    have hsymm : (U.symm : TensorHilbert G L π σ →L[ℂ] TensorHilbert G L π σ) =
        R g⁻¹ := by
      ext x
      apply hinj
      calc
        (R g) (U.symm x) = x := by
          change u (U.symm x) = x
          exact U.apply_symm_apply x
        _ = (R g) (R g⁻¹ x) := by
          symm
          have hx := congrArg
            (fun T : TensorHilbert G L π σ →L[ℂ] TensorHilbert G L π σ => T x) hleft
          simpa only [mul_apply_eq_comp, one_apply_eq_self] using hx
    have hstar : star (R g) = R g⁻¹ := by
      calc
        star (R g) = ContinuousLinearMap.adjoint (R g) := by
          rw [ContinuousLinearMap.star_eq_adjoint]
        _ = ContinuousLinearMap.adjoint (u.toContinuousLinearMap) := by rw [← hu]
        _ = (U.symm : TensorHilbert G L π σ →L[ℂ] TensorHilbert G L π σ) :=
          U.adjoint_eq_symm
        _ = R g⁻¹ := hsymm
    exact ⟨by rw [hstar]; exact hright, by rw [hstar]; exact hleft⟩
  · intro ξ
    change Continuous (fun g ↦ completedTensorAction G L π σ g ξ)
    exact completedTensorAction_orbit_continuous G L π σ ξ
  · intro g ξ η
    simp [R, completedTensorAction, tensorActionMap, pureTensor,
      ContinuousLinearMap.completion_apply_coe]
/-- For [groups G](hyp:G) and [L](hyp:L) and [unitary representations of G](hyp:π)
and [L](hyp:σ), the [tensor representation of the product group](goal) acts on the
completed tensor Hilbert space by applying the two representations in their respective factors. -/
noncomputable def tensorGroupRepresentation (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation L) : GroupUnitaryRepresentation (G × L) where
  H := TensorHilbert G L π σ
  op := fun g ↦ Classical.choose (tensorGroupAction_exists G L π σ) g
  map_one := (Classical.choose (tensorGroupAction_exists G L π σ)).map_one
  map_mul := (Classical.choose (tensorGroupAction_exists G L π σ)).map_mul
  isUnitary := (Classical.choose_spec (tensorGroupAction_exists G L π σ)).1
  stronglyContinuous := (Classical.choose_spec (tensorGroupAction_exists G L π σ)).2.1

/-- For [groups G](hyp:G) and [L](hyp:L) and [a unitary representation of their product](hyp:R),
the [left factor representation](goal) restricts the action to pairs whose second coordinate
is the identity. -/
def productLeftRepresentation (R : GroupUnitaryRepresentation (G × L)) :=
  restrictUnitary R (MonoidHom.inl G L) (continuous_id.prodMk continuous_const)
/-- For [groups G](hyp:G) and [L](hyp:L) and [a unitary representation of their product](hyp:R),
the [right factor representation](goal) restricts the action to pairs whose first coordinate
is the identity. -/
def productRightRepresentation (R : GroupUnitaryRepresentation (G × L)) :=
  restrictUnitary R (MonoidHom.inr G L) (continuous_const.prodMk continuous_id)

section Integration

variable [MeasurableSpace G] [BorelSpace G]

/-- If [a bounded linear operator commutes with every operator of a strongly continuous
unitary representation](hyp:hT), then [it also commutes with the integrated operator
associated with any integrable function on the group](goal). -/
lemma integratedL1Form_commutes (π : StronglyContinuousUnitaryRepresentation.{u, u} G)
    (T : π.H →L[ℂ] π.H) (hT : ∀ g, T * π.op g = π.op g * T) (f : HaarL1 G) :
    T * integratedL1Form G π f = integratedL1Form G π f * T := by
  classical
  let hf : HaarL1Representative G f :=
    ⟨fun g ↦ f g, Filter.Eventually.of_forall (fun _ ↦ rfl), f.1.aestronglyMeasurable⟩
  let D : IntegratedL1FormData G (fullGroupCStarConstruction G).l1 π :=
    Classical.choice (blackadar_integrated_l1_form_exists G (fullGroupCStarConstruction G).l1 π)
  ext ξ
  apply ext_inner_left ℂ
  intro η
  change inner ℂ η (T (D.toContinuousLinearMap f ξ)) =
    inner ℂ η (D.toContinuousLinearMap f (T ξ))
  rw [← ContinuousLinearMap.adjoint_inner_left, D.coefficient_formula f hf ξ,
    D.coefficient_formula f hf (T ξ)]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with g
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hh := congrArg (fun A : π.H →L[ℂ] π.H ↦ A ξ) (hT g)
  exact congrArg (fun z : π.H ↦ hf.toFun g * inner ℂ η z) hh


/-- If [a bounded linear operator commutes with every operator of a strongly continuous
unitary representation](hyp:hT), then [it commutes with the integrated representation
of every element of the full group C*-algebra](goal). -/
lemma integratedForm_commutes (π : StronglyContinuousUnitaryRepresentation.{u, u} G)
    (T : π.H →L[ℂ] π.H) (hT : ∀ g, T * π.op g = π.op g * T)
    (a : FullGroupCStarAlgebra G) :
    T * integratedForm G π a = integratedForm G π a * T := by
  let N := (fullGroupCStarConstruction G).completion.nullSubmodule
  let F : HaarL1 G → FullGroupCStarAlgebra G :=
    fun f ↦ fullGroupCStarCompletionMap G (Submodule.mkQ N f)
  let S : Set (FullGroupCStarAlgebra G) :=
    {a | T * integratedForm G π a = integratedForm G π a * T}
  have hS : IsClosed S := by
    apply isClosed_eq
    · exact continuous_const.mul (map_continuous _)
    · exact (map_continuous _).mul continuous_const
  have hF_dense : Dense (Set.range F) := by
    have hrange : Set.range F = Set.range (fullGroupCStarCompletionMap G) := by
      ext b
      constructor
      · rintro ⟨f, rfl⟩
        exact ⟨Submodule.mkQ N f, rfl⟩
      · rintro ⟨q, rfl⟩
        obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective N q
        exact ⟨f, rfl⟩
    rw [hrange]
    exact (fullGroupCStarConstruction G).completion.dense_range
  have hsubset : Set.range F ⊆ S := by
    rintro b ⟨f, rfl⟩
    change T * integratedForm G π (F f) = integratedForm G π (F f) * T
    dsimp only [F]
    rw [integratedForm_agrees]
    exact integratedL1Form_commutes G π T hT f
  exact closure_minimal hsubset hS (hF_dense.closure_eq.symm ▸ Set.mem_univ a)


end Integration


/-- For a unitary representation of a product group, [there is a unique complex-linear
map preserving multiplication and adjoints from the maximal tensor product of the two group
C*-algebras to operators on the representation space, sending each elementary tensor to
the product of the two integrated factor operators](goal).

The maximal tensor universal property is applied after proving commutation of integrated
marginals. It does not supply the group-level algebra isomorphism. -/
lemma productIntegratedTensorMap_exists (R : GroupUnitaryRepresentation (G × L)) :
    ∃! Φ : MaximalCStarTensorProduct (A := GroupAlgebra G) (B := GroupAlgebra L) →⋆ₙₐ[ℂ]
      (R.H →L[ℂ] R.H), ∀ a b,
      Φ (maximalCStarTensorProductElementary a b) =
        (show R.H →L[ℂ] R.H from (groupIntegratedRepresentation G (productLeftRepresentation G
          L R)).ρ a) *
          (show R.H →L[ℂ] R.H from (groupIntegratedRepresentation L (productRightRepresentation
            G L R)).ρ b) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  refine maximalCStarTensorProduct_universal
    (groupIntegratedRepresentation G (productLeftRepresentation G L R)).ρ
    (groupIntegratedRepresentation L (productRightRepresentation G L R)).ρ ?_
  intro a b
  have hgroup (g : G) (l : L) :
      R.op (g, 1) * R.op (1, l) = R.op (1, l) * R.op (g, 1) := by
    calc
      R.op (g, 1) * R.op (1, l) = R.op ((g, 1) * (1, l)) :=
        (R.map_mul _ _).symm
      _ = R.op ((1, l) * (g, 1)) := by simp only [Prod.mk_mul_mk, mul_one, one_mul]
      _ = R.op (1, l) * R.op (g, 1) := R.map_mul _ _
  have hleft (l : L) :
      (show R.H →L[ℂ] R.H from (groupIntegratedRepresentation G
        (productLeftRepresentation G L R)).ρ a) * R.op (1, l) =
        R.op (1, l) * (show R.H →L[ℂ] R.H from (groupIntegratedRepresentation G
          (productLeftRepresentation G L R)).ρ a) := by
    exact (integratedForm_commutes G (productLeftRepresentation G L R)
      (R.op (1, l)) (fun g ↦ (hgroup g l).symm) a).symm
  exact integratedForm_commutes L (productRightRepresentation G L R)
    ((groupIntegratedRepresentation G (productLeftRepresentation G L R)).ρ a)
    hleft b
-- keep: Preserve the verified public productIntegratedTensorMap interface in ProductRepresentations from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For [groups G](hyp:G) and [L](hyp:L) and [a unitary representation of their product](hyp:R),
the [integrated tensor map](goal) is the unique map preserving complex linear combinations,
products and adjoints that sends elementary tensors to products of integrated factor operators. -/
noncomputable def productIntegratedTensorMap (R : GroupUnitaryRepresentation (G × L)) :=
  Classical.choose (productIntegratedTensorMap_exists G L R)

end Papers.PedersenFellMooreRanks
