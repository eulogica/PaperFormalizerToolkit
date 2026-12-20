module
public import Papers.PedersenFellMooreRanks.Helpers.InducedCore
public import Mathlib.RepresentationTheory.FiniteIndex

/-!
# Continuous and algebraic coinduction for open subgroups

The covariance condition makes every algebraically coinduced function continuous when the subgroup
is open and the inducing unitary representation is strongly continuous. This is the local bridge
needed to reuse algebraic finite-index Frobenius reciprocity.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open scoped ContRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G)

/-- For [a subgroup H of a topological group](hyp:H), the
[continuous inclusion homomorphism](goal) sends each subgroup element to the same group element. -/
def openSubgroupContinuousInclusion : H →ₜ* G :=
  { H.subtype with continuous_toFun := continuous_subtype_val }

/-- If [H is open](hyp:hOpen) and [a function transforms under left multiplication by H
according to the unitary representation σ](hyp:hf), then [the function is continuous](goal). -/
lemma continuous_of_open_subgroup_covariance (hOpen : IsOpen (H : Set G))
    (σ : GroupUnitaryRepresentation H) (f : G → σ.H)
    (hf : ∀ (h : H) (g : G), f (h.1 * g) = σ.op h (f g)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let S : Set G := (fun y : G ↦ y * x⁻¹) ⁻¹' (H : Set G)
  have hS : IsOpen S := hOpen.preimage (continuous_id.mul continuous_const)
  have hxS : x ∈ S := by simp [S]
  have hcont : ContinuousOn f S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous (fun y : S ↦ (⟨y.1 * x⁻¹, y.2⟩ : H)) :=
      (continuous_subtype_val.mul continuous_const).subtype_mk _
    convert (σ.stronglyContinuous (f x)).comp hmap using 1
    ext y
    simpa [mul_assoc] using (hf (⟨y.1 * x⁻¹, y.2⟩ : H) x)
  exact hcont.continuousAt (hS.mem_nhds hxS)

/-- For [a subgroup H](hyp:H) [that is open](hyp:hOpen) and
[a unitary representation σ of H](hyp:σ), the [linear identification between continuous and
algebraic coinduction](goal) keeps the underlying covariant function unchanged. -/
noncomputable def openSubgroupCoindLinearEquiv (hOpen : IsOpen (H : Set G))
    (σ : GroupUnitaryRepresentation H) :
    (unitaryToCont σ).coindV (openSubgroupContinuousInclusion H) ≃ₗ[ℂ]
      Representation.coindV H.subtype (unitaryToCont σ).toRepresentation where
  toFun f := ⟨f.1, f.2⟩
  invFun f := ⟨⟨f.1, continuous_of_open_subgroup_covariance H hOpen σ f.1 f.2⟩, f.2⟩
  left_inv f := by rfl
  right_inv f := by rfl
  map_add' f g := rfl
  map_smul' c f := rfl

/-- If [H is open](hyp:hOpen), then [identifying a continuously coinduced function with its
algebraic counterpart leaves its value at every group element unchanged](goal). -/
@[simp]
lemma openSubgroupCoindLinearEquiv_apply (hOpen : IsOpen (H : Set G))
    (σ : GroupUnitaryRepresentation H)
    (f : (unitaryToCont σ).coindV (openSubgroupContinuousInclusion H)) (g : G) :
    (openSubgroupCoindLinearEquiv H hOpen σ f).1 g = f.1 g := rfl

/-- For [a subgroup H](hyp:H) [that is open](hyp:hOpen) and
[a unitary representation σ of H](hyp:σ), the [equivalence of continuous and algebraic
coinduced representations](goal) identifies their covariant functions and respects right translation. -/
noncomputable def openSubgroupCoindEquiv (hOpen : IsOpen (H : Set G))
    (σ : GroupUnitaryRepresentation H) :
    ((unitaryToCont σ).coind (openSubgroupContinuousInclusion H)).toRepresentation.Equiv
      (Representation.coind H.subtype (unitaryToCont σ).toRepresentation) where
  __ := openSubgroupCoindLinearEquiv H hOpen σ
  isIntertwining' g := by ext f x; rfl


/-- For [a subgroup H](hyp:H) [that is open](hyp:hOpen),
[a unitary representation σ of H](hyp:σ), and [a unitary representation π of the full group](hyp:π),
the [linear map from continuous coinduction intertwiners to algebraic intertwiners](goal)
identifies the coinduced carriers and forgets continuity. -/
noncomputable def openSubgroupCoindHomToAlgebraic (hOpen : IsOpen (H : Set G))
    (σ : GroupUnitaryRepresentation H) (π : GroupUnitaryRepresentation G) :
    (((unitaryToCont σ).coind (openSubgroupContinuousInclusion H)) →ⁱL unitaryToCont π) →ₗ[ℂ]
      (Representation.coind H.subtype (unitaryToCont σ).toRepresentation).IntertwiningMap
        (unitaryToCont π).toRepresentation where
  toFun T := T.toIntertwiningMap.comp
    (openSubgroupCoindEquiv H hOpen σ).symm.toIntertwiningMap
  map_add' S T := by ext f; rfl
  map_smul' c T := by ext f; rfl

/-- If [H is open](hyp:hOpen), then [two continuous intertwiners from the coinduction of σ
to π are equal whenever their associated algebraic intertwiners are equal](goal). -/
lemma openSubgroupCoindHomToAlgebraic_injective (hOpen : IsOpen (H : Set G))
    (σ : GroupUnitaryRepresentation H) (π : GroupUnitaryRepresentation G) :
    Function.Injective (openSubgroupCoindHomToAlgebraic H hOpen σ π) := by
  intro S T hST
  apply ContIntertwiningMap.toIntertwiningMap_injective
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  have h := congrArg (fun R ↦ R (openSubgroupCoindEquiv H hOpen σ f)) hST
  simpa [openSubgroupCoindHomToAlgebraic, Representation.IntertwiningMap.comp_apply] using h

/-- For [a finite-index subgroup H](hyp:H), [a unitary representation σ of H](hyp:σ), and
[a unitary representation π of the full group](hyp:π), [Frobenius reciprocity](goal) linearly
identifies algebraic intertwiners from coinduced σ to π with intertwiners from σ to restricted π.
It [regards σ as an algebraic representation](step:1), [does the same for π](step:2), and
[combines induction–coinduction equivalence with the induction adjunction](step:3). -/
noncomputable def finiteIndexCoindHomEquiv [H.FiniteIndex]
    (σ : GroupUnitaryRepresentation H) (π : GroupUnitaryRepresentation G) :
    (Representation.coind H.subtype (unitaryToCont σ).toRepresentation).IntertwiningMap
        (unitaryToCont π).toRepresentation ≃ₗ[ℂ]
      (unitaryToCont σ).toRepresentation.IntertwiningMap
        ((unitaryToCont π).toRepresentation.comp H.subtype) := by
  classical
  let A : Rep.{u} ℂ H := Rep.of (unitaryToCont σ).toRepresentation
  let B : Rep.{u} ℂ G := Rep.of (unitaryToCont π).toRepresentation
  exact (Rep.homLinearEquiv (Rep.coind H.subtype A) B).symm |>.trans
    ((CategoryTheory.Linear.homCongr ℂ (Rep.indCoindIso A).symm
      (CategoryTheory.Iso.refl B)).trans
        ((Rep.indResHomEquiv H.subtype A B).trans
          (Rep.homLinearEquiv A (Rep.res H.subtype B))))

/-- For [a subgroup H](hyp:H), [a finite-dimensional unitary representation σ of H](hyp:σ), and
[a unitary representation π of the full group](hyp:π), the [linear conversion to continuous
restricted intertwiners](goal) equips each algebraic intertwiner from σ to restricted π with
its automatic continuity. -/
noncomputable def finiteDimensionalRestrictedHomToContinuous
    (σ : GroupUnitaryRepresentation H) (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ σ.H] :
    (unitaryToCont σ).toRepresentation.IntertwiningMap
        ((unitaryToCont π).toRepresentation.comp H.subtype) →ₗ[ℂ]
      (unitaryToCont σ →ⁱL (unitaryToCont π).restrict H.subtype) where
  toFun T :=
    { __ := T.toLinearMap.toContinuousLinearMap
      isIntertwining' h := by
        ext x
        exact LinearMap.congr_fun (T.isIntertwining' h) x }
  map_add' S T := by ext x; rfl
  map_smul' c T := by ext x; rfl

/-- For a finite-dimensional unitary representation σ of H, [two algebraic intertwiners from σ
to restricted π are equal whenever their continuous versions are equal](goal). -/
lemma finiteDimensionalRestrictedHomToContinuous_injective
    (σ : GroupUnitaryRepresentation H) (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ σ.H] :
    Function.Injective (finiteDimensionalRestrictedHomToContinuous H σ π) := by
  intro S T hST
  ext x
  exact congrArg (fun R ↦ R x) hST

/-- For [a finite-index subgroup H](hyp:H) [that is open](hyp:hOpen),
[a finite-dimensional unitary representation σ of H](hyp:σ), and
[a unitary representation π of the full group](hyp:π), the [linear map to restricted
intertwiners](goal) sends each continuous intertwiner from coinduced σ to π to a continuous
intertwiner from σ to restricted π by finite-index Frobenius reciprocity. -/
noncomputable def openFiniteIndexCoindHomToRestricted (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ σ.H] :
    (((unitaryToCont σ).coind (openSubgroupContinuousInclusion H)) →ⁱL unitaryToCont π) →ₗ[ℂ]
      (unitaryToCont σ →ⁱL (unitaryToCont π).restrict H.subtype) :=
  (finiteDimensionalRestrictedHomToContinuous H σ π).comp
    ((finiteIndexCoindHomEquiv H σ π).toLinearMap.comp
      (openSubgroupCoindHomToAlgebraic H hOpen σ π))

/-- If [the finite-index subgroup H is open](hyp:hOpen) and σ is finite-dimensional, then
[two continuous intertwiners from coinduced σ to π are equal whenever Frobenius reciprocity
sends them to the same continuous intertwiner from σ to restricted π](goal). -/
lemma openFiniteIndexCoindHomToRestricted_injective (hOpen : IsOpen (H : Set G))
    [H.FiniteIndex] (σ : GroupUnitaryRepresentation H) (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ σ.H] :
    Function.Injective (openFiniteIndexCoindHomToRestricted H hOpen σ π) :=
  (finiteDimensionalRestrictedHomToContinuous_injective H σ π).comp
    ((finiteIndexCoindHomEquiv H σ π).injective.comp
      (openSubgroupCoindHomToAlgebraic_injective H hOpen σ π))
/-- For [a finite-index subgroup P](hyp:P), [a complex representation s of P](hyp:s), and
[a complex representation t of the full group](hyp:t), [algebraic Frobenius reciprocity](goal)
linearly identifies intertwiners from coinduced s to t with intertwiners from s to restricted t.
It [packages s as a representation object](step:1), [packages t likewise](step:2), and
[uses induction–coinduction equivalence followed by the induction adjunction](step:3). -/
noncomputable def algebraicFiniteIndexCoindHomEquiv
    {G : Type u} [Group G] (P : Subgroup G) [P.FiniteIndex]
    {U V : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (s : Representation ℂ P U) (t : Representation ℂ G V) :
    (Representation.coind P.subtype s).IntertwiningMap t ≃ₗ[ℂ]
      s.IntertwiningMap (t.comp P.subtype) := by
  classical
  let A : Rep.{u} ℂ P := Rep.of s
  let D : Rep.{u} ℂ G := Rep.of t
  exact (Rep.homLinearEquiv (Rep.coind P.subtype A) D).symm |>.trans
    ((CategoryTheory.Linear.homCongr ℂ (Rep.indCoindIso A).symm
      (CategoryTheory.Iso.refl D)).trans
        ((Rep.indResHomEquiv P.subtype A D).trans
          (Rep.homLinearEquiv A (Rep.res P.subtype D))))


end Papers.PedersenFellMooreRanks
