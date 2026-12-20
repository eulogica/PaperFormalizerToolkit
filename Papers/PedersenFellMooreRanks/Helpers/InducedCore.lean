module
public import Papers.PedersenFellMooreRanks.Helpers.Semidirect
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.RepresentationTheory.Continuous.Basic

/-!
# Finite-index unitary induction and little-group multiplicity
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open scoped InnerProductSpace
open Set

variable {G : Type u} [Group G] [TopologicalSpace G]
/-- For [a strongly continuous unitary representation](hyp:π), the [operator homomorphism](goal)
sends each group element to its representing bounded linear operator. -/
def unitaryMonoidHom (π : StronglyContinuousUnitaryRepresentation.{u, u} G) :
    G →* (π.H →L[ℂ] π.H) where
  toFun := π.op
  map_one' := π.map_one
  map_mul' := π.map_mul
/-- For [a strongly continuous unitary representation](hyp:π), the [associated continuous
representation](goal) uses the same Hilbert space and group operators. -/
def unitaryToCont (π : StronglyContinuousUnitaryRepresentation.{u, u} G) :
    ContRepresentation ℂ G π.H := ⟨unitaryMonoidHom π⟩

/-- Given [a unitary representation of the target group](hyp:π) and [a group homomorphism
from another group](hyp:f) that [is continuous](hyp:hf), the [restricted unitary
representation](goal) acts by applying that homomorphism before the original representation. -/
def restrictUnitary {H : Type u} [Group H] [TopologicalSpace H]
    (π : StronglyContinuousUnitaryRepresentation.{u, u} G) (f : H →* G) (hf : Continuous f) :
    StronglyContinuousUnitaryRepresentation.{u, u} H where
  H := π.H
  op := (unitaryMonoidHom π).comp f
  map_one := ((unitaryMonoidHom π).comp f).map_one
  map_mul := ((unitaryMonoidHom π).comp f).map_mul
  isUnitary := fun h ↦ π.isUnitary (f h)
  stronglyContinuous := fun ξ ↦ (π.stronglyContinuous ξ).comp hf

/-- [There is a complex linear subspace of bounded operators between the two representation
spaces consisting exactly of operators that commute with their group actions](goal). -/
lemma intertwinerSpace_exists (π σ : StronglyContinuousUnitaryRepresentation.{u, u} G) :
    ∃ E : Submodule ℂ (π.H →L[ℂ] σ.H), ∀ T, T ∈ E ↔
      ∀ g ξ, T (π.op g ξ) = σ.op g (T ξ) := by
  refine ⟨{
    carrier := {T | ∀ g ξ, T (π.op g ξ) = σ.op g (T ξ)}
    zero_mem' := ?_
    add_mem' := ?_
    smul_mem' := ?_}, fun T => Iff.rfl⟩
  · intro T S hT hS g ξ
    change T (π.op g ξ) + S (π.op g ξ) = σ.op g (T ξ + S ξ)
    rw [map_add, hT g ξ, hS g ξ]
  · intro g ξ
    simp
  · intro c T hT g ξ
    change c • T (π.op g ξ) = σ.op g (c • T ξ)
    rw [map_smul, hT g ξ]
/-- For [a source representation](hyp:π) and [a target representation](hyp:σ), the
[intertwiner space](goal) consists of bounded linear maps commuting with their group actions. -/
noncomputable def intertwinerSpace (π σ : StronglyContinuousUnitaryRepresentation.{u, u} G) :=
  Classical.choose (intertwinerSpace_exists π σ)
/-- For [a complex vector space](hyp:E), its [extended dimension](goal) is
[its ordinary dimension when finite-dimensional](step:1), and [infinity otherwise](step:2). -/
noncomputable def linearDimension (E : Type*) [AddCommGroup E] [Module ℂ E] : ℕ∞ := by
  classical
  exact if FiniteDimensional ℂ E then (Module.finrank ℂ E : ℕ∞) else ⊤
/-- For [a source unitary representation](hyp:π) and [a target unitary representation](hyp:σ),
their [unitary multiplicity](goal) is the complex dimension of the intertwiner space,
with infinity allowed. -/
noncomputable def unitaryMultiplicity (π σ : StronglyContinuousUnitaryRepresentation.{u, u} G)
  : ℕ∞ :=
  linearDimension (intertwinerSpace π σ)

-- @env: S4
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)
  (x : SemidirectCharacters B F φ) (H : Subgroup F)
  (σ : GroupUnitaryRepresentation H) -- @realizes \sigma(unitary representation of H)

/-- [There is a closed complex linear subspace of square-summable representation-valued
functions on the finite group, consisting exactly of functions whose value at a product
with a subgroup element is obtained by applying that element's inverse operator](goal). -/
lemma inducedCovariantSpace_exists :
    ∃ E : Submodule ℂ (lp (fun _ : F ↦ σ.H) 2), IsClosed (E : Set (lp (fun _ : F ↦ σ.H) 2)) ∧
      ∀ ξ, ξ ∈ E ↔ ∀ (a : F) (h : H), ξ (a * h.1) = σ.op h⁻¹ (ξ a) := by
  let E : Submodule ℂ (lp (fun _ : F ↦ σ.H) 2) := {
    carrier := {ξ | ∀ (a : F) (h : H), ξ (a * h.1) = σ.op h⁻¹ (ξ a)}
    zero_mem' := by simp
    add_mem' := by
      intro ξ η hξ hη a h
      simpa only [lp.coeFn_add, Pi.add_apply, map_add] using
        congrArg₂ (· + ·) (hξ a h) (hη a h)
    smul_mem' := by
      intro c ξ hξ a h
      simpa only [lp.coeFn_smul, Pi.smul_apply, map_smul] using
        congrArg (c • ·) (hξ a h) }
  refine ⟨E, ?_, fun ξ ↦ Iff.rfl⟩
  have hset : (E : Set (lp (fun _ : F ↦ σ.H) 2)) =
      ⋂ (a : F) (h : H), {ξ | ξ (a * h.1) = σ.op h⁻¹ (ξ a)} := by
    ext ξ
    simp [E]
  rw [hset]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun h ↦ isClosed_eq
    (lp.evalCLM ℂ (fun _ : F ↦ σ.H) 2 (a * h.1)).continuous
    ((σ.op h⁻¹).continuous.comp (lp.evalCLM ℂ (fun _ : F ↦ σ.H) 2 a).continuous)
/-- For [a finite group](hyp:F), [a subgroup](hyp:H), and [a unitary representation of that
subgroup](hyp:σ), the [covariant function space](goal) consists of square-summable functions
whose right translation by a subgroup element applies its inverse representation operator. -/
noncomputable def inducedCovariantSpace := Classical.choose (inducedCovariantSpace_exists F H σ)
/-- For [a finite group](hyp:F), [a subgroup](hyp:H), and [its unitary representation](hyp:σ),
the [covariant function space is closed](goal) in the ambient square-summable function space. -/
instance inducedCovariantSpace_closed : IsClosed (inducedCovariantSpace F H σ : Set (lp (fun _
  : F ↦ σ.H) 2)) :=
  (Classical.choose_spec (inducedCovariantSpace_exists F H σ)).1
/-- For [a finite group](hyp:F), [a subgroup](hyp:H), and [its unitary representation](hyp:σ),
the [covariant function space is complete](goal) in its inherited norm. -/
noncomputable instance inducedCovariantSpace_complete : CompleteSpace (inducedCovariantSpace F
  H σ) :=
  (inducedCovariantSpace_closed F H σ).completeSpace_coe

/-- [A square-summable function belongs to the covariant space exactly when its value at
each product with a subgroup element equals the inverse subgroup operator applied to its
value at the original point](goal). -/
lemma mem_inducedCovariantSpace_iff (ξ : lp (fun _ : F ↦ σ.H) 2) :
    ξ ∈ inducedCovariantSpace F H σ ↔
      ∀ (a : F) (h : H), ξ (a * h.1) = σ.op h⁻¹ (ξ a) :=
  (Classical.choose_spec (inducedCovariantSpace_exists F H σ)).2 ξ

private lemma character_stabilizer_invariant
    (hH : H ≤ semidirectStabilizer B F φ x) (h : H) (z : B) :
    x (φ.1 h.1⁻¹ z) = x z := by
  have hfix : h.1 • x = x := hH h.2
  have heval := congrArg (fun y : SemidirectCharacters B F φ ↦ y z) hfix
  change (dualAction B F φ h.1 x) z = x z at heval
  rw [show (dualAction B F φ h.1 x) z = x (φ.1 h.1⁻¹ z) from
    Classical.choose_spec (dualAction_exists B F φ) h.1 x z] at heval
  exact heval

/-- The little-group formula preserves the actual covariant Hilbert carrier. -/
private noncomputable def littleGroupTranslate
    (hH : H ≤ semidirectStabilizer B F φ x) (g : SemidirectGroup B F φ) :
    inducedCovariantSpace F H σ →ₗ[ℂ] inducedCovariantSpace F H σ where
  toFun ξ :=
    ⟨⟨fun a ↦ (x (φ.1 a⁻¹ g.left) : ℂ) • ξ.1 (g.right⁻¹ * a), Memℓp.all _⟩,
      (mem_inducedCovariantSpace_iff F H σ _).mpr (by
        intro a h
        have hphase : x (φ.1 (a * h.1)⁻¹ g.left) = x (φ.1 a⁻¹ g.left) := by
          rw [mul_inv_rev, map_mul]
          exact character_stabilizer_invariant B F φ x H hH h (φ.1 a⁻¹ g.left)
        have hξ := (mem_inducedCovariantSpace_iff F H σ ξ.1).mp ξ.2
          (g.right⁻¹ * a) h
        change (x (φ.1 (a * h.1)⁻¹ g.left) : ℂ) • ξ.1 (g.right⁻¹ * (a * h.1)) =
          σ.op h⁻¹ ((x (φ.1 a⁻¹ g.left) : ℂ) • ξ.1 (g.right⁻¹ * a))
        rw [hphase, ← mul_assoc, hξ, map_smul])⟩
  map_add' ξ η := by
    apply Subtype.ext
    ext a
    change (x (φ.1 a⁻¹ g.left) : ℂ) •
      (ξ.1 (g.right⁻¹ * a) + η.1 (g.right⁻¹ * a)) =
      (x (φ.1 a⁻¹ g.left) : ℂ) • ξ.1 (g.right⁻¹ * a) +
        (x (φ.1 a⁻¹ g.left) : ℂ) • η.1 (g.right⁻¹ * a)
    exact smul_add _ _ _
  map_smul' c ξ := by
    apply Subtype.ext
    ext a
    change (x (φ.1 a⁻¹ g.left) : ℂ) • (c • ξ.1 (g.right⁻¹ * a)) =
      c • ((x (φ.1 a⁻¹ g.left) : ℂ) • ξ.1 (g.right⁻¹ * a))
    exact smul_comm _ _ _

private lemma littleGroupTranslate_apply
    (hH : H ≤ semidirectStabilizer B F φ x) (g : SemidirectGroup B F φ)
    (ξ : inducedCovariantSpace F H σ) (a : F) :
    (littleGroupTranslate B F φ x H σ hH g ξ).1 a =
      (x (φ.1 a⁻¹ g.left) : ℂ) • ξ.1 (g.right⁻¹ * a) := rfl
private lemma littleGroupTranslate_one (hH : H ≤ semidirectStabilizer B F φ x) :
    littleGroupTranslate B F φ x H σ hH 1 = LinearMap.id := by
  apply LinearMap.ext
  intro ξ
  apply Subtype.ext
  ext a
  let χ : PontryaginDual B := x
  change (χ (φ.1 a⁻¹ (1 : B)) : ℂ) • ξ.1 ((1 : F)⁻¹ * a) = ξ.1 a
  simp

private lemma littleGroupTranslate_mul (hH : H ≤ semidirectStabilizer B F φ x)
    (g h : SemidirectGroup B F φ) :
    littleGroupTranslate B F φ x H σ hH (g * h) =
      littleGroupTranslate B F φ x H σ hH g * littleGroupTranslate B F φ x H σ hH h := by
  apply LinearMap.ext
  intro ξ
  apply Subtype.ext
  ext a
  change (x (φ.1 a⁻¹ (g * h).left) : ℂ) • ξ.1 ((g * h).right⁻¹ * a) =
    (x (φ.1 a⁻¹ g.left) : ℂ) •
      ((x (φ.1 (g.right⁻¹ * a)⁻¹ h.left) : ℂ) • ξ.1 (h.right⁻¹ * (g.right⁻¹ * a)))
  have hphase : x (φ.1 a⁻¹ (g * h).left) =
      x (φ.1 a⁻¹ g.left) * x (φ.1 (g.right⁻¹ * a)⁻¹ h.left) := by
    let χ : PontryaginDual B := x
    change χ (φ.1 a⁻¹ (g.left * φ.1 g.right h.left)) =
      χ (φ.1 a⁻¹ g.left) * χ (φ.1 (g.right⁻¹ * a)⁻¹ h.left)
    rw [map_mul, map_mul]
    congr 2
    simp only [mul_inv_rev, inv_inv, map_mul]
    rfl
  rw [hphase, Circle.coe_mul, mul_smul]
  have harg : (g * h).right⁻¹ * a = h.right⁻¹ * (g.right⁻¹ * a) := by
    change (g.right * h.right)⁻¹ * a = _
    simp only [mul_inv_rev, mul_assoc]
  rw [harg]
private lemma littleGroupTranslate_inner (hH : H ≤ semidirectStabilizer B F φ x)
    (g : SemidirectGroup B F φ) (ξ η : inducedCovariantSpace F H σ) :
    inner ℂ (littleGroupTranslate B F φ x H σ hH g ξ)
      (littleGroupTranslate B F φ x H σ hH g η) = inner ℂ ξ η := by
  classical
  letI := Fintype.ofFinite F
  change inner ℂ (littleGroupTranslate B F φ x H σ hH g ξ).1
    (littleGroupTranslate B F φ x H σ hH g η).1 = inner ℂ ξ.1 η.1
  simp only [lp.inner_eq_tsum, tsum_fintype]
  calc
    _ = ∑ a : F, inner ℂ (ξ.1 (g.right⁻¹ * a)) (η.1 (g.right⁻¹ * a)) := by
      apply Finset.sum_congr rfl
      intro a _
      change inner ℂ ((x (φ.1 a⁻¹ g.left) : ℂ) • ξ.1 (g.right⁻¹ * a))
        ((x (φ.1 a⁻¹ g.left) : ℂ) • η.1 (g.right⁻¹ * a)) = _
      have hz : star (x (φ.1 a⁻¹ g.left) : ℂ) * (x (φ.1 a⁻¹ g.left) : ℂ) = 1 := by
        let z : Circle := x (φ.1 a⁻¹ g.left)
        change (starRingEnd ℂ) (z : ℂ) * (z : ℂ) = 1
        rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
      rw [inner_smul_left, inner_smul_right, ← mul_assoc]
      change (star (x (φ.1 a⁻¹ g.left) : ℂ) * (x (φ.1 a⁻¹ g.left) : ℂ)) *
        inner ℂ (ξ.1 (g.right⁻¹ * a)) (η.1 (g.right⁻¹ * a)) = _
      rw [hz, one_mul]
    _ = ∑ a : F, inner ℂ (ξ.1 a) (η.1 a) :=
      Equiv.sum_comp (Equiv.mulLeft g.right⁻¹) (fun a ↦ inner ℂ (ξ.1 a) (η.1 a))

private noncomputable def littleGroupTranslateCLM
    (hH : H ≤ semidirectStabilizer B F φ x) (g : SemidirectGroup B F φ) :
    inducedCovariantSpace F H σ →L[ℂ] inducedCovariantSpace F H σ :=
  ((littleGroupTranslate B F φ x H σ hH g).isometryOfInner
    (littleGroupTranslate_inner B F φ x H σ hH g)).toContinuousLinearMap
private lemma continuous_lp_of_finite_coordinates {Y : Type*} [TopologicalSpace Y]
    (f : Y → lp (fun _ : F ↦ σ.H) 2) (hf : ∀ a : F, Continuous (fun y ↦ f y a)) :
    Continuous f := by
  classical
  letI := Fintype.ofFinite F
  have hsum : f = fun y ↦ ∑ a : F, lp.single 2 a (f y a) := by
    funext y
    symm
    simpa only [tsum_fintype] using (lp.hasSum_single (by norm_num) (f y)).tsum_eq
  rw [hsum]
  exact continuous_finsetSum Finset.univ fun a _ ↦
    (lp.singleContinuousLinearMap ℂ (fun _ : F ↦ σ.H) 2 a).continuous.comp (hf a)

private lemma littleGroupTranslateCLM_stronglyContinuous
    (hH : H ≤ semidirectStabilizer B F φ x) (ξ : inducedCovariantSpace F H σ) :
    Continuous (fun g : SemidirectGroup B F φ ↦ littleGroupTranslateCLM B F φ x H σ hH g ξ) := by
  have hcoords : Continuous (fun g : SemidirectGroup B F φ ↦ (g.left, g.right)) :=
    continuous_induced_dom
  have hleft := continuous_fst.comp hcoords
  have hright := continuous_snd.comp hcoords
  have hχ : Continuous (fun z : B ↦ (x z : ℂ)) :=
    continuous_subtype_val.comp (show PontryaginDual B from x).continuous
  apply continuous_induced_rng.mpr
  apply continuous_lp_of_finite_coordinates F H σ
  intro a
  change Continuous (fun g : SemidirectGroup B F φ ↦
    (x (φ.1 a⁻¹ g.left) : ℂ) • ξ.1 (g.right⁻¹ * a))
  exact (hχ.comp ((φ.2 a⁻¹).comp hleft)).smul
    ((continuous_of_discreteTopology : Continuous (fun f : F ↦ ξ.1 (f⁻¹ * a))).comp hright)
/-- If [the subgroup fixes the character](hyp:hH), [there is a unitary, strongly continuous
operator homomorphism on the covariant space whose value at a group element translates the
function by the inverse finite-group component and multiplies each coordinate by the
character evaluated on the abelian component transformed by the inverse coordinate](goal). -/
lemma littleGroupAction_exists (hH : H ≤ semidirectStabilizer B F φ x) :
    ∃ R : SemidirectGroup B F φ →*
      (inducedCovariantSpace F H σ →L[ℂ] inducedCovariantSpace F H σ),
    (∀ g, star (R g) * R g = 1 ∧ R g * star (R g) = 1) ∧
    (∀ ξ, Continuous (fun g ↦ R g ξ)) ∧
    ∀ g ξ a, (R g ξ).1 a =
      (x (φ.1 a⁻¹ g.left) : ℂ) • ξ.1 (g.right⁻¹ * a) := by
  let R : SemidirectGroup B F φ →*
      (inducedCovariantSpace F H σ →L[ℂ] inducedCovariantSpace F H σ) := {
    toFun := littleGroupTranslateCLM B F φ x H σ hH
    map_one' := by
      apply ContinuousLinearMap.ext
      intro ξ
      exact LinearMap.congr_fun (littleGroupTranslate_one B F φ x H σ hH) ξ
    map_mul' g h := by
      apply ContinuousLinearMap.ext
      intro ξ
      exact LinearMap.congr_fun (littleGroupTranslate_mul B F φ x H σ hH g h) ξ }
  have hleft (g : SemidirectGroup B F φ) : star (R g) * R g = 1 := by
    have hnorm : ∀ ξ, ‖R g ξ‖ = ‖ξ‖ :=
      ((littleGroupTranslate B F φ x H σ hH g).isometryOfInner
        (littleGroupTranslate_inner B F φ x H σ hH g)).norm_map
    change (R g).adjoint ∘L R g = 1
    exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (R g)).mp hnorm
  refine ⟨R, ?_, ?_, ?_⟩
  · intro g
    refine ⟨hleft g, ?_⟩
    have hinv : R g * R g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hstar : star (R g) = R g⁻¹ := by
      calc
        star (R g) = star (R g) * 1 := (mul_one _).symm
        _ = star (R g) * (R g * R g⁻¹) := by rw [hinv]
        _ = (star (R g) * R g) * R g⁻¹ := (mul_assoc _ _ _).symm
        _ = R g⁻¹ := by rw [hleft, one_mul]
    rw [hstar]
    exact hinv
  · intro ξ
    exact littleGroupTranslateCLM_stronglyContinuous B F φ x H σ hH ξ
  · intro g ξ a
    rfl

-- @node: def:induced-representation
/-- For [an abelian topological group](hyp:B), [a finite acting group](hyp:F),
[a continuous action](hyp:φ), [a character of the abelian group](hyp:x),
[a subgroup of the acting group](hyp:H), and [its unitary representation](hyp:σ), assuming
[the subgroup fixes the character](hyp:hH), the [little-group induced representation](goal)
acts on covariant functions by translation and character multiplication. -/
noncomputable def littleGroupInduction (hH : H ≤ semidirectStabilizer B F φ x) :
    GroupUnitaryRepresentation (SemidirectGroup B F φ) where
  H := inducedCovariantSpace F H σ
  op := fun g ↦ Classical.choose (littleGroupAction_exists B F φ x H σ hH) g
  map_one := (Classical.choose (littleGroupAction_exists B F φ x H σ hH)).map_one
  map_mul := (Classical.choose (littleGroupAction_exists B F φ x H σ hH)).map_mul
  isUnitary := (Classical.choose_spec (littleGroupAction_exists B F φ x H σ hH)).1
  stronglyContinuous := (Classical.choose_spec (littleGroupAction_exists B F φ x H σ hH)).2.1
  -- @realizes \pi_{x,\sigma}(actual covariant Hilbert induction)

namespace Assumptions
-- @node: ass:decomposition-objects
/-- For [an abelian group](hyp:B), [a finite acting group](hyp:F), [a continuous action](hyp:φ),
[a character](hyp:x), [a subgroup](hyp:H), and [its unitary representation](hyp:σ), the
[decomposition assumptions](goal) require that [the subgroup fixes the character](step:1)
and [the subgroup representation is irreducible](step:2). -/
def decomposition_objects : Prop := H ≤ semidirectStabilizer B F φ x ∧ σ.IsIrreducible
end Assumptions


end Papers.PedersenFellMooreRanks

