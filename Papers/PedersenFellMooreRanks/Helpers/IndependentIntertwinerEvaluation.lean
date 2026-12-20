module
public import Papers.PedersenFellMooreRanks.Helpers.UnitarySchur
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Tactic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Independent intertwiners give an injective copy-family evaluation

A nonzero kernel in a finite sum of simple modules contains a simple submodule.
A nonzero coordinate projection identifies it with the source, and Schur makes
its other coordinates scalar. Linear independence of the intertwiners then
contradicts that kernel. The continuous unitary adapter uses the actual algebraic Hom bridge.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks

variable {R E F ι : Type*} [Ring R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F] [Fintype ι]

/-- For [a ring of scalars](hyp:R), [a source module](hyp:E), [a target module](hyp:F),
[a finite index set](hyp:ι), and [a family of linear maps from the source to the
target](hyp:T), the [family evaluation map](goal) sends a tuple of source vectors to the
sum of their images under the corresponding maps. -/
noncomputable def familyEvaluation (T : ι → E →ₗ[R] F) : (ι → E) →ₗ[R] F :=
  ∑ i, (T i).comp (LinearMap.proj i)

/-- [Evaluating a finite family of linear maps on a tuple gives the sum of each map
applied to the corresponding coordinate](goal). -/
lemma familyEvaluation_apply (T : ι → E →ₗ[R] F) (v : ι → E) :
    familyEvaluation T v = ∑ i, T i (v i) := by
  simp [familyEvaluation]

variable [Algebra ℂ R] [Module ℂ E] [IsScalarTower ℂ R E]
  [Module ℂ F] [IsScalarTower ℂ R F] [IsSimpleModule R E]

/-- For a simple complex module, if [every module endomorphism is a complex scalar
multiple of the identity](hyp:hscalar) and [a finite family of module maps is linearly
independent over the complex numbers](hyp:hT), then [summing their values on separate source
coordinates defines an injective map](goal). -/
lemma familyEvaluation_injective
    (hscalar : ∀ a : E →ₗ[R] E, ∃ c : ℂ, a = c • LinearMap.id)
    (T : ι → E →ₗ[R] F) (hT : LinearIndependent ℂ T) :
    Function.Injective (familyEvaluation T) := by
  classical
  let U := familyEvaluation T
  by_contra hU
  have hker : LinearMap.ker U ≠ ⊥ := by
    intro h
    exact hU (LinearMap.ker_eq_bot.mp h)
  obtain ⟨S, hSker, hSsimple⟩ :=
    (IsSemisimpleModule.eq_bot_or_exists_simple_le (LinearMap.ker U)).resolve_left hker
  let : IsSimpleModule R S := hSsimple
  let : Nontrivial S := IsSimpleModule.nontrivial R S
  let : Nontrivial E := IsSimpleModule.nontrivial R E
  obtain ⟨v, hv⟩ := exists_ne (0 : S)
  have hcoord : ∃ j, (v : ι → E) j ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    apply Subtype.ext
    funext j
    exact h j
  obtain ⟨j, hj⟩ := hcoord
  let p : S →ₗ[R] E := (LinearMap.proj j).comp S.subtype
  have hp : p ≠ 0 := by
    intro h
    exact hj (LinearMap.congr_fun h v)
  let e : S ≃ₗ[R] E := LinearEquiv.ofBijective p
    ((LinearMap.bijective_or_eq_zero p).resolve_right hp)
  let V : E →ₗ[R] (ι → E) := S.subtype.comp e.symm.toLinearMap
  choose c hc using fun i ↦ hscalar ((LinearMap.proj i).comp V)
  have hV (i : ι) (x : E) : V x i = c i • x :=
    LinearMap.congr_fun (hc i) x
  have hsum : ∑ i, c i • T i = 0 := by
    apply LinearMap.ext
    intro x
    have hzero : U (V x) = 0 := hSker (e.symm x).property
    rw [familyEvaluation_apply] at hzero
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, hV,
      LinearMap.map_smul_of_tower, LinearMap.zero_apply] using hzero
  have hc0 : ∀ i, c i = 0 := (Fintype.linearIndependent_iff.mp hT) c hsum
  have hV0 : V = 0 := by
    apply LinearMap.ext
    intro x
    funext i
    simp only [hV, hc0, zero_smul, LinearMap.zero_apply, Pi.zero_apply]
  have hinj : Function.Injective V := S.subtype_injective.comp e.symm.injective
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact hx (hinj (by rw [hV0]; rfl))

/-- For a finite-dimensional simple complex module, if [a finite family of module maps is
linearly independent over the complex numbers](hyp:hT), then [the map that sums their
values on separate source coordinates is injective](goal). -/
lemma familyEvaluation_injective_of_finiteDimensional [FiniteDimensional ℂ E]
    (T : ι → E →ₗ[R] F) (hT : LinearIndependent ℂ T) :
    Function.Injective (familyEvaluation T) := by
  apply familyEvaluation_injective (T := T) _ hT
  intro a
  obtain ⟨c, hc⟩ :=
    (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ).surjective a
  exact ⟨c, hc.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a finite-dimensional irreducible complex representation and any target
representation, if [a finite family of intertwining maps is linearly independent over
the complex numbers](hyp:hT), then [summing their values on separate source vectors defines
an injective map](goal). -/
lemma representation_familyEvaluation_injective
    {G V W : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) [ρ.IsIrreducible]
    (T : ι → ρ.IntertwiningMap σ) (hT : LinearIndependent ℂ T) :
    Function.Injective (fun v : ι → V ↦ ∑ i, T i (v i)) := by
  let e := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ
  have hT' : LinearIndependent ℂ (fun i ↦ e (T i)) :=
    hT.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have h := familyEvaluation_injective_of_finiteDimensional (fun i ↦ e (T i)) hT'
  intro v w hvw
  apply h
  rw [familyEvaluation_apply, familyEvaluation_apply]
  exact hvw

end Papers.PedersenFellMooreRanks


namespace Papers.PedersenFellMooreRanks
/-- If [the finite-dimensional source unitary representation is irreducible](hyp:hπ) and
[a finite family of continuous intertwining maps to another unitary representation is
linearly independent over the complex numbers](hyp:hT), then [summing their values on
separate source vectors defines an injective map](goal). -/
lemma unitary_familyEvaluation_injective
    {G ι : Type*} [Group G] [TopologicalSpace G] [Fintype ι]
    (π σ : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H]
    (hπ : π.IsIrreducible)
    (T : ι → intertwinerSpace π σ) (hT : LinearIndependent ℂ T) :
    Function.Injective (fun v : ι → π.H ↦ ∑ i, (T i).1 (v i)) := by
  let : (unitaryToCont π).toRepresentation.IsIrreducible :=
    toAlgebraicRepresentation_isIrreducible π hπ
  let e := intertwinerSpaceAlgebraicEquiv π σ
  have hT' : LinearIndependent ℂ (fun i ↦ e (T i)) :=
    hT.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  exact representation_familyEvaluation_injective (unitaryToCont π).toRepresentation
    (unitaryToCont σ).toRepresentation (fun i ↦ e (T i)) hT'
end Papers.PedersenFellMooreRanks

