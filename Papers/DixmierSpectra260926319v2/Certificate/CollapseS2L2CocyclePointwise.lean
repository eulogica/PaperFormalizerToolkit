module
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Schatten2SecondCountable
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveBorelProduct
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotientGroup

/-!
PF-033 checkpoint: this module records the inverse-shift/projective-conjugation formula from
Theorem 4.1, equation (4.5). It proves the pointwise function identity and composition laws and
contains a representative-safe AEEqFun constructor based on the Borel product action. The Lp
operator, its finite norm, and the unitary representation laws remain open obligations recorded in
the formalization map and proof ledger.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2CocyclePointwise

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotient
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotientGroup
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveBorelProduct
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveBorelAction
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Schatten2SecondCountable
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology
open Toolkit.Foundations.Operator.Schatten
open MeasureTheory
open Topology
open scoped MeasureTheory

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]
variable {Γ : Type v} [Group Γ]
variable {X : Type w} [MeasurableSpace X] [MulAction Γ X]

local instance strongTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance

/-- A Borel projective-unitary cocycle over a measurable, probability-preserving group action.
The Borel structure on the projective quotient is the one induced by the strong topology on
unitaries. -/
structure BorelProjectiveCocycle
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SecondCountableTopology H]
    {Γ : Type v} [Group Γ]
    {X : Type w} [MeasurableSpace X] [MulAction Γ X]
    (μ : Measure X) [IsProbabilityMeasure μ] where
  value : Γ → X → ProjectiveUnitary (H := H)
  measurable_value : ∀ g,
    @Measurable X (ProjectiveUnitary (H := H)) ‹MeasurableSpace X›
      (borel (ProjectiveUnitary (H := H))) (value g)
  measurePreserving : ∀ (g : Γ), MeasurePreserving (fun x : X => g • x) μ μ
  cocycle_mul : ∀ g h x,
    value (g * h) x = value g (h • x) * value h x
  normalized : ∀ x, value 1 x = 1

variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- The pointwise transform induced by a projective cocycle on ordinary S₂-valued functions.
Its argument is evaluated at the inverse translate, and the projective class acts by the verified
phase-independent conjugation isometry. -/
def inducedSchatten2Function (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ)
    (g : Γ) (f : X → Schatten2 H) (x : X) : Schatten2 H :=
  projectiveConjugationIsometryEquiv (hsData H)
    (c.value g (g⁻¹ • x)) (f (g⁻¹ • x))

/-- The identity group element acts as the identity on pointwise S₂-valued functions. -/
theorem inducedSchatten2Function_one
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ)
    (f : X → Schatten2 H) :
    inducedSchatten2Function c 1 f = f := by
  funext x
  change projectiveConjugationIsometryEquiv (hsData H)
    (c.value 1 (1⁻¹ • x)) (f (1⁻¹ • x)) = f x
  rw [inv_one, one_smul, c.normalized x]
  exact projectiveConjugationIsometryEquiv_one_apply (hsData H) (f x)

/-- The pointwise S₂ transforms obey the representation law whenever the supplied projective
field obeys the cocycle identity. This is an algebraic statement on ordinary functions, not yet a
statement about equivalence classes or L² operators. -/
theorem inducedSchatten2Function_mul
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ)
    (g h : Γ) (f : X → Schatten2 H) :
    inducedSchatten2Function c g (inducedSchatten2Function c h f) =
      inducedSchatten2Function c (g * h) f := by
  funext x
  let y : X := (g * h)⁻¹ • x
  have hy : h • y = g⁻¹ • x := by
    dsimp [y]
    simp [smul_smul]
  have hhy : h⁻¹ • (g⁻¹ • x) = y := by
    dsimp [y]
    simp [smul_smul]
  change projectiveConjugationIsometryEquiv (hsData H)
      (c.value g (g⁻¹ • x))
      (projectiveConjugationIsometryEquiv (hsData H)
        (c.value h (h⁻¹ • (g⁻¹ • x))) (f (h⁻¹ • (g⁻¹ • x)))) =
    projectiveConjugationIsometryEquiv (hsData H)
      (c.value (g * h) ((g * h)⁻¹ • x))
      (f ((g * h)⁻¹ • x))
  rw [hhy, ← hy]
  rw [← projectiveConjugationIsometryEquiv_mul_apply (hsData H)]
  change projectiveConjugationIsometryEquiv (hsData H)
      (c.value g (h • y) * c.value h y) (f y) =
    projectiveConjugationIsometryEquiv (hsData H) (c.value (g * h) y) (f y)
  rw [← c.cocycle_mul g h y]


local instance projectiveBorelMeasurableSpace : MeasurableSpace (ProjectiveUnitary (H := H)) :=
  borel (ProjectiveUnitary (H := H))
local instance projectiveBorelSpace : BorelSpace (ProjectiveUnitary (H := H)) := ⟨rfl⟩
local instance schatten2BorelMeasurableSpace : MeasurableSpace (Schatten2 H) := borel (Schatten2 H)
local instance schatten2BorelSpace : BorelSpace (Schatten2 H) := ⟨rfl⟩

/-- Compose an ordinary measurable projective field with an S₂-valued `AEEqFun`. The projective
field remains an ordinary Borel map; the construction lifts only over the S₂ equivalence class.
Thus no pseudo-metrizability assumption on the projective quotient is needed here. -/
def projectiveTwistAEEqFun {μ : Measure X}
    (q : X → ProjectiveUnitary (H := H)) (hq : Measurable q)
    (f : X →ₘ[μ] Schatten2 H) : X →ₘ[μ] Schatten2 H := by
  letI : SecondCountableTopology (Schatten2 H) := secondCountable_schatten2
  letI : MeasurableSpace (ProjectiveUnitary (H := H) × Schatten2 H) :=
    MeasurableSpace.prod (borel (ProjectiveUnitary (H := H))) (borel (Schatten2 H))
  have haction : @Measurable (ProjectiveUnitary (H := H) × Schatten2 H) (Schatten2 H)
      (MeasurableSpace.prod (borel (ProjectiveUnitary (H := H))) (borel (Schatten2 H)))
      (borel (Schatten2 H))
      (fun p => projectiveConjugationIsometryEquiv (hsData H) p.1 p.2) := by
    rw [borelProduct_eq_schatten2]
    exact measurable_projectiveConjugation_schatten2
  exact Quotient.liftOn' f
    (fun f' => AEEqFun.mk
      (fun x => projectiveConjugationIsometryEquiv (hsData H) (q x) (f'.1 x))
      ((haction.comp_aemeasurable (hq.aemeasurable.prodMk f'.2.aemeasurable)).aestronglyMeasurable))
    (fun _ _ h => AEEqFun.mk_eq_mk.2 <| h.mono fun x hx => by simp [hx])

/-- The inverse-shift cocycle field is measurable, since each group translate preserves the
measure and therefore is measurable. -/
theorem measurable_inducedProjectiveField
    {μ : Measure X} [IsProbabilityMeasure μ]
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) (g : Γ) :
    Measurable (fun x : X => c.value g (g⁻¹ • x)) := by
  exact (c.measurable_value g).comp (c.measurePreserving g⁻¹).measurable

/-- The projective cocycle defines a representative-independent `AEEqFun` transform by first
pulling back along the measure-preserving inverse action and then applying the measurable fiber
action. This is not yet the `Lp` construction. -/
def inducedSchatten2AEEqFun {μ : Measure X} [IsProbabilityMeasure μ]
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) (g : Γ)
    (f : X →ₘ[μ] Schatten2 H) : X →ₘ[μ] Schatten2 H :=
  projectiveTwistAEEqFun (fun x => c.value g (g⁻¹ • x))
    (measurable_inducedProjectiveField c g)
    (f.compMeasurePreserving (fun x => g⁻¹ • x) (c.measurePreserving g⁻¹))

/-- Coercion of the representative-safe projective twist agrees almost everywhere with its
pointwise formula. -/
theorem coeFn_projectiveTwistAEEqFun {μ : Measure X}
    (q : X → ProjectiveUnitary (H := H)) (hq : Measurable q)
    (f : X →ₘ[μ] Schatten2 H) :
    projectiveTwistAEEqFun q hq f =ᵐ[μ]
      fun x => projectiveConjugationIsometryEquiv (hsData H) (q x) (f x) := by
  refine Quotient.inductionOn' f ?_
  intro f'
  letI : SecondCountableTopology (Schatten2 H) := secondCountable_schatten2
  letI : MeasurableSpace (ProjectiveUnitary (H := H) × Schatten2 H) :=
    MeasurableSpace.prod (borel (ProjectiveUnitary (H := H))) (borel (Schatten2 H))
  have haction : @Measurable (ProjectiveUnitary (H := H) × Schatten2 H) (Schatten2 H)
      (MeasurableSpace.prod (borel (ProjectiveUnitary (H := H))) (borel (Schatten2 H)))
      (borel (Schatten2 H))
      (fun p => projectiveConjugationIsometryEquiv (hsData H) p.1 p.2) := by
    rw [borelProduct_eq_schatten2]
    exact measurable_projectiveConjugation_schatten2
  let g : X → Schatten2 H :=
    fun x => projectiveConjugationIsometryEquiv (hsData H) (q x) (f'.1 x)
  have hg : AEStronglyMeasurable g μ :=
    (haction.comp_aemeasurable (hq.aemeasurable.prodMk f'.2.aemeasurable)).aestronglyMeasurable
  have htwist : projectiveTwistAEEqFun q hq (Quotient.mk'' f') = AEEqFun.mk g hg := by
    simp [projectiveTwistAEEqFun, g]
  rw [htwist]
  filter_upwards [AEEqFun.coeFn_mk g hg, AEEqFun.coeFn_mk f'.1 f'.2] with x hleft hright
  calc
    (AEEqFun.mk g hg : X →ₘ[μ] Schatten2 H) x = g x := hleft
    _ = projectiveConjugationIsometryEquiv (hsData H) (q x) (f'.1 x) := rfl
    _ = projectiveConjugationIsometryEquiv (hsData H) (q x) ((AEEqFun.mk f'.1 f'.2 : X →ₘ[μ] Schatten2 H) x) :=
      congrArg (projectiveConjugationIsometryEquiv (hsData H) (q x)) hright.symm
end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2CocyclePointwise

end











