module
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2Representation

/-!
PF-035 draft: descend the pointwise projective-conjugation action to AEEqFun and L²,
prove it is a complex-linear isometry, and obtain the unitary representation law. These
results are conditional on the supplied Borel projective cocycle.
-/

@[expose] public section

noncomputable section

universe u v w

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2LinearAction

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2CocyclePointwise
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2Representation
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotient
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotientGroup
open Toolkit.Foundations.Operator.Schatten
open MeasureTheory
open Topology
open scoped MeasureTheory ENNReal

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]
variable {Γ : Type v} [Group Γ]
variable {X : Type w} [MeasurableSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

local instance : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  CollapseS2L2CocyclePointwise.strongTopology
local instance : MeasurableSpace (ProjectiveUnitary (H := H)) :=
  CollapseS2L2CocyclePointwise.projectiveBorelMeasurableSpace
local instance : BorelSpace (ProjectiveUnitary (H := H)) :=
  CollapseS2L2CocyclePointwise.projectiveBorelSpace

/-- The projective cocycle action is complex-linear on almost-everywhere equivalence classes. -/
theorem inducedSchatten2AEEqFun_add
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) (g : Γ)
    (f₁ f₂ : X →ₘ[μ] Schatten2 H) :
    inducedSchatten2AEEqFun c g (f₁ + f₂) =
      inducedSchatten2AEEqFun c g f₁ + inducedSchatten2AEEqFun c g f₂ := by
  apply AEEqFun.ext
  have haddShift := (AEEqFun.coeFn_add f₁ f₂).comp_tendsto
    (c.measurePreserving g⁻¹).quasiMeasurePreserving.tendsto_ae
  have haddOutput := AEEqFun.coeFn_add
    (inducedSchatten2AEEqFun c g f₁) (inducedSchatten2AEEqFun c g f₂)
  filter_upwards [
    coeFn_inducedSchatten2AEEqFun c g (f₁ + f₂),
    coeFn_inducedSchatten2AEEqFun c g f₁,
    coeFn_inducedSchatten2AEEqFun c g f₂,
    haddShift, haddOutput] with x hsum h₁ h₂ hadd hout
  rw [hsum, hout, Pi.add_apply, h₁, h₂]
  change projectiveConjugationIsometryEquiv (hsData H) (c.value g (g⁻¹ • x))
      ((f₁ + f₂) (g⁻¹ • x)) =
    projectiveConjugationIsometryEquiv (hsData H) (c.value g (g⁻¹ • x)) (f₁ (g⁻¹ • x)) +
      projectiveConjugationIsometryEquiv (hsData H) (c.value g (g⁻¹ • x)) (f₂ (g⁻¹ • x))
  rw [Function.comp_apply] at hadd
  rw [hadd]
  exact (projectiveConjugationIsometryEquiv (hsData H)
    (c.value g (g⁻¹ • x))).map_add _ _

/-- The projective cocycle action respects complex scalar multiplication on AEEqFun. -/
theorem inducedSchatten2AEEqFun_smul
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) (g : Γ)
    (a : ℂ) (f : X →ₘ[μ] Schatten2 H) :
    inducedSchatten2AEEqFun c g (a • f) = a • inducedSchatten2AEEqFun c g f := by
  apply AEEqFun.ext
  have hpointShift := (AEEqFun.coeFn_smul a f).comp_tendsto
    (c.measurePreserving g⁻¹).quasiMeasurePreserving.tendsto_ae
  have hpointOutput := AEEqFun.coeFn_smul a (inducedSchatten2AEEqFun c g f)
  filter_upwards [
    coeFn_inducedSchatten2AEEqFun c g (a • f),
    coeFn_inducedSchatten2AEEqFun c g f,
    hpointShift, hpointOutput] with x hsmul hf hpoint hout
  rw [hsmul, hout, Pi.smul_apply, hf]
  change projectiveConjugationIsometryEquiv (hsData H) (c.value g (g⁻¹ • x))
      ((a • f) (g⁻¹ • x)) =
    a • projectiveConjugationIsometryEquiv (hsData H) (c.value g (g⁻¹ • x))
      (f (g⁻¹ • x))
  rw [Function.comp_apply] at hpoint
  rw [hpoint]
  exact (projectiveConjugationIsometryEquiv (hsData H)
    (c.value g (g⁻¹ • x))).map_smul a _

/-- The inverse-shift AEEqFun operators obey the group multiplication law. -/
theorem inducedSchatten2AEEqFun_mul
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ)
    (g h : Γ) (f : X →ₘ[μ] Schatten2 H) :
    inducedSchatten2AEEqFun c g (inducedSchatten2AEEqFun c h f) =
      inducedSchatten2AEEqFun c (g * h) f := by
  apply AEEqFun.ext
  have hinnerShift := (coeFn_inducedSchatten2AEEqFun c h f).comp_tendsto
    (c.measurePreserving g⁻¹).quasiMeasurePreserving.tendsto_ae
  filter_upwards [
    coeFn_inducedSchatten2AEEqFun c g (inducedSchatten2AEEqFun c h f),
    hinnerShift,
    coeFn_inducedSchatten2AEEqFun c (g * h) f] with x houter hinner hresult
  rw [houter, hresult]
  rw [Function.comp_apply] at hinner
  change projectiveConjugationIsometryEquiv (hsData H) (c.value g (g⁻¹ • x))
      ((inducedSchatten2AEEqFun c h f) (g⁻¹ • x)) =
    inducedSchatten2Function c (g * h) (f : X → Schatten2 H) x
  rw [hinner]
  exact congrFun (inducedSchatten2Function_mul c g h (f : X → Schatten2 H)) x

/-- The identity group element induces the identity map on AEEqFun. -/
theorem inducedSchatten2AEEqFun_one
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ)
    (f : X →ₘ[μ] Schatten2 H) :
    inducedSchatten2AEEqFun c 1 f = f := by
  apply AEEqFun.ext
  filter_upwards [coeFn_inducedSchatten2AEEqFun c 1 f] with x hx
  rw [hx]
  exact congrFun (inducedSchatten2Function_one c (f : X → Schatten2 H)) x

/-- The induced action on L² classes, before recording its isometry and representation laws. -/
def inducedSchatten2L2LinearMap
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) (g : Γ) :
    Lp (Schatten2 H) 2 μ →ₗ[ℂ] Lp (Schatten2 H) 2 μ where
  toFun f :=
    ⟨inducedSchatten2AEEqFun c g (f : X →ₘ[μ] Schatten2 H),
      inducedSchatten2AEEqFun_mem_L2 c g f⟩
  map_add' f₁ f₂ := by
    apply Subtype.ext
    exact inducedSchatten2AEEqFun_add c g (f₁ : X →ₘ[μ] Schatten2 H)
      (f₂ : X →ₘ[μ] Schatten2 H)
  map_smul' a f := by
    apply Subtype.ext
    exact inducedSchatten2AEEqFun_smul c g a (f : X →ₘ[μ] Schatten2 H)

/-- The induced complex-linear map on L² preserves the Hilbert-space norm. -/
theorem norm_inducedSchatten2L2LinearMap
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) (g : Γ)
    (f : Lp (Schatten2 H) 2 μ) :
    ‖inducedSchatten2L2LinearMap c g f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  change ENNReal.toReal
      (eLpNorm (inducedSchatten2AEEqFun c g (f : X →ₘ[μ] Schatten2 H)) 2 μ) =
    ENNReal.toReal (eLpNorm (f : X →ₘ[μ] Schatten2 H) 2 μ)
  rw [eLpNorm_inducedSchatten2AEEqFun]

/-- The induced L² linear maps obey the group multiplication law. -/
theorem inducedSchatten2L2LinearMap_mul
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ)
    (g h : Γ) :
    (inducedSchatten2L2LinearMap c g).comp (inducedSchatten2L2LinearMap c h) =
      inducedSchatten2L2LinearMap c (g * h) := by
  ext f
  have hcomp := inducedSchatten2AEEqFun_mul c g h (f : X →ₘ[μ] Schatten2 H)
  filter_upwards with x
  exact congrArg (fun q : X →ₘ[μ] Schatten2 H => q x) hcomp

/-- The identity group element acts as the identity on L². -/
theorem inducedSchatten2L2LinearMap_one
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) :
    inducedSchatten2L2LinearMap c 1 = LinearMap.id := by
  ext f
  have hone := inducedSchatten2AEEqFun_one c (f : X →ₘ[μ] Schatten2 H)
  filter_upwards with x
  exact congrArg (fun q : X →ₘ[μ] Schatten2 H => q x) hone

/-- The L² action is a linear isometry for each group element. -/
def inducedSchatten2L2LinearIsometry
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) (g : Γ) :
    Lp (Schatten2 H) 2 μ →ₗᵢ[ℂ] Lp (Schatten2 H) 2 μ :=
  LinearMap.toLinearIsometry (inducedSchatten2L2LinearMap c g)
    (AddMonoidHomClass.isometry_of_norm _ (norm_inducedSchatten2L2LinearMap c g))

/-- The inverse group element supplies the inverse L² isometry. -/
noncomputable def inducedSchatten2L2Unitary
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) (g : Γ) :
    Lp (Schatten2 H) 2 μ ≃ₗᵢ[ℂ] Lp (Schatten2 H) 2 μ := by
  have h₁ : (inducedSchatten2L2LinearIsometry c g).toLinearMap.comp
      (inducedSchatten2L2LinearMap c g⁻¹) = LinearMap.id := by
    change (inducedSchatten2L2LinearMap c g).comp
      (inducedSchatten2L2LinearMap c g⁻¹) = LinearMap.id
    calc
      (inducedSchatten2L2LinearMap c g).comp (inducedSchatten2L2LinearMap c g⁻¹) =
          inducedSchatten2L2LinearMap c (g * g⁻¹) := inducedSchatten2L2LinearMap_mul c g g⁻¹
      _ = LinearMap.id := by rw [mul_inv_cancel, inducedSchatten2L2LinearMap_one]
  have h₂ : (inducedSchatten2L2LinearMap c g⁻¹).comp
      (inducedSchatten2L2LinearIsometry c g).toLinearMap = LinearMap.id := by
    change (inducedSchatten2L2LinearMap c g⁻¹).comp
      (inducedSchatten2L2LinearMap c g) = LinearMap.id
    calc
      (inducedSchatten2L2LinearMap c g⁻¹).comp (inducedSchatten2L2LinearMap c g) =
          inducedSchatten2L2LinearMap c (g⁻¹ * g) := inducedSchatten2L2LinearMap_mul c g⁻¹ g
      _ = LinearMap.id := by rw [inv_mul_cancel, inducedSchatten2L2LinearMap_one]
  exact LinearIsometryEquiv.ofLinearIsometry (inducedSchatten2L2LinearIsometry c g)
    (inducedSchatten2L2LinearMap c g⁻¹) h₁ h₂

/-- These unitary operators give the representation step in Theorem 4.1, conditional on the
supplied Borel projective cocycle. -/
theorem inducedSchatten2L2Unitary_mul
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ)
    (g h : Γ) :
    inducedSchatten2L2Unitary c g * inducedSchatten2L2Unitary c h =
      inducedSchatten2L2Unitary c (g * h) := by
  ext f
  have hcomp := congrArg (fun F : Lp (Schatten2 H) 2 μ →ₗ[ℂ] Lp (Schatten2 H) 2 μ => F f)
    (inducedSchatten2L2LinearMap_mul c g h)
  filter_upwards with x
  exact congrArg (fun q : Lp (Schatten2 H) 2 μ => (q : X →ₘ[μ] Schatten2 H) x) hcomp

/-- The identity group element gives the identity unitary operator. -/
theorem inducedSchatten2L2Unitary_one
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) :
    inducedSchatten2L2Unitary c 1 = 1 := by
  ext f
  have hone := congrArg (fun F : Lp (Schatten2 H) 2 μ →ₗ[ℂ] Lp (Schatten2 H) 2 μ => F f)
    (inducedSchatten2L2LinearMap_one c)
  filter_upwards with x
  exact congrArg (fun q : Lp (Schatten2 H) 2 μ => (q : X →ₘ[μ] Schatten2 H) x) hone

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2LinearAction

end
