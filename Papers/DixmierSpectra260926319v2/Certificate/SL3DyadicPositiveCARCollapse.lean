module

public import Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictionsCollapse
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicPushforwardCARCollapse

/-!
# Positive restrictions of the dyadic Haar pushforward

Pull a positive Borel set and its orbit homomorphism back along the
point map. Apply collapse on the restricted Haar action and then return
the almost-everywhere statement to the original subtype.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Tricks.Analysis.Normed
open PositiveRestrictions

local notation "K" => SL3DyadicCompletion
local notation "Γ" => SL3Integer
local notation "PureCAR" => {p : WeakDual ℂ CARAlgebra // IsPureState p}

local instance sl3DyadicPositiveCARCollapseCompletionMeasurableSpace : MeasurableSpace K := borel K
local instance sl3DyadicPositiveCARCollapseCompletionBorelSpace : BorelSpace K := ⟨rfl⟩

local instance sl3DyadicPositiveCARCollapseGroupCountable : Countable Γ := by
  change Countable {M : Matrix (Fin 3) (Fin 3) ℤ // M.det = 1}
  letI : Countable (Matrix (Fin 3) (Fin 3) ℤ) :=
    inferInstanceAs (Countable (Fin 3 → Fin 3 → ℤ))
  infer_instance

noncomputable local instance sl3DyadicPositiveCARCollapseAction : MulAction Γ K :=
  compactDenseTranslationAction sl3DyadicCompletionMap

/-- Collapse on a positive restriction of the measure pushed forward
by a measurable orbit reduction from the dyadic compact action. -/
theorem sl3Dyadic_pushforward_car_collapse_on_positive_restriction
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace PureCAR] [BorelSpace PureCAR]
    (i : K → Y) (hi : MeasurableEmbedding i)
    (Q : Y → Y → Prop)
    (hOrbit : ∀ x y, Q (i x) (i y) ↔ y ∈ MulAction.orbit Γ x)
    {D : Set Y} (hD : MeasurableSet D)
    (hPos : 0 < ((compactNormalizedHaar K).map i) D)
    (f : D → PureCAR) (hf : Measurable f)
    (hHom : ∀ x y : D, Q (x : Y) (y : Y) → pureStateGNSEquivalent (f x) (f y)) :
    ∃ p, ∀ᵐ y : D ∂((compactNormalizedHaar K).map i).comap (Subtype.val : D → Y),
      pureStateGNSEquivalent (f y) p := by
  let μ := compactNormalizedHaar K
  let ν := μ.map i
  let S : Set K := i ⁻¹' D
  have hS : MeasurableSet S := hD.preimage hi.measurable
  have hSpos : 0 < μ S := by
    rw [hi.map_apply (compactNormalizedHaar K) D] at hPos
    exact hPos
  let j (x : S) : D := ⟨i (x : K), x.property⟩
  have hj : Measurable j := (hi.measurable.comp measurable_subtype_coe).subtype_mk
  have hAct (g : Γ) : Measurable (fun x : K => g • x) := by
    change Measurable (fun x : K => sl3DyadicCompletionMap g * x)
    exact (continuous_const.mul continuous_id).measurable
  have hLocalOrbit (x y : S) (h : ∃ g : Γ, g • (x : K) = (y : K)) :
      pureStateGNSEquivalent (f (j x)) (f (j y)) :=
    hHom (j x) (j y) ((hOrbit (x : K) (y : K)).mpr (MulAction.mem_orbit_iff.mpr h))
  obtain ⟨p, hp⟩ :=
    ae_orbitHom_of_positive_restriction (μ := μ) pureStateGNSEquivalent
      pureStateGNSEquivalent_equivalence hAct
      (fun F hF hFOrbit => by
        obtain ⟨x₀, hx₀⟩ := ae_pureStateGNSEquivalent_of_sl3Dyadic_orbit_hom F hF hFOrbit
        exact ⟨F x₀, hx₀⟩)
      hS hSpos (f ∘ j) (hf.comp hj) hLocalOrbit
  let P (y : Y) : Prop := ∀ hy : y ∈ D, pureStateGNSEquivalent (f ⟨y, hy⟩) p
  have hSub : ∀ᵐ x : S ∂μ.comap (Subtype.val : S → K), P (i (x : K)) :=
    hp.mono fun x hx _ => hx
  have hOnS : ∀ᵐ x ∂μ.restrict S, P (i x) :=
    (ae_restrict_iff_subtype (μ := μ) hS (p := fun x : K => P (i x))).2 hSub
  have hImp : ∀ᵐ x ∂μ, x ∈ S → P (i x) :=
    (ae_restrict_iff' (μ := μ) (p := fun x : K => P (i x)) hS).1 hOnS
  have hBase : ∀ᵐ x ∂μ, P (i x) := hImp.mono fun x hx hy => hx hy hy
  have hPush : ∀ᵐ y ∂ν, P y := (hi.ae_map_iff (μ := μ) (p := P)).mpr hBase
  have hRestrict : ∀ᵐ y : D ∂ν.comap (Subtype.val : D → Y), P (y : Y) :=
    (ae_restrict_iff_subtype (μ := ν) hD (p := P)).1 (ae_restrict_of_ae hPush)
  exact ⟨p, hRestrict.mono fun y hy => hy y.property⟩

end Papers.DixmierSpectra260926319v2.Certificate
