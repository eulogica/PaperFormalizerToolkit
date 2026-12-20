module

public import Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictionsExtension
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Collapse on positive restrictions

Extend the orbit homomorphism by the measurable least-return map on the
saturation. On its invariant complement use one constant value. The
global conull equivalence conclusion then restricts to the original
set with its subtype measure.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictions

open MeasureTheory Set Filter

variable {G X β : Type*} [Group G] [MulAction G X] [Countable G]
  [MeasurableSpace X] [MeasurableSpace β] {μ : Measure X}

/-- The global orbit-collapse property passes to every positive measurable
restriction via the least-return extension. -/
theorem ae_orbitHom_of_positive_restriction
    (Q : β → β → Prop) (hQ : Equivalence Q)
    (hAct : ∀ g : G, Measurable (fun x : X => g • x))
    (hCollapse : ∀ F : X → β, Measurable F →
      (∀ (g : G) (x : X), Q (F x) (F (g • x))) → ∃ p, ∀ᵐ x ∂μ, Q (F x) p)
    {S : Set X} (hS : MeasurableSet S) (hPos : 0 < μ S)
    (f : S → β) (hf : Measurable f)
    (hHom : ∀ x y : S, (∃ g : G, g • (x : X) = (y : X)) → Q (f x) (f y)) :
    ∃ p, ∀ᵐ x : S ∂μ.comap (Subtype.val : S → X), Q (f x) p := by
  classical
  obtain ⟨s, hs⟩ := nonempty_of_measure_ne_zero hPos.ne'
  let s₀ : S := ⟨s, hs⟩
  let enum := enumerationWithIdentity (G := G)
  let Y : Set X := orbitSaturation enum S
  have hY : MeasurableSet Y := measurableSet_orbitSaturation enum S hS hAct
  have hInvariant (g : G) (x : X) : x ∈ Y ↔ g • x ∈ Y :=
    orbitSaturation_smul_iff enum S enumerationWithIdentity_surjective g x
  obtain ⟨F₀, hF₀, hAgreement, hOnOrbit⟩ :=
    exists_countable_orbitHomExtension S f hf hS hAct Q hHom
  let F (x : X) : β := if hx : x ∈ Y then F₀ ⟨x, hx⟩ else f s₀
  have hMeas : Measurable F :=
    hF₀.dite (g := fun _ : (Yᶜ : Set X) => f s₀) measurable_const hY
  have hOrbit (g : G) (x : X) : Q (F x) (F (g • x)) := by
    by_cases hx : x ∈ Y
    · have hgx := (hInvariant g x).mp hx
      simp only [F, dif_pos hx, dif_pos hgx]
      exact hOnOrbit ⟨x, hx⟩ ⟨g • x, hgx⟩ ⟨g, rfl⟩
    · have hgx : g • x ∉ Y := fun h => hx ((hInvariant g x).mpr h)
      simp only [F, dif_neg hx, dif_neg hgx]
      exact hQ.refl _
  have hAgrees (x : S) : F (x : X) = f x := by
    obtain ⟨hx, hEq⟩ := hAgreement x
    have hxY : (x : X) ∈ Y := hx
    change (if hy : (x : X) ∈ Y then F₀ ⟨x, hy⟩ else f s₀) = f x
    rw [dif_pos hxY]
    exact hEq
  obtain ⟨p, hp⟩ := hCollapse F hMeas hOrbit
  have hLocal : ∀ᵐ x : S ∂μ.comap (Subtype.val : S → X), Q (F (x : X)) p :=
    (ae_restrict_iff_subtype hS).1 (ae_restrict_of_ae hp)
  exact ⟨p, hLocal.mono fun x hx => by simpa only [hAgrees x] using hx⟩

/-- A restriction of positive measure cannot reduce the countable orbit
relation if all of its Borel homomorphisms are essentially constant. -/
theorem no_reduction_on_positive_restriction [NullSingletonClass μ]
    (Q : β → β → Prop) (hQ : Equivalence Q)
    {S : Set X} (hS : MeasurableSet S) (hPos : 0 < μ S) (f : S → β)
    (hReduction : ∀ x y : S, Q (f x) (f y) ↔ ∃ g : G, g • (x : X) = (y : X))
    (hCollapse : ∃ p, ∀ᵐ x : S ∂μ.comap (Subtype.val : S → X), Q (f x) p) : False := by
  let τ := μ.comap (Subtype.val : S → X)
  obtain ⟨p, hp⟩ := hCollapse
  have hτ : τ univ = μ S := by
    rw [show τ = μ.comap (Subtype.val : S → X) from rfl,
      (MeasurableEmbedding.subtype_coe hS).comap_apply, Set.image_univ, Subtype.range_coe]
  have hτnonzero : τ ≠ 0 := by
    intro heq
    rw [heq, Measure.coe_zero, Pi.zero_apply] at hτ
    exact hPos.ne' hτ.symm
  letI : (ae τ).NeBot := ae_neBot.mpr hτnonzero
  obtain ⟨x₀, hx₀⟩ := hp.exists
  have hOrbit : ∀ᵐ x : S ∂τ, (x : X) ∈ MulAction.orbit G (x₀ : X) :=
    hp.mono fun x hx =>
      MulAction.mem_orbit_iff.mpr ((hReduction x₀ x).mp (hQ.trans hx₀ (hQ.symm hx)))
  have hOrbit' : ∀ᵐ x ∂μ.restrict S, x ∈ MulAction.orbit G (x₀ : X) :=
    (ae_restrict_iff_subtype hS).2 hOrbit
  have hCount : (MulAction.orbit G (x₀ : X)).Countable := by
    change (Set.range (fun g : G => g • (x₀ : X))).Countable
    exact Set.countable_range _
  have hNull : (μ.restrict S) (MulAction.orbit G (x₀ : X)) = 0 := by
    exact hCount.measure_zero (μ.restrict S)
  have hEmpty : ∀ᵐ x ∂μ.restrict S, False :=
    (hOrbit'.and (measure_eq_zero_iff_ae_notMem.mp hNull)).mono fun _ hx => hx.2 hx.1
  have hZero : (μ.restrict S) univ = 0 := by
    simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hEmpty
  rw [Measure.restrict_apply_univ] at hZero
  exact hPos.ne' hZero

end Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictions
