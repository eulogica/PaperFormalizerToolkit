module

public import Papers.DixmierSpectra260926319v2.Certificate.FreeGroupFiniteRank
public import Toolkit.Staging.UnitaryCocycles.FromRepresentation
public import Toolkit.Staging.UnitaryCocycles.Measurability
public import Toolkit.Staging.UnitaryCocycles.ProductCocycle

/-!
# Unitary cocycles and unitary duals

Let G be a countable group with a measure-preserving Borel action on a probability space, and let H
be ℓ²(ℕ). If N is a sign system for the action, then the equivalence of irreducible unitary cocycles
of the orbit equivalence relation with values in the unitary group of H reduces to the unitary dual
of the semidirect product of N and G. If G is free on two generators, one of which acts
ergodically, and the action is free almost everywhere, then the unitary dual of the free group of
infinite rank reduces to the equivalence of irreducible unitary cocycles. The irreducible unitary
representations of infinite dimension of a countable locally finite group reduce to the irreducible
unitary cocycles of eventual equality.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Foundations.Operator
open Toolkit.Foundations.Operator.Nuclearity
open Toolkit.Foundations.Operator.FreeGroupInduction
open Toolkit.Foundations.Operator.UnitaryCocycles
open Toolkit.Foundations.Operator.Schatten (BoundedOperator)
open scoped ENNReal InnerProductSpace

universe u

variable {X : Type u} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {G : Type} [Group G] [Countable G] [MulAction G X] [MeasurableConstSMul G X]
  [SMulInvariantMeasure G X μ]

theorem separableSpace_fixedHilbert (d : Option ℕ) : SeparableSpace (FixedHilbert d) :=
  separableSpace_gnsModel (GNSPositiveDimensionIndex d)

theorem not_finiteDimensional_fixedHilbert_none : ¬ FiniteDimensional ℂ (FixedHilbert none) :=
  not_finiteDimensional_hilbertSum ℕ ℂ

/-! ### From cocycles to representations -/

variable (μ) in
/-- [An isometry of L²(X, H) onto H](goal), for H = ℓ²(ℕ) and [a probability space with countably
generated σ-algebra](hyp:μ). -/
noncomputable def cocycleOutputEquiv [MeasurableSpace.CountablyGenerated X] :
    Lp (FixedHilbert none) 2 μ ≃ₗᵢ[ℂ] FixedHilbert none := by
  have := separableSpace_fixedHilbert none
  have h1 : SeparableSpace (Lp (FixedHilbert none) 2 μ) := separableSpace_lp_two
  refine (nonempty_linearIsometryEquiv_l2 (Lp (FixedHilbert none) 2 μ) fun h2 ↦
    not_finiteDimensional_fixedHilbert_none ?_).some
  refine FiniteDimensional.of_injective (Lp.constₗ 2 μ ℂ :
    FixedHilbert none →ₗ[ℂ] Lp (FixedHilbert none) 2 μ) fun v w hvw ↦ ?_
  have h3 : ∀ᵐ _ ∂μ, v = w := by
    have h4 := Lp.coeFn_const (p := 2) (μ := μ) v
    have h5 : Lp.const 2 μ v = Lp.const 2 μ w := hvw
    rw [h5] at h4
    filter_upwards [h4, Lp.coeFn_const (p := 2) (μ := μ) w] with x h6 h7
    exact h6.symm.trans h7
  exact h3.exists.choose_spec

/-- **From cocycles to representations**: for [a sign system N](hyp:S) of a measure-preserving
action of a countable group G, [the equivalence of irreducible unitary cocycles of the orbit
equivalence relation reduces to the unitary dual of the semidirect product of N and G](goal). -/
theorem unitaryCocycle_borelReduces_unitaryDual [MeasurableSpace.CountablyGenerated X] {N : Type}
    [Group N] (S : SignSystem G X N) :
    BorelReduces
      (IrreducibleCocycle.Equivalent (E := OrbitPair G) (μ := μ) (H := FixedHilbert none))
      (UnitaryDualEquivalent (G := N ⋊[S.act] G)) := by
  have := separableSpace_fixedHilbert none
  let W := cocycleOutputEquiv μ
  let F (q : IrreducibleCocycle (OrbitPair G) μ (FixedHilbert none)) :
      GroupIrreducibleCode (N ⋊[S.act] G) none :=
    codeOfRep W (cocycleRep S q.rep) (cocycleRep_irreducible S q.rep_isIrreducible)
  have hF : Measurable F := measurable_groupIrreducibleCode fun k v ↦ by
    let _ : MeasurableSpace (FixedHilbert none) := borel _
    have : BorelSpace (FixedHilbert none) := ⟨rfl⟩
    exact (W.continuous.comp_stronglyMeasurable
      (stronglyMeasurable_cocycleRep S k (W.symm v))).measurable
  refine ⟨fun q ↦ ⟨none, F q⟩, (measurable_unitaryDualCode_mk none).comp hF, fun q r ↦ ?_⟩
  exact (equivalent_iff_cocycleRep S q.rep r.rep).trans (codeOfRep_equivalent_iff W W _ _).symm

/-! ### From representations to cocycles -/

omit [Group G] in
/-- [A function of a representation and a group element that is measurable in the
representation](hyp:h) [is measurable along each measurable map into the group](goal). -/
theorem stronglyMeasurable_uncurry_of_countable {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] {f : Y → G → ℂ} (h : ∀ g, Measurable fun y ↦ f y g) {s : Z → G}
    (hs : @Measurable _ _ _ ⊤ s) : StronglyMeasurable fun p : Y × Z ↦ f p.1 (s p.2) := by
  let _ : MeasurableSpace G := ⊤
  have h1 : Measurable fun p : Y × G ↦ f p.1 p.2 := measurable_from_prod_countable_left h
  exact (h1.comp (measurable_fst.prodMk (hs.comp measurable_snd))).stronglyMeasurable

omit [Group G] in
/-- [The integral of the coefficients](goal) of a family of maps from a countable set to the unitary
group, along [a measurable map into the set](hyp:hs), is measurable in [the
parameter](hyp:h). -/
theorem measurable_integral_of_countable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (ν : Measure Z) [SFinite ν] {f : Y → G → ℂ} (h : ∀ g, Measurable fun y ↦ f y g)
    {s : Z → G} (hs : @Measurable _ _ _ ⊤ s) : Measurable fun y ↦ ∫ z, f y (s z) ∂ν :=
  ((stronglyMeasurable_uncurry_of_countable h hs).integral_prod_right' (ν := ν)).measurable

/-- **From representations to cocycles**: let [a countable group G that maps onto the free group on
two generators](hyp:e,he) act on a standard Borel probability space by measure-preserving Borel
automorphisms, [freely almost everywhere](hyp:hfree), such that [an element over the second
generator acts ergodically](hyp:hbe,hb). Then [the unitary dual of the free group of infinite rank
reduces to the equivalence of irreducible unitary cocycles of the orbit equivalence
relation](goal). -/
theorem unitaryDual_free_borelReduces_unitaryCocycle [StandardBorelSpace X]
    (e : G →* FreeGroup Bool) (he : Function.Surjective e)
    (hfree : ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1) {b : G} (hbe : e b = FreeGroup.of false)
    (hb : Ergodic (fun x : X ↦ b • x) μ) :
    BorelReduces (UnitaryDualEquivalent (G := FreeGroup ℕ))
      (IrreducibleCocycle.Equivalent (E := OrbitPair G) (μ := μ) (H := FixedHilbert none)) := by
  obtain ⟨a, hae⟩ := he (FreeGroup.of true)
  let π {d : Option ℕ} (ρ : GroupIrreducibleCode (FreeGroup ℕ) d) :
      G →* (FixedHilbert none ≃ₗᵢ[ℂ] FixedHilbert none) := (inducedCode ρ).action.comp e
  have hπ {d : Option ℕ} (ρ : GroupIrreducibleCode (FreeGroup ℕ) d) (g : G)
      (v : lp (fun _ : ℤ ↦ FixedHilbert d) 2) :
      π ρ g (inducedOutputEquiv d v) = inducedOutputEquiv d ((inducedRep ρ.action).comp e g v) := by
    change inducedOutputEquiv d (inducedRep ρ.action (e g) ((inducedOutputEquiv d).symm
      (inducedOutputEquiv d v))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  -- the induced representations form rigid pairs
  have hrigid {d d' : Option ℕ} (ρ : GroupIrreducibleCode (FreeGroup ℕ) d)
      (σ : GroupIrreducibleCode (FreeGroup ℕ) d') : IsRigidPair μ (π ρ) (π σ) := by
    have := separableSpace_fixedHilbert d
    exact (isRigidPair_inducedRep e hae hbe hb ρ.action σ.action).conj (inducedOutputEquiv d)
      (inducedOutputEquiv d') (hπ ρ) (hπ σ)
  have hirr {d : Option ℕ} (ρ : GroupIrreducibleCode (FreeGroup ℕ) d) :
      (repCocycle hfree (π ρ)).IsIrreducible :=
    repCocycle_isIrreducible hfree (hrigid ρ ρ) fun V hV h ↦
      (inducedCode ρ).property V hV fun g v hv ↦ by
        obtain ⟨g, rfl⟩ := he g
        exact h g v hv
  let F (ρ : UnitaryDualCode (FreeGroup ℕ)) :
      IrreducibleCocycle (OrbitPair G) μ (FixedHilbert none) :=
    IrreducibleCocycle.mk (repCocycle hfree (π ρ.2)) (hirr ρ.2)
  refine ⟨F, measurable_unitaryDualCode_of_fibers fun d ↦
    IrreducibleCocycle.measurable_of_coefficient fun φ hφ hE A hA v w ↦ ?_, fun ρ σ ↦ ?_⟩
  · -- measurability of the coefficients
    have h1 (ρ : GroupIrreducibleCode (FreeGroup ℕ) d) :
        IrreducibleCocycle.coefficient φ A v w (F ⟨d, ρ⟩) =
          ∫ x in A, ⟪w, π ρ (orbitSelector G x (φ x)) v⟫_ℂ ∂μ :=
      IrreducibleCocycle.coefficient_mk _ _ hE A v w
    simp only [h1]
    have h2 (g : G) : Measurable fun ρ : GroupIrreducibleCode (FreeGroup ℕ) d ↦
        ⟪w, π ρ g v⟫_ℂ := by
      let _ : MeasurableSpace (FixedHilbert none) := borel _
      have : BorelSpace (FixedHilbert none) := ⟨rfl⟩
      exact (innerSL ℂ w).continuous.measurable.comp
        ((measurable_groupIrreducibleCode_eval none (e g) v).comp (measurable_inducedCode d))
    have h3 : @Measurable _ G _ ⊤ fun x : X ↦ orbitSelector G x (φ x) := by
      let _ : MeasurableSpace G := ⊤
      have h4 : Measurable fun x : X ↦
          (⟨(x, φ x), hE x⟩ : {p : X × X // OrbitPair G p.1 p.2}) :=
        (measurable_id.prodMk hφ).subtype_mk
      exact measurable_orbitSelector.comp h4
    exact measurable_integral_of_countable (μ.restrict A) h2 h3
  · -- the reduction property
    refine (unitaryDualEquivalent_inducedCode_iff ρ σ).trans (Iff.trans ?_
      ((IrreducibleCocycle.equivalent_mk_iff (hirr ρ.2) (hirr σ.2)).trans
        (repCocycle_equivalent_iff hfree (hrigid ρ.2 σ.2))).symm)
    constructor
    · rintro ⟨U, hU⟩
      exact ⟨U, fun g v ↦ hU (e g) v⟩
    · rintro ⟨U, hU⟩
      refine ⟨U, fun g v ↦ ?_⟩
      obtain ⟨g, rfl⟩ := he g
      exact hU g v

/-- **Locally finite groups**: for [a countable group G in which every finite set lies in a finite
subgroup](hyp:hG), [the unitary equivalence of the irreducible unitary representations of G of
infinite dimension reduces to the equivalence of the irreducible unitary cocycles of eventual
equality](goal). -/
theorem unitaryDual_infinite_borelReduces_unitaryCocycle {G : Type} [Group G] [Countable G]
    (hG : ∀ Q : Finset G, ∃ F : Subgroup G, Finite F ∧ ∀ g ∈ Q, g ∈ F) :
    BorelReduces (UnitaryDualEquivalentInfinite G) (IrreducibleCocycle.Equivalent
      (E := EventuallyEqual) (μ := cantorMeasure) (H := FixedHilbert none)) := by
  have := separableSpace_fixedHilbert none
  obtain ⟨g, n, hg⟩ := exists_mixing_sequence.{0, 0} hG
  let F (ρ : GroupIrreducibleCode G none) :
      IrreducibleCocycle EventuallyEqual cantorMeasure (FixedHilbert none) :=
    IrreducibleCocycle.mk (repProductCocycle g ρ.action)
      (repProductCocycle_isIrreducible hg ρ.property)
  have hF : Measurable F := IrreducibleCocycle.measurable_of_coefficient
    fun φ hφ hE A hA v w ↦ by
      have h1 (ρ : GroupIrreducibleCode G none) : IrreducibleCocycle.coefficient φ A v w (F ρ) =
          ∫ x in A, ⟪w, ρ.action (productCocycle g x (φ x)) v⟫_ℂ ∂cantorMeasure :=
        IrreducibleCocycle.coefficient_mk _ _ hE A v w
      simp only [h1]
      refine measurable_integral_of_countable (cantorMeasure.restrict A)
        (f := fun (ρ : GroupIrreducibleCode G none) h ↦ ⟪w, ρ.action h v⟫_ℂ)
        (s := fun x : ℕ → Bool ↦ productCocycle g x (φ x)) (fun h ↦ ?_) ?_
      · let _ : MeasurableSpace (FixedHilbert none) := borel _
        have : BorelSpace (FixedHilbert none) := ⟨rfl⟩
        exact (innerSL ℂ w).continuous.measurable.comp
          (measurable_groupIrreducibleCode_eval none h v)
      · let _ : MeasurableSpace G := ⊤
        have h4 : Measurable fun x : ℕ → Bool ↦ (⟨(x, φ x), hE x⟩ :
            {p : (ℕ → Bool) × (ℕ → Bool) // EventuallyEqual p.1 p.2}) :=
          (measurable_id.prodMk hφ).subtype_mk
        exact (measurable_productCocycle g).comp h4
  -- the codes of infinite dimension
  have hcode : ∃ c : {ρ : UnitaryDualCode G // ρ.1 = none} → GroupIrreducibleCode G none,
      Measurable c ∧ ∀ ρ : {ρ : UnitaryDualCode G // ρ.1 = none},
        ρ.val = (⟨none, c ρ⟩ : UnitaryDualCode G) := by
    refine ⟨fun ρ ↦ ρ.property ▸ ρ.val.2, ?_, ?_⟩
    · intro s hs
      have h1 : MeasurableSet ((fun ρ : GroupIrreducibleCode G none ↦
          (⟨none, ρ⟩ : UnitaryDualCode G)) '' s) := by
        refine MeasurableSpace.measurableSet_iInf.2 fun d ↦ ?_
        change MeasurableSet ((fun ρ : GroupIrreducibleCode G d ↦
          (⟨d, ρ⟩ : UnitaryDualCode G)) ⁻¹' _)
        by_cases hd : d = none
        · subst hd
          rwa [Set.preimage_image_eq _ sigma_mk_injective]
        · convert MeasurableSet.empty
          ext ρ
          simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
          rintro ⟨σ, -, hσ⟩
          exact hd (congrArg Sigma.fst hσ).symm
      refine ⟨_, h1, ?_⟩
      ext ⟨⟨d, ρ⟩, hd⟩
      change d = none at hd
      subst hd
      simp only [Set.mem_preimage]
      exact ⟨fun ⟨σ, hσ, h2⟩ ↦ sigma_mk_injective h2 ▸ hσ, fun h2 ↦ ⟨ρ, h2, rfl⟩⟩
    · rintro ⟨⟨d, ρ⟩, hd⟩
      change d = none at hd
      subst hd
      rfl
  obtain ⟨c, hc, hc1⟩ := hcode
  refine ⟨F ∘ c, hF.comp hc, fun ρ σ ↦ ?_⟩
  change UnitaryDualEquivalent ρ.val σ.val ↔ _
  rw [hc1 ρ, hc1 σ]
  exact ((IrreducibleCocycle.equivalent_mk_iff _ _).trans
    (repProductCocycle_equivalent_iff hg (c ρ).action (c σ).action)).symm

end Papers.DixmierSpectra260926319v2.Certificate
