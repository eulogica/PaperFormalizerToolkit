module

public import Papers.DixmierSpectra260926319v2.Certificate.OrbitIdealisticWitness
public import Papers.DixmierSpectra260926319v2.Certificate.StrictBorelComparison
public import Toolkit.Foundations.Topology.IdealUniformization
public import Toolkit.Foundations.Topology.SacksBorelFamilies
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The incidence argument

Let R be the orbit relation of a Borel action of a countable group on a standard Borel space K, let
C be the Cantor space, and suppose that the product of the equality of C and R is Borel reducible to
an equivalence relation E on X. Let F be a strongly idealistic equivalence relation on Y that is a
union of countably many closed sets, such that R is not Borel reducible to F. Then, under the
reading principle of the iterated Sacks model, the quotients X/E and Y/F are not isomorphic as
measurable spaces (`isEmpty_quotientEquiv_of_sacksReading`).

This is the negative half of Theorem A of the paper, for arbitrary equivalence relations. The
continuous maps φ from C to C are used as parameters of copies of R. The Borel family S(t) of
invariant sets contains the point z of the copy with parameter φ if t = φ(θ(z')) for some z' in the
orbit of z, where θ is a fixed Borel injection of K into C. An isomorphism of the quotients maps
S(ε(τ)) to a Borel family for some continuous injection ε. On the copy with parameter ε this family
isolates the orbit of z, which gives a Borel reduction of R to F. -/

@[expose] public section

open Set Topology MeasureTheory Toolkit.Foundations.Topology

namespace Papers.DixmierSpectra260926319v2.Certificate

universe u v w

/-- [The product of the equality relation and the orbit relation of a Borel action](hyp:hΓ) of a
countable group [is strongly idealistic](goal). -/
theorem stronglyIdealistic_prod_orbit {P : Type u} {K : Type v} {Γ : Type*} [Group Γ] [Countable Γ]
    [MulAction Γ K] [MeasurableSpace P] [MeasurableSpace K]
    (hΓ : ∀ g : Γ, Measurable fun z : K ↦ g • z) (E : Setoid (P × K))
    (hE : ∀ x y, E.r x y ↔ x.1 = y.1 ∧ ∃ g : Γ, g • x.2 = y.2) :
    StronglyIdealistic.{max u v, w} E := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  let _ : MeasurableSpace Γ := ⊤
  have : BorelSpace Γ := ⟨borel_eq_top_of_discrete.symm⟩
  let _ : MulAction Γ (P × K) :=
    { smul := fun g p ↦ (p.1, g • p.2)
      one_smul := fun p ↦ Prod.ext rfl (one_smul Γ p.2)
      mul_smul := fun g g' p ↦ Prod.ext rfl (mul_smul g g' p.2) }
  refine stronglyIdealistic_of_measurable_orbit_action (G := Γ) ?_ E fun x y ↦ ?_
  · exact measurable_from_prod_countable_right fun g ↦
      measurable_fst.prodMk ((hΓ g).comp measurable_snd)
  · rw [hE]
    exact ⟨fun ⟨h, g, hg⟩ ↦ ⟨g, Prod.ext h hg⟩,
      fun ⟨g, hg⟩ ↦ ⟨show (g • x).1 = y.1 from congrArg Prod.fst hg, g, congrArg Prod.snd hg⟩⟩

/-- [The space of continuous maps from a compact metrizable space to a Polish space is
Polish](goal). -/
theorem polishSpace_continuousMap (A : Type u) (B : Type v) [TopologicalSpace A] [CompactSpace A]
    [T2Space A] [SecondCountableTopology A] [TopologicalSpace B] [PolishSpace B] :
    PolishSpace C(A, B) := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable B
  have h1 : TopologicalSpace.SeparableSpace C(A, B) := inferInstance
  have h2 : TopologicalSpace.IsCompletelyMetrizableSpace C(A, B) := inferInstance
  infer_instance

/-- **The incidence theorem**: assume [the reading principle of the iterated Sacks model](hyp:hR).
Let F be an equivalence relation that is [strongly idealistic](hyp:hFI) and [the union of countably
many](hyp:hF) [closed sets](hyp:hD), and let a countable group act on K [by Borel maps](hyp:hΓ). If
[the product of the equality of the Cantor space and the orbit relation reduces to E](hyp:haE)
[by a Borel map](hyp:ha), and [the orbit relation is not Borel reducible to F](hyp:hnot), then [the
quotients by E and F are not isomorphic measurable spaces](goal). -/
theorem isEmpty_quotientEquiv_of_sacksReading (hR : SacksReading) {X : Type u} {Y : Type v}
    {K : Type w} {Γ : Type*} [Group Γ] [Countable Γ] [MulAction Γ K] [MeasurableSpace K]
    [StandardBorelSpace K] (hΓ : ∀ g : Γ, Measurable fun z : K ↦ g • z) [MeasurableSpace X]
    [StandardBorelSpace X] (P : BorelQuotientPresentation X) [MeasurableSpace Y]
    [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] {F : Setoid Y} {D : ℕ → Set (Y × Y)}
    (hD : ∀ m, IsClosed (D m)) (hF : ∀ y y', F.r y y' ↔ ∃ m, (y, y') ∈ D m)
    (hFI : StronglyIdealistic.{v, w} F) {a : (ℕ → Bool) × K → X} (ha : Measurable a)
    (haE : ∀ p q, P.relation.r (a p) (a q) ↔ p.1 = q.1 ∧ ∃ g : Γ, g • p.2 = q.2)
    (hnot : ¬ BorelReduces (fun z z' : K ↦ z' ∈ MulAction.orbit Γ z) F.r) :
    IsEmpty (Quotient P.relation ≃ᵐ Quotient F) := by
  refine ⟨fun h ↦ hnot ?_⟩
  -- the space of continuous maps of the Cantor space, coded by points of the Cantor space
  let T := C(ℕ → Bool, ℕ → Bool)
  have : PolishSpace T := polishSpace_continuousMap _ _
  let _ : MeasurableSpace T := borel T
  have : BorelSpace T := ⟨rfl⟩
  obtain ⟨b, hb, hb'⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated T
  obtain ⟨θ, hθ, hθ'⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated K
  -- the source of the reduction, with a parameter t and a map φ
  let Q : BorelQuotientPresentation (((ℕ → Bool) × T) × K) :=
    { relation :=
        { r := fun x y ↦ x.1 = y.1 ∧ ∃ g : Γ, g • x.2 = y.2
          iseqv := ⟨fun x ↦ ⟨rfl, 1, one_smul _ _⟩,
            fun ⟨h, g, hg⟩ ↦ ⟨h.symm, g⁻¹, by rw [← hg, inv_smul_smul]⟩,
            fun ⟨h, g, hg⟩ ⟨h', g', hg'⟩ ↦ ⟨h.trans h', g' * g, by rw [mul_smul, hg, hg']⟩⟩ }
      relation_measurable := by
        have h1 : {p : (((ℕ → Bool) × T) × K) × (((ℕ → Bool) × T) × K) |
            p.1.1 = p.2.1 ∧ ∃ g : Γ, g • p.1.2 = p.2.2} =
            {p | p.1.1 = p.2.1} ∩ ⋃ g : Γ, {p | g • p.1.2 = p.2.2} := by
          ext p
          simp
        change MeasurableSet {p : (((ℕ → Bool) × T) × K) × (((ℕ → Bool) × T) × K) |
            p.1.1 = p.2.1 ∧ ∃ g : Γ, g • p.1.2 = p.2.2}
        rw [h1]
        refine .inter (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
          (measurable_fst.comp measurable_snd)) (.iUnion fun g ↦ measurableSet_eq_fun
            ((hΓ g).comp (measurable_snd.comp measurable_fst))
            (measurable_snd.comp measurable_snd)) }
  let P' : BorelQuotientPresentation ((ℕ → Bool) × X) :=
    { relation :=
        { r := fun x y ↦ x.1 = y.1 ∧ P.relation.r x.2 y.2
          iseqv := ⟨fun x ↦ ⟨rfl, P.relation.iseqv.refl _⟩,
            fun ⟨h, h'⟩ ↦ ⟨h.symm, P.relation.iseqv.symm h'⟩,
            fun ⟨h, h'⟩ ⟨k, k'⟩ ↦ ⟨h.trans k, P.relation.iseqv.trans h' k'⟩⟩ }
      relation_measurable := .inter (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
          (measurable_fst.comp measurable_snd)) (((measurable_snd.comp measurable_fst).prodMk
            (measurable_snd.comp measurable_snd)) P.relation_measurable) }
  have hQ : StronglyIdealistic.{w, u} Q.relation :=
    stronglyIdealistic_prod_orbit hΓ _ fun _ _ ↦ Iff.rfl
  let c : ((ℕ → Bool) × T) × K → (ℕ → Bool) × X := fun q ↦ (q.1.1, a (b q.1.2, q.2))
  have hc : Measurable c := (measurable_fst.comp measurable_fst).prodMk
    (ha.comp ((hb.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  have hcE (x y) : Q.relation.r x y ↔ P'.relation.r (c x) (c y) := by
    change x.1 = y.1 ∧ _ ↔ x.1.1 = y.1.1 ∧ P.relation.r (a _) (a _)
    rw [haE]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨congrArg Prod.fst h1, congrArg (fun q ↦ b q.2) h1, h2⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨Prod.ext h1 (hb' h2), h3⟩⟩
  let A : Set (((ℕ → Bool) × T) × K) := {q | ∃ g : Γ, q.1.2 (θ (g • q.2)) = q.1.1}
  have hA : MeasurableSet A := by
    have h1 : A = ⋃ g : Γ, {q | q.1.2 (θ (g • q.2)) = q.1.1} := by
      ext q
      simp [A]
    rw [h1]
    refine .iUnion fun g ↦ measurableSet_eq_fun ?_ (measurable_fst.comp measurable_fst)
    have h2 : Measurable fun q : T × (ℕ → Bool) ↦ q.1 q.2 := continuous_eval.measurable
    exact h2.comp ((measurable_snd.comp measurable_fst).prodMk
      (hθ.comp ((hΓ g).comp measurable_snd)))
  have hAinv : ∀ ⦃x y⦄, Q.relation.r x y → x ∈ A → y ∈ A := by
    rintro ⟨p, z⟩ ⟨_, _⟩ ⟨rfl, g, rfl⟩ ⟨g', hg'⟩
    refine ⟨g' * g⁻¹, ?_⟩
    change p.2 (θ ((g' * g⁻¹) • g • z)) = p.1
    rw [mul_smul, inv_smul_smul]
    exact hg'
  let S : Set ((ℕ → Bool) × X) := saturatedReductionImage P'.relation c A
  have hS : MeasurableSet S := (kechrisMacdonald2016_lemma_3_8 Q P' hQ c hc hcE A hA hAinv).1
  have hSE (t : ℕ → Bool) (x x' : X) (hx : P.relation.r x x') (hxS : (t, x) ∈ S) : (t, x') ∈ S := by
    obtain ⟨q, hq, h1⟩ := hxS
    exact ⟨q, hq, P'.relation.iseqv.trans h1 ⟨rfl, hx⟩⟩
  obtain ⟨ε, hε, hε', hεS⟩ := hR.exists_borel_sections h hS hSE hD hF
  -- the copy of the relation with parameter ε
  let φ : T := ⟨ε, hε⟩
  let k : K → X := fun z ↦ a (b φ, z)
  have hk : Measurable k := ha.comp (measurable_const.prodMk measurable_id)
  have hkE (z z' : K) : P.relation.r (k z) (k z') ↔ ∃ g : Γ, g • z = z' := by
    rw [haE]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
  let S' : Set ((ℕ → Bool) × X) := {p | ∃ z, P.relation.r (k z) p.2}
  have hS' : MeasurableSet S' := by
    let QK : BorelQuotientPresentation K :=
      { relation := Setoid.comap k P.relation
        relation_measurable := ((hk.comp measurable_fst).prodMk (hk.comp measurable_snd))
          P.relation_measurable }
    have hQK : StronglyIdealistic.{w, u} QK.relation := by
      let _ : TopologicalSpace Γ := ⊥
      have : DiscreteTopology Γ := ⟨rfl⟩
      let _ : MeasurableSpace Γ := ⊤
      have : BorelSpace Γ := ⟨borel_eq_top_of_discrete.symm⟩
      exact stronglyIdealistic_of_measurable_orbit_action (G := Γ)
        (measurable_from_prod_countable_right hΓ) _ fun z z' ↦ hkE z z'
    have h1 := (kechrisMacdonald2016_lemma_3_8 QK P hQK k hk (fun _ _ ↦ Iff.rfl) univ .univ
      fun _ _ _ _ ↦ mem_univ _).1
    have h2 : S' = Prod.snd ⁻¹' saturatedReductionImage P.relation k univ := by
      ext p
      simp [S', saturatedReductionImage]
    rw [h2]
    exact measurable_snd h1
  have hS'E (t : ℕ → Bool) (x x' : X) (hx : P.relation.r x x') (hxS : (t, x) ∈ S') :
      (t, x') ∈ S' := by
    obtain ⟨z, hz⟩ := hxS
    exact ⟨z, P.relation.iseqv.trans hz hx⟩
  let H : Set Y := transferSection h S' fun _ ↦ false
  have hH : MeasurableSet H := measurableSet_transferSection h hS' hS'E _
  let W : Set (K × Y) := {p | p.2 ∈ H ∧ p.2 ∈ transferSection h S (ε (θ p.1))}
  have hW : MeasurableSet W := .inter (measurable_snd hH)
    (((hθ.comp measurable_fst).prodMk measurable_snd) hεS)
  have hWiff (z : K) (y : Y) : (z, y) ∈ W ↔ h (Quotient.mk _ (k z)) = Quotient.mk F y := by
    constructor
    · rintro ⟨⟨x', ⟨z', hz'⟩, hx'⟩, x, ⟨⟨⟨t, ψ⟩, z''⟩, ⟨g, hg⟩, h1, h2⟩, hx⟩
      have h3 : P.relation.r x x' := Quotient.exact (h.injective (hx.trans hx'.symm))
      have h4 : P.relation.r (a (b ψ, z'')) (a (b φ, z')) :=
        P.relation.iseqv.trans h2 (P.relation.iseqv.trans h3 (P.relation.iseqv.symm hz'))
      obtain ⟨h5, g', hg'⟩ := (haE _ _).1 h4
      obtain rfl : ψ = φ := hb' h5
      have h6 : g • z'' = z := hθ' (hε' (hg.trans h1))
      have h7 : P.relation.r (k z) (k z') := (hkE _ _).2 ⟨g' * g⁻¹, by
        rw [← h6, mul_smul, inv_smul_smul]
        exact hg'⟩
      rw [← hx']
      exact congrArg h (Quotient.sound (P.relation.iseqv.trans h7 hz'))
    · intro hy
      refine ⟨⟨k z, ⟨z, P.relation.iseqv.refl _⟩, hy⟩, k z, ⟨((ε (θ z), φ), z), ⟨1, ?_⟩,
        P'.relation.iseqv.refl _⟩, hy⟩
      change ε (θ ((1 : Γ) • z)) = ε (θ z)
      rw [one_smul]
  obtain ⟨J, hJ⟩ := hFI
  have hWclass {z : K} {y : Y} (hy : (z, y) ∈ W) : {y' | (z, y') ∈ W} = {y' | F.r y y'} := by
    ext y'
    rw [hWiff] at hy
    rw [mem_ofPred_eq, hWiff, hy]
    exact ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩
  obtain ⟨-, f, hf, hfW⟩ := exists_uniformization_of_ideals hW J.small J.empty_small
    (fun x _ _ ↦ J.small_mono x) J.small_iUnion (fun z y hy ↦ by
      rw [hWclass hy]
      exact J.class_proper y)
    (fun z y y' hy hy' B ↦ J.class_invariant (by
      have h1 : y' ∈ {y' | (z, y') ∈ W} := hy'
      rwa [hWclass hy] at h1) B)
    fun B hB ↦ by
      have h1 := hJ K ((fun q : (Y × K) × Y ↦ (q.1.2, q.2)) ⁻¹' B)
        (((measurable_snd.comp measurable_fst).prodMk measurable_snd) hB)
      exact measurable_swap h1
  have hdom (z : K) : z ∈ {z | ∃ y, (z, y) ∈ W} := by
    obtain ⟨y, hy⟩ := Quotient.exists_rep (h (Quotient.mk _ (k z)))
    exact ⟨y, (hWiff z y).2 hy.symm⟩
  refine ⟨fun z ↦ f ⟨z, hdom z⟩, hf.comp (measurable_id.subtype_mk), fun z z' ↦ ?_⟩
  have h1 (z : K) := (hWiff z _).1 (hfW ⟨z, hdom z⟩)
  beta_reduce
  rw [MulAction.mem_orbit_iff, ← hkE]
  constructor
  · intro h2
    refine Quotient.exact ((h1 z).symm.trans (Eq.trans ?_ (h1 z')))
    exact congrArg h (Quotient.sound h2)
  · intro h2
    exact Quotient.exact (h.injective ((h1 z).trans ((Quotient.sound h2).trans (h1 z').symm)))

end Papers.DixmierSpectra260926319v2.Certificate
