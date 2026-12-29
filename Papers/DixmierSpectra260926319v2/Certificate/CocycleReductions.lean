module

public import Papers.DixmierSpectra260926319v2.Certificate.FreeGroupFiniteRank
public import Papers.DixmierSpectra260926319v2.Certificate.AmenableSemidirectProduct
public import Papers.DixmierSpectra260926319v2.Certificate.DirectSumSymmetricGroupDual
public import Toolkit.Staging.UnitaryCocycles.FromRepresentation
public import Toolkit.Staging.UnitaryCocycles.Measurability
public import Toolkit.Staging.UnitaryCocycles.ProductCocycle
public import Toolkit.Staging.UnitaryCocycles.SignSystems
public import Toolkit.Staging.UnitaryCocycles.Characterization

/-!
# Unitary cocycles and unitary duals

Let G be a countable group with a measure-preserving Borel action on a probability space, and let H
be ℓ²(ℕ). If N is a sign system for the action, then the equivalence of irreducible unitary cocycles
of the orbit equivalence relation with values in the unitary group of H reduces to the unitary dual
of the semidirect product of N and G. The space of the irreducible cocycles is a standard Borel
space. If G is free on two generators, one of which acts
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
open Toolkit.Foundations.Operator.MeasurableFields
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

variable (μ) in
/-- [The irreducible representation of the semidirect product of N and G on ℓ²(ℕ)](goal) given by
[an irreducible cocycle](hyp:q). -/
noncomputable def cocycleCode [MeasurableSpace.CountablyGenerated X] {N : Type} [Group N]
    (S : SignSystem G X N) (q : IrreducibleCocycle (OrbitPair G) μ (FixedHilbert none)) :
    GroupIrreducibleCode (N ⋊[S.act] G) none :=
  have := separableSpace_fixedHilbert none
  codeOfRep (cocycleOutputEquiv μ) (cocycleRep S q.rep)
    (cocycleRep_irreducible S q.rep_isIrreducible)

section CocycleCode

variable [MeasurableSpace.CountablyGenerated X] {N : Type} [Group N] (S : SignSystem G X N)

theorem cocycleCode_apply [SeparableSpace (FixedHilbert none)]
    (q : IrreducibleCocycle (OrbitPair G) μ (FixedHilbert none))
    (k : N ⋊[S.act] G) (f : Lp (FixedHilbert none) 2 μ) :
    ((cocycleCode μ S q).val k : BoundedOperator (FixedHilbert none)) (cocycleOutputEquiv μ f) =
      cocycleOutputEquiv μ (cocycleRep S q.rep k f) := by
  change cocycleOutputEquiv μ (cocycleRep S q.rep k ((cocycleOutputEquiv μ).symm
    (cocycleOutputEquiv μ f))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- [The representation depends measurably on the cocycle](goal). -/
theorem measurable_cocycleCode : Measurable (cocycleCode μ S) := by
  have := separableSpace_fixedHilbert none
  refine measurable_groupIrreducibleCode fun k v ↦ ?_
  let _ : MeasurableSpace (FixedHilbert none) := borel _
  have : BorelSpace (FixedHilbert none) := ⟨rfl⟩
  exact ((cocycleOutputEquiv μ).continuous.comp_stronglyMeasurable
    (stronglyMeasurable_cocycleRep S k ((cocycleOutputEquiv μ).symm v))).measurable

/-- **From cocycles to representations**: for [a sign system N](hyp:S) of a measure-preserving
action of a countable group G, [the equivalence of irreducible unitary cocycles of the orbit
equivalence relation reduces to the unitary dual of the semidirect product of N and G](goal). -/
theorem unitaryCocycle_borelReduces_unitaryDual :
    BorelReduces
      (IrreducibleCocycle.Equivalent (E := OrbitPair G) (μ := μ) (H := FixedHilbert none))
      (UnitaryDualEquivalent (G := N ⋊[S.act] G)) := by
  have := separableSpace_fixedHilbert none
  refine ⟨fun q ↦ ⟨none, cocycleCode μ S q⟩,
    (measurable_unitaryDualCode_mk none).comp (measurable_cocycleCode S), fun q r ↦ ?_⟩
  exact (equivalent_iff_cocycleRep S q.rep r.rep).trans (codeOfRep_equivalent_iff _ _
    (cocycleRep_irreducible S q.rep_isIrreducible)
    (cocycleRep_irreducible S r.rep_isIrreducible)).symm

/-- [Different classes of cocycles give different representations](goal). -/
theorem injective_cocycleCode : Function.Injective (cocycleCode μ S) := by
  have := separableSpace_fixedHilbert none
  intro q r hqr
  have h1 (k : N ⋊[S.act] G) (f : Lp (FixedHilbert none) 2 μ) :
      cocycleRep S q.rep k f = cocycleRep S r.rep k f := by
    refine (cocycleOutputEquiv μ).injective ?_
    rw [← cocycleCode_apply, ← cocycleCode_apply, hqr]
  have h2 : q.rep.AEEqual r.rep := by
    have hT : IsBoundedField μ fun _ ↦ ContinuousLinearMap.id ℂ (FixedHilbert none) :=
      isBoundedField_const _
    have hid (f : Lp (FixedHilbert none) 2 μ) : fieldOperator hT f = f := by
      refine Lp.ext ?_
      filter_upwards [coeFn_fieldOperator hT f] with x hx
      exact hx
    filter_upwards [relation_of_intertwines S hT (σ := q.rep) (τ := r.rep) fun k f ↦ by
      rw [hid, hid, h1]] with x hx y hy
    exact LinearIsometryEquiv.ext fun v ↦ (hx y hy v).symm
  rw [← IrreducibleCocycle.mk_rep q, ← IrreducibleCocycle.mk_rep r]
  exact Quotient.sound h2

variable [StandardBorelSpace X]

/-- [The restriction to the set of the points x with g⁻¹x = h⁻¹x](goal) of the image of [the
constant function v](hyp:v) under [an element k of G](hyp:k). -/
noncomputable def agreeValue (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    [SeparableSpace (FixedHilbert none)] (g h k : G)
    (ρ : GroupIrreducibleCode (N ⋊[S.act] G) none) (v : FixedHilbert none) :
    Lp (FixedHilbert none) 2 μ :=
  restriction (FixedHilbert none) μ (measurableSet_agreeSet g h) ((cocycleOutputEquiv μ).symm
    ((ρ.val (.inr k) : BoundedOperator (FixedHilbert none))
      (cocycleOutputEquiv μ (Lp.constL 2 μ ℂ v))))

/-- [The conditions that characterise the representations given by cocycles](goal): the elements of
N act by multiplication with their functions, and g and h agree on the constant functions at the
points x with g⁻¹x = h⁻¹x. -/
def IsCocycleCode (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    [SeparableSpace (FixedHilbert none)]
    (ρ : GroupIrreducibleCode (N ⋊[S.act] G) none) : Prop :=
  (∀ (n : N) (f : Lp (FixedHilbert none) 2 μ),
    (ρ.val (.inl n) : BoundedOperator (FixedHilbert none)) (cocycleOutputEquiv μ f) =
      cocycleOutputEquiv μ (signOperator S μ (FixedHilbert none) n f)) ∧
  ∀ (g h : G) (v : FixedHilbert none), agreeValue S μ g h g ρ v = agreeValue S μ g h h ρ v

/-- [The representations given by cocycles are those that satisfy the two conditions](goal). -/
theorem range_cocycleCode [SeparableSpace (FixedHilbert none)] :
    range (cocycleCode μ S) = {ρ | IsCocycleCode S μ ρ} := by
  let W := cocycleOutputEquiv μ
  ext ρ
  constructor
  · rintro ⟨q, rfl⟩
    have h1 := isCocycleRep_cocycleRep S q.rep
    refine ⟨fun n f ↦ ?_, fun g h v ↦ ?_⟩
    · rw [cocycleCode_apply, h1.sign]
    · unfold agreeValue
      rw [cocycleCode_apply, cocycleCode_apply, LinearIsometryEquiv.symm_apply_apply,
        LinearIsometryEquiv.symm_apply_apply]
      exact h1.agree g h v
  · rintro ⟨h1, h2⟩
    let π : N ⋊[S.act] G →* (Lp (FixedHilbert none) 2 μ ≃ₗᵢ[ℂ] Lp (FixedHilbert none) 2 μ) :=
      { toFun := fun k ↦ (W.trans (ρ.action k)).trans W.symm
        map_one' := by
          ext1 f
          change W.symm (ρ.action 1 (W f)) = f
          rw [map_one]
          exact W.symm_apply_apply f
        map_mul' := fun k l ↦ by
          ext1 f
          change W.symm (ρ.action (k * l) (W f)) =
            W.symm (ρ.action k (W (W.symm (ρ.action l (W f)))))
          rw [W.apply_symm_apply, rep_mul_apply] }
    have hπ : IsCocycleRep S π := by
      refine ⟨fun n f ↦ ?_, h2⟩
      change W.symm (ρ.action (.inl n) (W f)) = _
      rw [W.symm_apply_eq]
      exact h1 n f
    obtain ⟨σ, hσ⟩ := exists_cocycle_of_isCocycleRep S hπ
    have hirr : σ.IsIrreducible := by
      refine isIrreducible_of_cocycleRep S fun V hV hVk ↦ ?_
      rw [hσ] at hVk
      have h3 := ρ.property (V.map W.toLinearEquiv.toLinearMap)
        (W.toHomeomorph.isClosedMap _ hV) (by
          rintro k _ ⟨f, hf, rfl⟩
          refine ⟨π k f, hVk k f hf, ?_⟩
          exact W.apply_symm_apply _)
      rcases h3 with h3 | h3
      · exact .inl (Submodule.map_injective_of_injective (f := W.toLinearEquiv.toLinearMap)
          W.injective (h3.trans (Submodule.map_bot _).symm))
      · right
        refine Submodule.eq_top_iff'.mpr fun f ↦ ?_
        have h4 : W f ∈ V.map W.toLinearEquiv.toLinearMap := h3 ▸ Submodule.mem_top
        obtain ⟨f', hf', h5⟩ := h4
        rwa [← W.injective h5]
    refine ⟨IrreducibleCocycle.mk σ hirr, Subtype.ext (MonoidHom.ext fun k ↦
      Subtype.ext (ContinuousLinearMap.ext fun v ↦ ?_))⟩
    obtain ⟨f, rfl⟩ := W.surjective v
    rw [cocycleCode_apply]
    have h4 : cocycleRep S (IrreducibleCocycle.mk σ hirr).rep = cocycleRep S σ :=
      cocycleRep_congr S (IrreducibleCocycle.rep_mk σ hirr)
    rw [h4, hσ]
    exact W.apply_symm_apply _

/-- [The representations given by cocycles form a Borel set](goal). -/
theorem measurableSet_range_cocycleCode [Countable N] :
    MeasurableSet (range (cocycleCode μ S)) := by
  have := separableSpace_fixedHilbert none
  have : SeparableSpace (Lp (FixedHilbert none) 2 μ) := separableSpace_lp_two
  let _ : MeasurableSpace (FixedHilbert none) := borel _
  have : BorelSpace (FixedHilbert none) := ⟨rfl⟩
  let _ : MeasurableSpace (Lp (FixedHilbert none) 2 μ) := borel _
  have : BorelSpace (Lp (FixedHilbert none) 2 μ) := ⟨rfl⟩
  have := UniformSpace.secondCountable_of_separable (Lp (FixedHilbert none) 2 μ)
  have := UniformSpace.secondCountable_of_separable (FixedHilbert none)
  obtain ⟨d, hd⟩ := exists_dense_seq (Lp (FixedHilbert none) 2 μ)
  obtain ⟨e, he⟩ := exists_dense_seq (FixedHilbert none)
  have h1 (k : N ⋊[S.act] G) (v : FixedHilbert none) :
      Measurable fun ρ : GroupIrreducibleCode (N ⋊[S.act] G) none ↦
        (ρ.val k : BoundedOperator (FixedHilbert none)) v :=
    measurable_groupIrreducibleCode_eval none k v
  have hRc (g h k : G) (ρ : GroupIrreducibleCode (N ⋊[S.act] G) none) :
      Continuous (agreeValue S μ g h k ρ) :=
    (restriction (FixedHilbert none) μ (measurableSet_agreeSet g h)).continuous.comp
      ((cocycleOutputEquiv μ).symm.continuous.comp
        ((ρ.val (.inr k) : BoundedOperator (FixedHilbert none)).continuous.comp
          ((cocycleOutputEquiv μ).continuous.comp (Lp.constL 2 μ ℂ).continuous)))
  have hRm (g h k : G) (v : FixedHilbert none) : Measurable fun ρ ↦ agreeValue S μ g h k ρ v :=
    ((restriction (FixedHilbert none) μ (measurableSet_agreeSet g h)).continuous.comp
      (cocycleOutputEquiv μ).symm.continuous).measurable.comp (h1 _ _)
  have h2 : range (cocycleCode μ S) =
      (⋂ (n : N) (i : ℕ), {ρ | (ρ.val (.inl n) : BoundedOperator (FixedHilbert none))
        (cocycleOutputEquiv μ (d i)) =
          cocycleOutputEquiv μ (signOperator S μ (FixedHilbert none) n (d i))}) ∩
      ⋂ (g : G) (h : G) (i : ℕ), {ρ |
        agreeValue S μ g h g ρ (e i) = agreeValue S μ g h h ρ (e i)} := by
    rw [range_cocycleCode]
    ext ρ
    simp only [mem_inter_iff, mem_iInter]
    refine and_congr (forall_congr' fun n ↦ ⟨fun h i ↦ h (d i), fun h f ↦ ?_⟩)
      (forall₂_congr fun g h ↦ ⟨fun h1 i ↦ h1 (e i), fun h1 v ↦ ?_⟩)
    · exact congrFun (hd.equalizer
        ((ρ.val (.inl n) : BoundedOperator (FixedHilbert none)).continuous.comp
          (cocycleOutputEquiv μ).continuous)
        ((cocycleOutputEquiv μ).continuous.comp
          (signOperator S μ (FixedHilbert none) n).continuous) (funext h)) f
    · exact congrFun (he.equalizer (hRc g h g ρ) (hRc g h h ρ) (funext h1)) v
  rw [h2]
  exact (MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun i ↦
    measurableSet_eq_fun (h1 _ _) measurable_const).inter
      (MeasurableSet.iInter fun g ↦ MeasurableSet.iInter fun h ↦ MeasurableSet.iInter fun i ↦
        measurableSet_eq_fun (hRm g h g (e i)) (hRm g h h (e i)))

/-- [The σ-algebra on the space of cocycles is generated by the map to the
representations](goal). -/
theorem comap_cocycleCode : MeasurableSpace.comap (cocycleCode μ S) inferInstance =
    (inferInstance : MeasurableSpace (IrreducibleCocycle (OrbitPair G) μ (FixedHilbert none))) := by
  have := separableSpace_fixedHilbert none
  refine le_antisymm (measurable_iff_comap_le.mp (measurable_cocycleCode S)) (iSup_le ?_)
  rintro ⟨⟨φ, A, v, w⟩, hφ, hE, hA⟩
  refine measurable_iff_comap_le.mp ?_
  -- the coefficients of the operators are measurable functions of the representation
  have h1 (k : N ⋊[S.act] G) (f f' : Lp (FixedHilbert none) 2 μ) :
      @Measurable _ ℂ (MeasurableSpace.comap (cocycleCode μ S) inferInstance) _
        fun q ↦ ⟪f', cocycleRep S q.rep k f⟫_ℂ := by
    have h2 : Measurable fun ρ : GroupIrreducibleCode (N ⋊[S.act] G) none ↦
        ⟪cocycleOutputEquiv μ f', (ρ.val k : BoundedOperator (FixedHilbert none))
          (cocycleOutputEquiv μ f)⟫_ℂ := by
      let _ : MeasurableSpace (FixedHilbert none) := borel _
      have : BorelSpace (FixedHilbert none) := ⟨rfl⟩
      exact (innerSL ℂ (cocycleOutputEquiv μ f')).continuous.measurable.comp
        (measurable_groupIrreducibleCode_eval none k (cocycleOutputEquiv μ f))
    have h3 := h2.comp (comap_measurable (cocycleCode μ S))
    have h4 : (fun q : IrreducibleCocycle (OrbitPair G) μ (FixedHilbert none) ↦
        ⟪f', cocycleRep S q.rep k f⟫_ℂ) = (fun ρ : GroupIrreducibleCode (N ⋊[S.act] G) none ↦
          ⟪cocycleOutputEquiv μ f', (ρ.val k : BoundedOperator (FixedHilbert none))
            (cocycleOutputEquiv μ f)⟫_ℂ) ∘ cocycleCode μ S := by
      funext q
      rw [Function.comp_apply, cocycleCode_apply, LinearIsometryEquiv.inner_map_map]
    rw [h4]
    exact h3
  obtain ⟨B, hB, hsum⟩ := exists_hasSum_coefficient (μ := μ) S hφ hE hA v w
  let _ : MeasurableSpace (IrreducibleCocycle (OrbitPair G) μ (FixedHilbert none)) :=
    MeasurableSpace.comap (cocycleCode μ S) inferInstance
  exact measurable_of_tendsto_metrizable' (Filter.atTop : Filter (Finset G))
    (fun Q ↦ Finset.measurable_sum Q fun g _ ↦ h1 (.inr g) _ _) (tendsto_pi_nhds.mpr hsum)

end CocycleCode

section StandardBorel

variable [StandardBorelSpace X]

/-- **The space of cocycles**: [the irreducible unitary cocycles of the orbit equivalence relation
form a standard Borel space](goal), for a measure-preserving Borel action of a countable group on a
standard Borel probability space. -/
theorem standardBorelSpace_irreducibleCocycle :
    StandardBorelSpace (IrreducibleCocycle (OrbitPair G) μ (FixedHilbert none)) := by
  obtain ⟨N, _, _, S, -⟩ := exists_signSystem G X
  have : Countable (N ⋊[S.act] G) := SemidirectProduct.equivProd.injective.countable
  have := standardBorelSpace_groupIrreducibleCode (N ⋊[S.act] G) none
  exact standardBorelSpace_of_measurableEmbedding (f := cocycleCode μ S)
    (MeasurableEmbedding.iff_comap_eq.mpr ⟨injective_cocycleCode S, comap_cocycleCode S,
      measurableSet_range_cocycleCode S⟩)

/-- **The upper bound**: for a measure-preserving Borel action of a countable group G on a standard
Borel probability space, [the equivalence of irreducible unitary cocycles of the orbit equivalence
relation reduces to the unitary dual of a countable group, and this group is amenable if G
is](goal). -/
theorem unitaryCocycle_exists_reduction : ∃ (K : Type) (_ : Group K) (_ : Countable K),
    (DiscreteGroupAmenable G → DiscreteGroupAmenable K) ∧ BorelReduces
      (IrreducibleCocycle.Equivalent (E := OrbitPair G) (μ := μ) (H := FixedHilbert none))
      (UnitaryDualEquivalent (G := K)) := by
  obtain ⟨N, _, _, S, hS⟩ := exists_signSystem G X
  exact ⟨N ⋊[S.act] G, inferInstance, SemidirectProduct.equivProd.injective.countable,
    fun hG ↦ (discreteGroupAmenable_of_locallyFinite
      (S.exists_finite_subgroup hS)).semidirectProduct hG S.act,
    unitaryCocycle_borelReduces_unitaryDual S⟩

end StandardBorel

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
