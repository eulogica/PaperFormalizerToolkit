module
public import Papers.PedersenFellMooreRanks.Helpers.CitedHereditary
public import Papers.PedersenFellMooreRanks.Helpers.CitedPrimitiveDual
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Local section comparisons
-/

public section

universe u

namespace Papers.PedersenFellMooreRanks


open Ordinal Set
open scoped CStarAlgebra
-- @env: S2
variable (A : Type u) [NonUnitalCStarAlgebra A]

-- @node: ordinalInfimum_mono
/-- If [each value of one ordinal-valued family is at most the corresponding value of another](hyp:h),
[the infimum of the first family is at most the infimum of the second](goal). -/
lemma ordinalInfimum_mono {ι : Type (u + 1)} {f g : ι → Ordinal.{u + 1}}
    (h : ∀ i, f i ≤ g i) : ordinalInfimum f ≤ ordinalInfimum g := by
  classical
  by_cases hι : Nonempty ι
  · simp only [ordinalInfimum, if_pos hι]
    haveI := hι
    exact_mod_cast (le_csInf (Set.range_nonempty g) (by
      rintro _ ⟨i, rfl⟩
      exact (csInf_le' (Set.mem_range_self i)).trans (h i)) : sInf (range f) ≤ sInf (range g))
  · simp only [ordinalInfimum, if_neg hι, le_refl]

-- @node: inf_pointSectionRank_le_fellRank
/-- If [the algebra is separable and of type I](hyp:hA), [the infimum of the ranks at a dual
point over all positive local sections is at most its point Fell rank](goal). -/
lemma inf_pointSectionRank_le_fellRank (hA : Assumptions.pin_26 A)
    (t : AlgebraDual.{u, u} A) :
    ordinalInfimum (fun s : PositiveLocalSection A t ↦
      pointRank s.weight ⟨t, s.data.2.2.1⟩) ≤ pointFellRank A hA t := by
  apply ordinalInfimum_mono
  intro s
  exact Ordinal.le_iSup (pointRank s.weight) ⟨t, s.data.2.2.1⟩

-- @node: pointRank_restrict_open
/-- If [a subset is open](hyp:hU), [restricting a natural-number weight to that subset
preserves the point rank at every point of the subset](goal). -/
lemma pointRank_restrict_open {X : Type*} [TopologicalSpace X] (w : X → ℕ)
    {U : Set X} (hU : IsOpen U) (x : U) :
    pointRank w x.1 = pointRank (fun y : U ↦ w y.1) x := by
  have hs (α) : weightStratum (fun y : U ↦ w y.1) α =
      Subtype.val ⁻¹' weightStratum w α := by
    simp only [weightStratum, weightDerivative_preimage_open w hU, preimage_sdiff]
  have ho : pointOrder w x.1 = pointOrder (fun y : U ↦ w y.1) x := by
    simp only [pointOrder, hs, mem_preimage]
  simp only [pointRank, ho]

-- @node: positiveLocalSection_preliminary_of_fellSpace
/-- Given [a Fell space structure on the algebra's dual](hyp:F), [the domain and weight of
every positive local section form a preliminary space](goal). -/
lemma positiveLocalSection_preliminary_of_fellSpace
    (F : FellSpace (AlgebraDual.{u, u} A)) {t : AlgebraDual.{u, u} A}
    (s : PositiveLocalSection A t) : PreliminarySpace s.U s.weight := by
  obtain ⟨hU, hw⟩ := s.data.2.2.2.2
  let FU := fellSpace_open F s.U s.data.2.1
  have heq : (fun x : s.U ↦ (s.weight x : ℕ∞)) =
      (fun x : s.U ↦ positiveElementWeight A s.algebra_domain s.element
        s.data.1.2.2 x.1) := by
    funext x
    exact ENat.natCast_toNat (ne_of_lt (s.data.2.2.2.1 x.1 x.2).2)
  refine ⟨⟨FU, ⟨?_⟩, ?_⟩⟩
  · rw [heq]
    exact hw.inequality
  · intro x
    exact ENat.toNat_pos (ne_of_gt (s.data.2.2.2.1 x.1 x.2).1)
      (ne_of_lt (s.data.2.2.2.1 x.1 x.2).2)

-- @node: sectionRank_shrink_le_pointRank
/-- If [a positive local section's domain and weight form a preliminary space](hyp:hpre),
[there is a positive local section at the same point whose space rank is at most the original
section's rank at that point](goal). -/
lemma sectionRank_shrink_le_pointRank {t : AlgebraDual.{u, u} A}
    (s : PositiveLocalSection A t) (hpre : PreliminarySpace s.U s.weight) :
    ∃ r : PositiveLocalSection A t,
      spaceRank r.weight ≤ pointRank s.weight ⟨t, s.data.2.2.1⟩ := by
  classical
  obtain ⟨V, hV, htV, hrank⟩ := exists_open_rank_eq_pointRank s.weight hpre
    ⟨t, s.data.2.2.1⟩ (mem_univ _)
  let W : Set (AlgebraDual.{u, u} A) := Subtype.val '' V
  have hW : IsOpen W := s.data.2.1.isOpenMap_subtype_val V hV
  have hWU : W ⊆ s.U := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have htW : t ∈ W := ⟨⟨t, s.data.2.2.1⟩, htV, rfl⟩
  let w : AlgebraDual.{u, u} A → ℕ := fun x ↦
    (positiveElementWeight A s.algebra_domain s.element s.data.1.2.2 x).toNat
  obtain ⟨hsecond, hw⟩ := s.data.2.2.2.2
  have : SecondCountableTopology s.U := hsecond
  have : SecondCountableTopology W :=
    (show Topology.IsEmbedding (fun x : W ↦ (⟨x.1, hWU x.2⟩ : s.U)) from
      Topology.IsEmbedding.subtypeVal.codRestrict _ _).secondCountableTopology
  let r : PositiveLocalSection A t :=
    ⟨s.algebra_domain, ⟨(W, s.data.1.2), hW, htW,
      (fun x hx ↦ s.data.2.2.2.1 x (hWU hx)),
      ⟨inferInstance, ⟨by
        intro z
        let f : W → s.U := fun x ↦ ⟨x.1, hWU x.2⟩
        have hf : Continuous f := by fun_prop
        let e : sequenceLimits W z ↪ sequenceLimits s.U (fun n ↦ f (z n)) :=
          ⟨fun x ↦ ⟨f x.1, (hf.tendsto x.1).comp x.2⟩,
            fun x y h ↦ Subtype.ext (Subtype.ext
              (congrArg (fun v : sequenceLimits s.U (fun n ↦ f (z n)) ↦ v.1.1) h))⟩
        apply le_trans ?_ (hw.inequality (fun n ↦ f (z n)))
        apply iSup_le
        intro E
        calc
          _ = ∑ x ∈ E.map e, positiveElementWeight A s.algebra_domain s.element
              s.data.1.2.2 x.1.1 := by rw [Finset.sum_map]; rfl
          _ ≤ _ := le_iSup (fun E : Finset (sequenceLimits s.U (fun n ↦ f (z n))) ↦
            ∑ x ∈ E, positiveElementWeight A s.algebra_domain s.element
              s.data.1.2.2 x.1.1) (E.map e)⟩⟩⟩⟩
  refine ⟨r, ?_⟩
  apply Ordinal.iSup_le
  intro y
  obtain ⟨z, hz, hzy⟩ := y.2
  have hyU : y.1 ∈ s.U := hWU y.2
  have hsrank := pointRank_restrict_open w s.data.2.1 (⟨y.1, hyU⟩ : s.U)
  have hrrank := pointRank_restrict_open w hW y
  have hzrank := pointRank_restrict_open s.weight hV (⟨z, hz⟩ : V)
  have hyz : (⟨y.1, hyU⟩ : s.U) = z := Subtype.ext hzy.symm
  change pointRank (fun x : W ↦ w x.1) y ≤ _
  rw [← hrrank]
  change pointRank w y.1 = pointRank s.weight ⟨y.1, hyU⟩ at hsrank
  rw [hsrank, hyz, hzrank, hrank]
  exact Ordinal.le_iSup (pointRank (fun x : V ↦ s.weight x.1)) ⟨z, hz⟩

-- @node: lem:frank-equivalent
/-- If [the algebra is separable and of type I](hyp:hA), [the point belongs to its dual](hyp:ht),
and [the separable type I weight assumption holds](hyp:hpin26), [the point Fell rank equals
the infimum of the ranks at that point over all positive local sections](goal). -/
lemma fellRank_eq_inf_pointSectionRank (hA : Assumptions.frank_equivalent_algebra A)
    (t : AlgebraDual.{u, u} A) (ht : Assumptions.frank_equivalent_point A t)
    (hpin26 : Assumptions.pin_26 A) :
    pointFellRank A hpin26 t = ordinalInfimum (fun s : PositiveLocalSection A t ↦
      pointRank s.weight ⟨t, s.data.2.2.1⟩) := by
  apply le_antisymm
  · classical
    by_cases hsec : Nonempty (PositiveLocalSection A t)
    · have hF : FellSpace (AlgebraDual.{u, u} A) := separableTypeIDual_is_fellSpace A hA
      simp only [pointFellRank, ordinalInfimum, if_pos hsec]
      apply WithTop.coe_le_coe.mpr
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨s, rfl⟩
      obtain ⟨r, hr⟩ := sectionRank_shrink_le_pointRank A s
        (positiveLocalSection_preliminary_of_fellSpace A hF s)
      exact (csInf_le' (Set.mem_range_self r)).trans hr
    · simp only [pointFellRank, ordinalInfimum, if_neg hsec, le_refl]
  · exact inf_pointSectionRank_le_fellRank A hpin26 t

-- @node: hereditaryRestriction_dimension
/-- If [a subalgebra is hereditary](hyp:hS), [its representation corresponds to the hereditary
restriction of an ambient representation](hyp:hrestriction), and [an element of the subalgebra
is positive in the ambient algebra](hyp:hb), [the represented element has the same closed-range
dimension in both representations](goal). -/
lemma hereditaryRestriction_dimension (S : NonUnitalStarSubalgebra ℂ A)
    [NonUnitalCStarAlgebra S] (π : HilbertRepresentation.{u, u} A)
    (σ : HilbertRepresentation.{u, u} S) (hS : IsHereditary A S)
    (hrestriction : HereditaryRestrictionCorresponds A S π σ)
    (b : S) (hb : IsPositive A b.1) :
    σ.closedRangeDimension b = π.closedRangeDimension b.1 := by
  obtain ⟨U, hU⟩ := hrestriction
  let V := hereditarySupport A S π
  have hV : IsClosed (V : Set π.H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace V := hV.completeSpace_coe
  let E : σ.H →ₗᵢ[ℂ] π.H := V.subtypeₗᵢ.comp U.toLinearIsometry
  have hmem (c : S) (x : π.H) : π.ρ c.1 x ∈ V := by
    apply Submodule.le_topologicalClosure
    exact Submodule.subset_span ⟨c, x, rfl⟩
  have hzero (x : π.H) (hx : x ∈ Vᗮ) : π.ρ b.1 x = 0 := by
    apply ext_inner_right ℂ
    intro y
    have hz := Submodule.inner_left_of_mem_orthogonal (hmem (star b) y) hx
    change inner ℂ x (π.ρ (star b.1) y) = 0 at hz
    simpa only [map_star,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_zero_left] using hz
  have hproject (x : π.H) : π.ρ b.1 (V.orthogonalProjectionOnto x).1 = π.ρ b.1 x := by
    have hz := hzero (x - (V.orthogonalProjectionOnto x).1)
      (V.sub_starProjection_mem_orthogonal x)
    exact (sub_eq_zero.mp (by simpa only [map_sub] using hz)).symm
  let P := LinearMap.range (σ.ρ b).toLinearMap
  let Q := LinearMap.range (π.ρ b.1).toLinearMap
  have hrange : P.map E.toLinearMap = Q := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨E z, hU b z⟩
    · rintro ⟨x, rfl⟩
      let z := U.symm (V.orthogonalProjectionOnto x)
      refine ⟨σ.ρ b z, ⟨z, rfl⟩, ?_⟩
      change (U (σ.ρ b z)).1 = π.ρ b.1 x
      rw [← hU b z]
      simpa only [z, U.apply_symm_apply] using hproject x
  have hclosure : P.topologicalClosure.map E.toLinearMap = Q.topologicalClosure := by
    apply SetLike.coe_injective
    simp only [Submodule.map_coe, Submodule.topologicalClosure_coe]
    change E '' closure (P : Set σ.H) = closure (Q : Set π.H)
    rw [← E.isometry.isClosedEmbedding.closure_image_eq]
    exact congrArg closure (congrArg (fun W : Submodule ℂ π.H ↦ (W : Set π.H)) hrange)
  let f : P.topologicalClosure →ₗ[ℂ] Q.topologicalClosure :=
    { toFun := fun x ↦ ⟨E x, by
        rw [← hclosure]
        exact ⟨x, x.2, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (E.map_add x y)
      map_smul' := fun c x ↦ Subtype.ext (E.map_smul c x) }
  apply hilbertDimension_eq_of_linearEquiv
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    apply Subtype.ext
    apply E.injective
    exact congrArg (fun z : Q.topologicalClosure ↦ (z : π.H)) h
  · intro y
    have hy : (y : π.H) ∈ P.topologicalClosure.map E.toLinearMap :=
      hclosure.symm ▸ y.2
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

-- @node: representedElement_isPositive
/-- If [an algebra element is positive](hyp:ha), [its image under any Hilbert space
representation is a positive operator](goal). -/
lemma representedElement_isPositive (π : HilbertRepresentation.{u, u} A)
    (a : A) (ha : IsPositive A a) : (π.ρ a).IsPositive := by
  obtain ⟨b, rfl⟩ := ha
  simpa only [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.mul_def] using
    ContinuousLinearMap.isPositive_adjoint_comp_self (π.ρ b)

-- @node: representationKernel_isHereditary
/-- If [a representation sends an element to zero](hyp:ha), [a second element is positive](hyp:hb),
and [the first minus the second is positive](hyp:hab), [the representation also sends the second
element to zero](goal). -/
lemma representationKernel_isHereditary (π : HilbertRepresentation.{u, u} A)
    (a b : A) (ha : π.ρ a = 0) (hb : IsPositive A b)
    (hab : IsPositive A (a - b)) : π.ρ b = 0 := by
  have hpos := (representedElement_isPositive A π b hb).toLinearMap
  have hneg := (representedElement_isPositive A π (a - b) hab).toLinearMap
  have hlo : (0 : π.H →ₗ[ℂ] π.H) ≤ (π.ρ b).toLinearMap :=
    (LinearMap.nonneg_iff_isPositive _).mpr hpos
  have hhi : (π.ρ b).toLinearMap ≤ 0 := by
    rw [LinearMap.le_def]
    simpa only [map_sub, ha, ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.toLinearMap_zero] using hneg
  exact ContinuousLinearMap.coe_injective (le_antisymm hhi hlo)

-- @node: idealOfDualSet_isHereditary
/-- [The ideal associated with any subset of the algebra's dual is a hereditary
subalgebra](goal). -/
lemma idealOfDualSet_isHereditary (U : Set (AlgebraDual.{u, u} A)) :
    IsHereditary A (idealAsSubalgebra (idealOfDualSet A U)) := by
  intro a b ha _ hb hab
  have hcarrier := Classical.choose_spec (idealOfDualSet_exists A U)
  change ((idealOfDualSet A U).ideal : Set A) = _ at hcarrier
  change a ∈ ((idealOfDualSet A U).ideal : Set A) at ha
  change b ∈ ((idealOfDualSet A U).ideal : Set A)
  rw [hcarrier] at ha ⊢
  intro q hq
  have hk : algebraKernel q = (Quotient.out q).1.kernel :=
    (congrArg algebraKernel (Quotient.out_eq q)).symm
  have haq := ha q hq
  rw [hk] at haq ⊢
  exact representationKernel_isHereditary A (Quotient.out q).1 a b haq hb hab

-- @node: sectionSubalgebra_generatesIdeal
/-- If [the algebra is separable and of type I](hyp:hA) and [the ideal associated with a local
section's domain is contained in the ideal generated by its positive element](hyp:hIdeal),
[the closed ideal generated by the section subalgebra equals the ideal associated with that
domain](goal). -/
lemma sectionSubalgebra_generatesIdeal (t : AlgebraDual.{u, u} A)
    (s : PositiveLocalSection A t) (hA : Assumptions.equivalent_subalgebra_algebra A)
    (hIdeal : (idealOfDualSet A s.U).ideal ≤ (elementIdeal A s.element).ideal) :
    (generatedClosedIdeal A (localSectionSubalgebra A s : Set A)).ideal =
      (idealOfDualSet A s.U).ideal := by
  obtain ⟨e, hcarrier, hgenerated, _⟩ := blackadarHereditaryIdealCorrespondenceStatement A hA t s
  let I := idealOfDualSet A s.U
  let J := e.symm ⟨I, hIdeal⟩
  have heJ : e J = ⟨I, hIdeal⟩ := e.apply_symm_apply _
  have hJ : Subtype.val '' (J.ideal : Set (hereditarySubalgebra A s.element)) =
      (localSectionSubalgebra A s : Set A) := by
    rw [hcarrier J, heJ]
    ext b
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨hc, c.2⟩
    · rintro ⟨hbI, hbH⟩
      exact ⟨⟨b, hbH⟩, hbI, rfl⟩
  have hg := hgenerated J
  rw [heJ, hJ] at hg
  exact hg.symm

-- @node: algebra_nontrivial_of_irreducibleRepresentation
/-- Given [an irreducible Hilbert space representation of an algebra](hyp:π), [the algebra
has at least two distinct elements](goal). -/
lemma algebra_nontrivial_of_irreducibleRepresentation
    (π : IrreducibleHilbertRepresentation.{u, u} A) : Nontrivial A := by
  classical
  by_contra h
  have : Subsingleton A := not_nontrivial_iff_subsingleton.mp h
  have : Nontrivial π.1.H := π.2.1
  have hzero (a : A) : π.1.ρ a = 0 := by
    rw [Subsingleton.elim a 0, map_zero]
  have hd := π.1.nondegenerate
  simp only [hzero, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero,
    iSup_const] at hd
  have hclosed : (⊥ : Submodule ℂ π.1.H).topologicalClosure = ⊥ := by
    apply SetLike.coe_injective
    change closure ({0} : Set π.1.H) = {0}
    exact closure_singleton
  rw [hclosed] at hd
  exact bot_ne_top hd

-- @node: hereditarySupport_le_closedRange
/-- If [an element is positive](hyp:ha) and [a subalgebra lies in its generated hereditary
subalgebra](hyp:hS), [the support of that subalgebra in any representation is contained in
the closed range of the represented positive element](goal). -/
lemma hereditarySupport_le_closedRange (S : NonUnitalStarSubalgebra ℂ A)
    (π : HilbertRepresentation.{u, u} A) (a : A) (ha : IsPositive A a)
    (hS : S ≤ hereditarySubalgebra A a) :
    hereditarySupport A S π ≤ (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure := by
  let R := (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure
  have hmem (b : S) (ξ : π.H) : π.ρ b.1 ξ ∈ R := by
    have hb : b.1 ∈ closure (range (fun x : A ↦ a * x * a)) := by
      rw [← hereditarySubalgebra_carrier A a ha]
      exact hS b.2
    have hc : Continuous (fun c : A ↦ π.ρ c ξ) := by
      have hρ : Continuous π.ρ := map_continuous π.ρ
      fun_prop
    have hclosed : IsClosed {c : A | π.ρ c ξ ∈ R} :=
      (Submodule.isClosed_topologicalClosure _).preimage hc
    apply closure_minimal ?_ hclosed hb
    rintro _ ⟨x, rfl⟩
    apply Submodule.le_topologicalClosure
    refine ⟨π.ρ x (π.ρ a ξ), ?_⟩
    simp only [map_mul, mul_apply_eq_comp]
    rfl
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨b, ξ, rfl⟩
    exact hmem b ξ
  · exact Submodule.isClosed_topologicalClosure _

-- @node: hereditaryRestriction_dimension_of_support_eq
/-- If [a representation of a subalgebra corresponds to the hereditary restriction of an
ambient representation](hyp:hrestriction) and [the subalgebra's support equals the closed range
of a represented element](hyp:hsupport), [the restricted representation's Hilbert space
dimension equals that element's closed-range dimension](goal). -/
lemma hereditaryRestriction_dimension_of_support_eq (S : NonUnitalStarSubalgebra ℂ A)
    [NonUnitalCStarAlgebra S] (π : HilbertRepresentation.{u, u} A)
    (σ : HilbertRepresentation.{u, u} S) (a : A)
    (hrestriction : HereditaryRestrictionCorresponds A S π σ)
    (hsupport : hereditarySupport A S π =
      (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure) :
    HilbertRepresentation.hilbertDimension σ.H = π.closedRangeDimension a := by
  obtain ⟨U, _⟩ := hrestriction
  have hd := hilbertDimension_eq_of_linearEquiv U.toLinearEquiv
  rw [hsupport] at hd
  exact hd

-- @node: positive_closedRange_square
/-- If [an algebra element is positive](hyp:ha), [its square and the element itself have
the same closed range under any Hilbert space representation](goal). -/
lemma positive_closedRange_square (π : HilbertRepresentation.{u, u} A)
    (a : A) (ha : IsPositive A a) :
    (LinearMap.range (π.ρ (a * a)).toLinearMap).topologicalClosure =
      (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure := by
  have hstar : star a = a := by
    obtain ⟨b, rfl⟩ := ha
    simp only [star_mul, star_star]
  have hself : ContinuousLinearMap.adjoint (π.ρ a) = π.ρ a := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, hstar]
  have hsquare : ContinuousLinearMap.adjoint (π.ρ (a * a)) = π.ρ (a * a) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_mul, hstar]
  have hker : (π.ρ (a * a)).ker = (π.ρ a).ker := by
    rw [map_mul]
    change ((π.ρ a).comp (π.ρ a)).ker = (π.ρ a).ker
    simpa only [hself] using (π.ρ a).ker_adjoint_comp_self
  calc
    (LinearMap.range (π.ρ (a * a)).toLinearMap).topologicalClosure =
        (π.ρ (a * a)).kerᗮ := by
      simpa only [hsquare] using (π.ρ (a * a)).orthogonal_ker.symm
    _ = (π.ρ a).kerᗮ := congrArg Submodule.orthogonal hker
    _ = (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure := by
      simpa only [hself] using (π.ρ a).orthogonal_ker

-- @node: sectionSubalgebra_sandwich_mem
/-- If [an element belongs to the ideal associated with a positive local section's domain](hyp:hb),
[multiplying it on both sides by the section's positive element gives an element of the section
subalgebra](goal). -/
lemma sectionSubalgebra_sandwich_mem {t : AlgebraDual.{u, u} A}
    (s : PositiveLocalSection A t) (b : A) (hb : b ∈ (idealOfDualSet A s.U).ideal) :
    s.element * b * s.element ∈ localSectionSubalgebra A s := by
  constructor
  · exact (idealOfDualSet A s.U).ideal.mul_mem_right _ _
      ((idealOfDualSet A s.U).ideal.mul_mem_left _ _ hb)
  · rw [hereditarySubalgebra_carrier A s.element s.data.1.2.2]
    exact subset_closure ⟨b, rfl⟩

-- @node: lem:equivalent-subalgebra
/-- If [the algebra is separable and of type I](hyp:hA) and [the separable type I weight
assumption holds](hyp:hpin26), [there is a homeomorphism from the section subalgebra's dual
onto the section's domain that identifies representation dimension with positive-element weight
and matches the corresponding representations by hereditary restriction](goal). -/
lemma sectionSubalgebra_weightedDual (t : AlgebraDual.{u, u} A) (s : PositiveLocalSection A t)
    (hA : Assumptions.equivalent_subalgebra_algebra A)
    (hpin26 : Assumptions.pin_26 A) :
    ∃ e : AlgebraDual.{u, u} (localSectionSubalgebra A s) ≃ₜ s.U,
      (∀ q, algebraDimension (localSectionSubalgebra A s) q = -- @realizes w_B(dimension weight)
        positiveElementWeight A hpin26 s.element s.data.1.2.2 (e q).1) ∧
      (∀ q, HereditaryRestrictionCorresponds A (localSectionSubalgebra A s)
        (Quotient.out (e q).1).1 (Quotient.out q).1) := by
  have hHereditaryGenerated := blackadarHereditaryGeneratedStatement A hA t s
  have hIdeal : (idealOfDualSet A s.U).ideal ≤ (elementIdeal A s.element).ideal := by
    intro b hb
    have hU : ((idealOfDualSet A s.U).ideal : Set A) =
        {b | ∀ q : AlgebraDual.{u, u} A, q ∉ s.U → b ∈ algebraKernel q} :=
      Classical.choose_spec (idealOfDualSet_exists A s.U)
    have hbU : ∀ q : AlgebraDual.{u, u} A, q ∉ s.U → b ∈ algebraKernel q := by
      change b ∈ ((idealOfDualSet A s.U).ideal : Set A) at hb
      rw [hU] at hb
      simpa only [Set.mem_ofPred_eq] using hb
    have haJ : s.element ∈ (elementIdeal A s.element).ideal := by
      change s.element ∈ (generatedClosedIdeal A {s.element}).ideal
      apply (Classical.choose_spec
        (generatedClosedIdeal_exists A ({s.element} : Set A)) s.element).mpr
      intro J hJ
      exact hJ (by simp)
    apply (blackadarClosedIdealHullKernelStatement A (elementIdeal A s.element) b).mpr
    intro q hJq
    have hqA : s.element ∈ algebraKernel q := hJq haJ
    have hker : algebraKernel q = (Quotient.out q).1.kernel :=
      (congrArg algebraKernel (Quotient.out_eq q)).symm
    rw [hker] at hqA
    change (Quotient.out q).1.ρ s.element = 0 at hqA
    have hρzero := hqA
    have hWeightZero : positiveElementWeight A hpin26 s.element s.data.1.2.2 q = 0 := by
      rw [← Quotient.out_eq q,
        positiveElementWeight_eq A hpin26 s.element s.data.1.2.2 (Quotient.out q)]
      apply le_antisymm
      · apply not_lt.mp
        rw [HilbertRepresentation.closedRangeDimension_pos_iff_nonzero]
        exact fun h => h hρzero
      · exact bot_le
    have hqNotU : q ∉ s.U := by
      intro hqU
      have hpos := (s.data.2.2.2.1 q hqU).1
      change 0 < positiveElementWeight A hpin26 s.element s.data.1.2.2 q at hpos
      rw [hWeightZero] at hpos
      exact (lt_irrefl 0) hpos
    exact hbU q hqNotU
  have hHereditary : IsHereditary A (localSectionSubalgebra A s) := by
    intro a b ha hapos hb hab
    exact ⟨idealOfDualSet_isHereditary A s.U a b ha.1 hapos hb hab,
      hHereditaryGenerated.2.1 a b ha.2 hapos hb hab⟩
  have hGenerated : (generatedClosedIdeal A (localSectionSubalgebra A s : Set A)).ideal =
      (idealOfDualSet A s.U).ideal :=
    sectionSubalgebra_generatesIdeal A t s hA hIdeal
  have hNonzero : Nontrivial (localSectionSubalgebra A s) := by
    have hπ : Assumptions.pin_25 A s (Quotient.out t) := by
      change Quotient.mk _ (Quotient.out t) ∈ s.U
      rw [Quotient.out_eq]
      exact s.data.2.2.1
    obtain ⟨_, σ, _⟩ :=
      murphyHereditaryRepresentationStatement A hpin26 t s hHereditary (Quotient.out t) hπ
    exact algebra_nontrivial_of_irreducibleRepresentation (localSectionSubalgebra A s) σ
  obtain ⟨e, he⟩ := murphyHereditaryDualStatement A hpin26 t s hNonzero hHereditary hGenerated
  refine ⟨e, ?_, he⟩
  intro q
  let π := Quotient.out (e q).1
  have hπ : Assumptions.pin_25 A s π := by
    change Quotient.mk _ (Quotient.out (e q).1) ∈ s.U
    rw [Quotient.out_eq]
    exact (e q).2
  obtain ⟨hClosed, σ, hσ⟩ :=
    murphyHereditaryRepresentationStatement A hpin26 t s hHereditary π hπ
  have hSupport_le : hereditarySupport A (localSectionSubalgebra A s) π.1 ≤
      (LinearMap.range (π.1.ρ s.element).toLinearMap).topologicalClosure :=
    hereditarySupport_le_closedRange A _ π.1 s.element s.data.1.2.2
      (fun _ hb ↦ hb.2)
  have hRange_le : (LinearMap.range (π.1.ρ s.element).toLinearMap).topologicalClosure ≤
      hereditarySupport A (localSectionSubalgebra A s) π.1 := by
    have hApprox : ∃ approx : ℕ → A,
        (∀ n, approx n ∈ (idealOfDualSet A s.U).ideal) ∧
        ∀ ξ : π.1.H, Filter.Tendsto
          (fun n ↦ π.1.ρ (s.element * approx n * s.element) ξ) Filter.atTop
          (nhds (π.1.ρ (s.element * s.element) ξ)) := by
        classical
        let I := idealOfDualSet A s.U
        let S := idealAsSubalgebra I
        have : TopologicalSpace.SeparableSpace A := hA.1
        have : SecondCountableTopology A := inferInstance
        have : SecondCountableTopology S := inferInstance
        have hSsep : TopologicalSpace.SeparableSpace S := inferInstance
        letI : PartialOrder S := CStarAlgebra.spectralOrder S
        letI : StarOrderedRing S := CStarAlgebra.spectralOrderedRing S
        obtain ⟨e, hepos, henorm, heapprox⟩ :=
          exists_sequential_approximateUnit (B := S)
        let Q := hereditaryAlgebraicSupport A S π.1
        let V := hereditarySupport A S π.1
        have hBS : localSectionSubalgebra A s ≤ S := by
          intro b hb
          exact hb.1
        have hBsupport : hereditarySupport A (localSectionSubalgebra A s) π.1 ≤ V := by
          unfold hereditarySupport
          apply Submodule.topologicalClosure_mono
          apply Submodule.span_mono
          rintro _ ⟨b, η, rfl⟩
          exact ⟨⟨b.1, hBS b.2⟩, η, rfl⟩
        have hQinvariant (a : A) :
            Q ∈ Module.End.invtSubmodule (π.1.ρ a).toLinearMap := by
          rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
          intro ξ hξ
          induction hξ using Submodule.span_induction with
          | mem ξ hξ =>
              obtain ⟨b, η, rfl⟩ := hξ
              apply Submodule.subset_span
              refine ⟨⟨a * b.1, I.ideal.mul_mem_left _ _ b.2⟩, η, ?_⟩
              change π.1.ρ (a * b.1) η = π.1.ρ a (π.1.ρ b.1 η)
              rw [map_mul, mul_apply_eq_comp]
          | zero => simp
          | add ξ ζ hξ hζ ihξ ihζ =>
              simpa only [map_add] using Q.add_mem ihξ ihζ
          | smul c ξ hξ ihξ =>
              simpa only [map_smul] using Q.smul_mem c ihξ
        have hVclosed : IsClosed (V : Set π.1.H) :=
          Submodule.isClosed_topologicalClosure _
        have hVinvariant : π.1.IsInvariant V := by
          intro a ξ hξ
          exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
            (Submodule.topologicalClosure_mem_invtSubmodule (hQinvariant a)) ξ hξ
        obtain ⟨U, _hU⟩ := hσ
        haveI : Nontrivial σ.1.H := σ.2.1
        have hBnontrivial : Nontrivial (hereditarySupport A
            (localSectionSubalgebra A s) π.1) := by
          obtain ⟨ξ, η, hξη⟩ := exists_pair_ne σ.1.H
          exact ⟨U ξ, U η, fun h ↦ hξη (U.injective h)⟩
        have hBne : hereditarySupport A (localSectionSubalgebra A s) π.1 ≠ ⊥ :=
          (Submodule.nontrivial_iff_ne_bot).mp hBnontrivial
        have hVne : V ≠ ⊥ := by
          intro hVbot
          apply hBne
          rw [hVbot] at hBsupport
          exact le_antisymm hBsupport bot_le
        have hVtop : V = ⊤ := by
          rcases π.2.2 V hVclosed hVinvariant with hbot | htop
          · exact False.elim (hVne hbot)
          · exact htop
        have hQtop : Q.topologicalClosure = ⊤ := by
          change V = ⊤
          exact hVtop
        have hQdense : Dense (Q : Set π.1.H) :=
          Submodule.dense_iff_topologicalClosure_eq_top.mpr hQtop
        have hgen (b : S) (η : π.1.H) :
            Filter.Tendsto
              (fun n ↦ π.1.ρ (e n).1 (π.1.ρ b.1 η)) Filter.atTop
              (nhds (π.1.ρ b.1 η)) := by
          have hf : Continuous (fun c : S ↦ π.1.ρ c.1 η) := by
            have hρ : Continuous π.1.ρ := map_continuous π.1.ρ
            fun_prop
          have ht : Filter.Tendsto
              (fun n ↦ π.1.ρ (e n * b).1 η) Filter.atTop
              (nhds (π.1.ρ b.1 η)) :=
            (hf.continuousAt (x := b)).tendsto.comp (heapprox b).1
          have hEq : (fun n ↦ π.1.ρ (e n * b).1 η) =
              (fun n ↦ π.1.ρ (e n).1 (π.1.ρ b.1 η)) := by
            funext n
            change π.1.ρ ((e n).1 * b.1) η = π.1.ρ (e n).1 (π.1.ρ b.1 η)
            rw [map_mul, mul_apply_eq_comp]
          rw [← hEq]
          exact ht
        have hQtendsto (η : π.1.H) (hη : η ∈ Q) :
            Filter.Tendsto (fun n ↦ π.1.ρ (e n).1 η) Filter.atTop (nhds η) := by
          induction hη using Submodule.span_induction with
          | mem η hη =>
              obtain ⟨b, ζ, rfl⟩ := hη
              exact hgen b ζ
          | zero =>
              simpa using (tendsto_const_nhds :
                Filter.Tendsto (fun _ : ℕ ↦ (0 : π.1.H)) Filter.atTop (nhds 0))
          | add η ζ hη hζ hηlim hζlim =>
              simpa only [map_add] using hηlim.add hζlim
          | smul c η hη hηlim =>
              simpa only [map_smul] using hηlim.const_smul c
        have hQclosure_tendsto (η : π.1.H) (hη : η ∈ Q.topologicalClosure) :
            Filter.Tendsto (fun n ↦ π.1.ρ (e n).1 η) Filter.atTop (nhds η) := by
          change η ∈ closure (Q : Set π.1.H) at hη
          apply Metric.tendsto_nhds.mpr
          intro ε hε
          obtain ⟨ζ, hζQ, hζdist⟩ :=
            (Metric.mem_closure_iff.mp hη) (ε / 4) (by positivity)
          have hζnorm : ‖η - ζ‖ < ε / 4 := by
            simpa only [dist_eq_norm] using hζdist
          have hζlim := hQtendsto ζ hζQ
          have hev := (Metric.tendsto_nhds.mp hζlim) (ε / 4) (by positivity)
          have hev' : ∀ᶠ n in Filter.atTop, ‖π.1.ρ (e n).1 ζ - ζ‖ < ε / 4 := by
            simpa only [dist_eq_norm] using hev
          filter_upwards [hev'] with n hn
          have hnorm : ‖π.1.ρ (e n).1‖ ≤ 1 := by
            exact (NonUnitalStarAlgHom.norm_apply_le π.1.ρ (e n).1).trans
              (by simpa using henorm n)
          have hfirst : ‖π.1.ρ (e n).1 (η - ζ)‖ ≤ ‖η - ζ‖ := by
            calc
              ‖π.1.ρ (e n).1 (η - ζ)‖ ≤
                  ‖π.1.ρ (e n).1‖ * ‖η - ζ‖ := (π.1.ρ (e n).1).le_opNorm _
              _ ≤ 1 * ‖η - ζ‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
              _ = ‖η - ζ‖ := one_mul _
          calc
            dist (π.1.ρ (e n).1 η) η = ‖π.1.ρ (e n).1 η - η‖ := dist_eq_norm _ _
            _ =
                ‖π.1.ρ (e n).1 (η - ζ) +
                  (π.1.ρ (e n).1 ζ - ζ) + (ζ - η)‖ := by
                    congr 1
                    simp only [map_sub]
                    abel
            _ ≤ ‖π.1.ρ (e n).1 (η - ζ)‖ +
                  ‖π.1.ρ (e n).1 ζ - ζ‖ + ‖ζ - η‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            _ ≤ ‖η - ζ‖ + ‖π.1.ρ (e n).1 ζ - ζ‖ + ‖ζ - η‖ := by gcongr
            _ < ε := by rw [norm_sub_rev ζ η]; linarith
        refine ⟨fun n ↦ (e n).1, ?_, ?_⟩
        · intro n
          exact (e n).2
        · intro ξ
          have hξ : π.1.ρ s.element ξ ∈ Q.topologicalClosure := by
            rw [hQtop]
            simp
          have hstrong := hQclosure_tendsto (π.1.ρ s.element ξ) hξ
          have hpost : Filter.Tendsto
              (fun n ↦ π.1.ρ s.element (π.1.ρ (e n).1 (π.1.ρ s.element ξ)))
              Filter.atTop (nhds (π.1.ρ s.element (π.1.ρ s.element ξ))) :=
            (π.1.ρ s.element).continuous.continuousAt.tendsto.comp hstrong
          simpa only [map_mul, mul_apply_eq_comp] using hpost
    obtain ⟨approx, hApprox_mem, hlim⟩ := hApprox
    rw [← positive_closedRange_square A π.1 s.element s.data.1.2.2]
    apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨ξ, rfl⟩
      apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hlim ξ)
      exact Filter.Eventually.of_forall fun n ↦ Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨⟨s.element * approx n * s.element,
          sectionSubalgebra_sandwich_mem A s (approx n) (hApprox_mem n)⟩, ξ, rfl⟩)
    · exact Submodule.isClosed_topologicalClosure _
  exact hereditaryRestriction_dimension_of_support_eq A _ π.1 (Quotient.out q).1 s.element
    (he q) (le_antisymm hSupport_le hRange_le)


end Papers.PedersenFellMooreRanks
