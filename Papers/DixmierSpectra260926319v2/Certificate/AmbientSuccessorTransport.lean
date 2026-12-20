module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientRestriction
public import Papers.DixmierSpectra260926319v2.Certificate.CantorFiberProbability

/-!
# Transport from the retained residual to the whole quotient

Inclusion of the saturated residual induces the exact quotient embedding.
It sends a local increment to a measurable ambient piece, identifies
the two new residuals, and keeps the representatives of the sampler.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  (P : BorelQuotientPresentation X) (H : Set (Quotient P.relation)) (hH : MeasurableSet H)

local notation "Pᵣ" => P.restrict (P.measurable_quotientMap hH.compl)

/-- The standard classwise inclusion of the old residual into the whole
presentation. -/
noncomputable def residualInclusion :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) :=
      (P.measurable_quotientMap hH.compl).standardBorel
    ClasswiseBorelEmbedding Pᵣ P := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) :=
    (P.measurable_quotientMap hH.compl).standardBorel
  apply P.restrictEmbedding (P.measurable_quotientMap hH.compl)
  intro x y hxy hx
  change P.quotientMap y ∈ Hᶜ
  rw [← P.quotientMap_eq_iff.mpr hxy]
  exact hx

theorem residualInclusion_range :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) :=
      (P.measurable_quotientMap hH.compl).standardBorel
    range (residualInclusion P H hH).map = Hᶜ := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) :=
    (P.measurable_quotientMap hH.compl).standardBorel
  unfold residualInclusion
  rw [P.range_restrictEmbedding]
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hq
    obtain ⟨x, rfl⟩ := P.quotientMap_surjective q
    exact ⟨x, hq, rfl⟩

theorem residualInclusion_map_quotientMap
    (x : (P.quotientMap ⁻¹' Hᶜ : Set X)) :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) :=
      (P.measurable_quotientMap hH.compl).standardBorel
    (residualInclusion P H hH).map ((Pᵣ).quotientMap x) = P.quotientMap x.val := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) :=
    (P.measurable_quotientMap hH.compl).standardBorel
  exact P.restrictMap_quotientMap (P.measurable_quotientMap hH.compl) x

local notation "i" => residualInclusion P H hH

/-- Transport a measurable increment, its reduction and its sampler to
the whole presentation, and identify the new residual by a measurable
equivalence with the exact ambient quotient values. -/
theorem liftActiveIncrementToAmbient
    {D : Type*} [MeasurableSpace D] :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) :=
      (P.measurable_quotientMap hH.compl).standardBorel
    ∀ (M : Set (Quotient (Pᵣ).relation)) (hM : MeasurableSet M)
      (f : ((Pᵣ).quotientMap ⁻¹' M : Set (P.quotientMap ⁻¹' Hᶜ : Set X)) → ℕ → Bool)
      (hf : Measurable f)
      (hReduce : ∀ u v, (Pᵣ).relation.r u.val v.val ↔ beckerKechrisE0 (f u) (f v))
      (κ : D × (ℕ → Bool) → ((Pᵣ).quotientMap ⁻¹' M : Set (P.quotientMap ⁻¹' Hᶜ : Set X)))
      (hκ : Measurable κ),
    let L := (i).map '' M
    MeasurableSet L ∧ Disjoint H L ∧
    (∃ f' : (P.quotientMap ⁻¹' L : Set X) → ℕ → Bool,
      Measurable f' ∧ ∀ x y, P.relation.r x.val y.val ↔ beckerKechrisE0 (f' x) (f' y)) ∧
    (∃ e : (Mᶜ : Set (Quotient (Pᵣ).relation)) ≃ᵐ ((H ∪ L)ᶜ : Set (Quotient P.relation)),
      ∀ q, (e q).val = (i).map q.val) ∧
    ∃ κ' : D × (ℕ → Bool) → (P.quotientMap ⁻¹' L : Set X),
      Measurable κ' ∧ ∀ z, (κ' z).val = (κ z).val.val := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) :=
    (P.measurable_quotientMap hH.compl).standardBorel
  intro M hM f hf hReduce κ hκ
  let L := (i).map '' M
  have hRange := residualInclusion_range P H hH
  have hOutside (q : Quotient (Pᵣ).relation) : (i).map q ∈ Hᶜ := by
    exact (le_of_eq hRange) (mem_range_self q)
  have hL : MeasurableSet L := (i).map_embedding.measurableSet_image.mpr hM
  have hDisjoint : Disjoint H L := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨q, _, rfl⟩
    exact hOutside q hx
  let enter (x : (P.quotientMap ⁻¹' L : Set X)) : (P.quotientMap ⁻¹' Hᶜ : Set X) :=
    ⟨x.val, by
      obtain ⟨q, _, hq⟩ := x.property
      have h : (i).map q ∈ Hᶜ := hOutside q
      change P.quotientMap x.val ∈ Hᶜ
      rw [← hq]
      exact h⟩
  have hEnter : Measurable enter := measurable_subtype_coe.subtype_mk
  have hEnterM (x : (P.quotientMap ⁻¹' L : Set X)) : (Pᵣ).quotientMap (enter x) ∈ M := by
    obtain ⟨q, hq, hEq⟩ := x.property
    have hq' : (i).map q = (i).map ((Pᵣ).quotientMap (enter x)) :=
      hEq.trans (residualInclusion_map_quotientMap P H hH (enter x)).symm
    exact (i).map_embedding.injective hq' ▸ hq
  let enterM (x : (P.quotientMap ⁻¹' L : Set X)) :
      ((Pᵣ).quotientMap ⁻¹' M : Set (P.quotientMap ⁻¹' Hᶜ : Set X)) :=
    ⟨enter x, hEnterM x⟩
  have hEnterMeas : Measurable enterM := hEnter.subtype_mk
  let g (q : (Mᶜ : Set (Quotient (Pᵣ).relation))) : ((H ∪ L)ᶜ : Set (Quotient P.relation)) :=
    ⟨(i).map q.val, by
      rintro (h | ⟨y, hy, hEq⟩)
      · exact hOutside q.val h
      · exact q.property ((i).map_embedding.injective hEq ▸ hy)⟩
  have hG : MeasurableEmbedding g := by
    refine ⟨fun _ _ he => Subtype.ext ((i).map_embedding.injective (congrArg Subtype.val he)),
      ((i).map_embedding.measurable.comp measurable_subtype_coe).subtype_mk, ?_⟩
    intro A hA
    apply (MeasurableEmbedding.subtype_coe (hH.union hL).compl).measurableSet_image.mp
    rw [← image_comp]
    exact ((i).map_embedding.comp (MeasurableEmbedding.subtype_coe hM.compl)).measurableSet_image.mpr hA
  have hSurj : Function.Surjective g := by
    intro y
    have hY : y.val ∈ Hᶜ := fun hy => y.property (Or.inl hy)
    obtain ⟨q, hq⟩ := hRange.symm ▸ hY
    have hqOut : q ∉ M := fun hm => y.property (Or.inr ⟨q, hm, hq⟩)
    exact ⟨⟨q, hqOut⟩, Subtype.ext hq⟩
  let e₀ := Equiv.ofBijective g ⟨hG.injective, hSurj⟩
  have hInv : Measurable e₀.symm := hG.measurable_comp_iff.mp
    (show Measurable (g ∘ e₀.symm) from by
      have he : g ∘ e₀.symm = id := funext e₀.apply_symm_apply
      rw [he]
      exact measurable_id)
  let e : (Mᶜ : Set (Quotient (Pᵣ).relation)) ≃ᵐ ((H ∪ L)ᶜ : Set (Quotient P.relation)) :=
    { toEquiv := e₀, measurable_toFun := hG.measurable, measurable_invFun := hInv }
  let κ' (z : D × (ℕ → Bool)) : (P.quotientMap ⁻¹' L : Set X) :=
    ⟨(κ z).val.val, ⟨(Pᵣ).quotientMap (κ z).val, (κ z).property,
      residualInclusion_map_quotientMap P H hH (κ z).val⟩⟩
  refine ⟨hL, hDisjoint, ⟨f ∘ enterM, hf.comp hEnterMeas, ?_⟩, ⟨e, fun _ => rfl⟩,
    κ', (measurable_subtype_coe.comp (measurable_subtype_coe.comp hκ)).subtype_mk, fun _ => rfl⟩
  intro x y
  exact (P.restrict_rel_iff _ (enter x) (enter y)).symm.trans (hReduce (enterM x) (enterM y))

end Papers.DixmierSpectra260926319v2.Certificate
