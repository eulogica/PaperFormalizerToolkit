module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCodeEquivalence
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseRepresentedMatrixAverage
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseTraceAveraging
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseVariableDimension

/-!
# Collapse for target algebras with an averaging

Let a countable group with property (T) act ergodically and preserve a probability measure. If the
separable unital C*-algebra D has an averaging, every Borel map from the space to the irreducible
representations of D, or to its pure states, that sends orbits to equivalence classes is constant
up to equivalence on a conull set.

The averaging gives the measurable, natural and trace-preserving fields of the collapse theorem.
Pure states are coded by representations on fixed Hilbert spaces, one for each countable dimension.
These are moved to the universe of D by reindexing the standard basis.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Filter
open scoped Topology
open Toolkit.Foundations.Operator.Schatten
open Toolkit.Tricks.Analysis.Normed
open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2IrreducibleRepresentationGDelta

universe u v w t

/-- [An irreducible unital representation](hyp:hπ) [is irreducible as a representation of the
nonunital algebra](goal). -/
theorem fixedCollapseRepresentation_isIrreducible {D H : Type u} [CStarAlgebra D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H]
    [Nontrivial H] {π : RepOn D H} (hπ : IsIrreducibleRep π) :
    (fixedCollapseRepresentation π.toNonUnitalStarAlgHom).IsIrreducible := by
  refine ⟨⟨1, (map_one π).trans_ne one_ne_zero⟩, fun K hK ↦ ?_⟩
  rcases hπ K.toSubmodule K.isClosed fun a x hx ↦ hK a x hx with hBot | hTop
  · exact Or.inl (ClosedSubmodule.toSubmodule_injective
      (by simpa only [ClosedSubmodule.toSubmodule_bot] using hBot))
  · exact Or.inr (ClosedSubmodule.toSubmodule_injective
      (by simpa only [ClosedSubmodule.toSubmodule_top] using hTop))

variable {Γ : Type v} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [StandardBorelSpace Γ]
variable {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul Γ X μ]

/-- **Collapse for fields of representations.** Let [D have an averaging](hyp:hD), and let a
[property (T)](hyp:hT) group act ergodically and [preserve the probability](hyp:hPreserving). For
[a Borel field of irreducible representations of D](hyp:hIrred,hBorel) that [sends orbits to
equivalence classes](hyp:hOrbit), [almost all representations are equivalent to one of
them](goal). -/
theorem ae_equivalent_of_averaging_representation_field
    {ι : Type t} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Encodable ι] [Nonempty ι]
    {D : Type u} [CStarAlgebra D] [SeparableSpace D] (hD : HasTraceAveraging D)
    {H : ι → Type u} [∀ d, NormedAddCommGroup (H d)] [∀ d, InnerProductSpace ℂ (H d)]
    [∀ d, CompleteSpace (H d)] [∀ d, SecondCountableTopology (H d)] [∀ d, Nontrivial (H d)]
    (dimension : X → ι) (hDimension : Measurable dimension)
    (hInvariant : ∀ (g : Γ) (x : X), dimension (g • x) = dimension x)
    (π : ∀ d, collapseDimensionSubMulAction dimension hInvariant d → RepOn D (H d))
    (hIrred : ∀ d x, IsIrreducibleRep (π d x))
    (hBorel : ∀ d a v, @Measurable (collapseDimensionSubMulAction dimension hInvariant d) (H d)
      inferInstance (borel (H d)) (fun x => π d x a v))
    (hT : DiscretePropertyT.{v, max u w} Γ)
    (hAction : Measurable (fun z : Γ × X => z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ)
    (hOrbit : ∀ d (g : Γ) (x : collapseDimensionSubMulAction dimension hInvariant d),
      ∃ U : H d ≃ₗᵢ[ℂ] H d, ∀ a v, U (π d x a v) = π d (g • x) a (U v)) :
    ∃ d, ∃ x₀ : collapseDimensionSubMulAction dimension hInvariant d,
      ∀ᵐ x ∂μ, ∃ hx : dimension x = d, ∃ W : H d ≃ₗᵢ[ℂ] H d,
        ∀ (a : D) (v : H d), W (π d ⟨x, hx⟩ a v) = π d x₀ a (W v) := by
  obtain ⟨N, b, hb, hMix⟩ := hD
  choose e he using fun d ↦ exists_norm_eq (H d) zero_le_one
  refine ae_equivalent_of_natural_averaging (H := H) dimension hDimension hInvariant
    (fun d x ↦ (π d x).toNonUnitalStarAlgHom)
    (fun d x ↦ fixedCollapseRepresentation_isIrreducible (hIrred d x))
    hBorel hT hAction hPreserving hOrbit e he
    (fun d n x ↦ traceFiniteMatrixAverage 1 fun j ↦ π d x (b n j)) ?_ ?_ ?_ ?_ ?_
  · exact fun d n ↦ measurable_traceFiniteMatrixAverage_rankOne 1 _ (he d)
      fun j ↦ hBorel d (b n j) (e d)
  · exact fun d n x ↦ traceFiniteMatrixAverage_rankOne_nonneg 1 _ (he d)
  · exact fun d n x ↦ traceFiniteMatrixAverage_rankOne_trace one_ne_zero _
      (sum_star_mul_self_map (hb n) (π d x)) (he d)
  · intro d g n x U hU
    have h : (fun j ↦ π d (g • x) (b n j)) = fun j ↦ U.conjStarAlgEquiv (π d x (b n j)) :=
      funext fun j ↦ hU (b n j)
    simp only [h]
    exact traceFiniteMatrixAverage_natural 1 _ _ U
  · intro d x v w hv hw
    refine hMix (H d) (π d x) (hIrred d x) _ ?_
    rw [map_sub, collapseRankOneDensity_trace hv, collapseRankOneDensity_trace hw, sub_self]

private theorem gnsModel_finrank_fin (n : ℕ) : Module.finrank ℂ (GNSModel (Fin n)) = n := by
  let b : HilbertBasis (Fin n) ℂ (GNSModel (Fin n)) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  rw [Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis, Fintype.card_fin]

private theorem gnsModel_finrank_nat : Module.finrank ℂ (GNSModel ℕ) = 0 := by
  refine Module.finrank_of_not_finite fun h ↦ ?_
  let b : HilbertBasis ℕ ℂ (GNSModel ℕ) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  exact (b.orthonormal.linearIndependent.finite : Finite ℕ).false

private theorem gnsDimension_eq_of_isometry {i j : Option ℕ}
    (U : GNSModel (GNSPositiveDimensionIndex i) ≃ₗᵢ[ℂ] GNSModel (GNSPositiveDimensionIndex j)) :
    i = j := by
  have h := U.toLinearEquiv.finrank_eq
  rcases i with _ | n <;> rcases j with _ | m
  · rfl
  · change Module.finrank ℂ (GNSModel ℕ) = Module.finrank ℂ (GNSModel (Fin (m + 1))) at h
    rw [gnsModel_finrank_nat, gnsModel_finrank_fin] at h
    exact (Nat.succ_ne_zero m h.symm).elim
  · change Module.finrank ℂ (GNSModel (Fin (n + 1))) = Module.finrank ℂ (GNSModel ℕ) at h
    rw [gnsModel_finrank_fin, gnsModel_finrank_nat] at h
    exact (Nat.succ_ne_zero n h).elim
  · change Module.finrank ℂ (GNSModel (Fin (n + 1))) =
      Module.finrank ℂ (GNSModel (Fin (m + 1))) at h
    rw [gnsModel_finrank_fin, gnsModel_finrank_fin] at h
    exact congrArg some (Nat.succ.inj h)

/-- [Equivalent codes](hyp:h) [have the same dimension](goal). -/
theorem GNSCodeUnitaryEquivalent.dimension_eq {A : Type u} [CStarAlgebra A]
    {π ρ : GNSIrreducibleCodeSum A} (h : GNSCodeUnitaryEquivalent π ρ) : π.1 = ρ.1 :=
  gnsDimension_eq_of_isometry h.choose

/-- The fixed Hilbert space of a countable dimension, in [a given universe](goal). -/
noncomputable abbrev LiftedGNSModel (d : Option ℕ) : Type u :=
  GNSModel (ULift.{u} (GNSPositiveDimensionIndex d))

/-- [The fixed Hilbert spaces in the two universes are isometric](goal). -/
noncomputable def liftGNSModel (d : Option ℕ) :
    GNSModel (GNSPositiveDimensionIndex d) ≃ₗᵢ[ℂ] LiftedGNSModel.{u} d :=
  (reindexGNSHilbertBasis (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _))
    Equiv.ulift.{u}.symm).repr

/-- **Collapse for pure states.** Let [D have an averaging](hyp:hD), and let a [property
(T)](hyp:hT) group act ergodically and [preserve the probability](hyp:hPreserving). [A Borel
map](hyp:hF) to the pure states of D that [sends orbits to equivalence classes](hyp:hOrbit) [takes
almost all its values in one class](goal). -/
theorem ae_pureStateGNSEquivalent_of_averaging_orbit_hom
    {D : Type u} [CStarAlgebra D] [SeparableSpace D] (hD : HasTraceAveraging D)
    [MeasurableSpace {f : WeakDual ℂ D // IsPureState f}]
    [BorelSpace {f : WeakDual ℂ D // IsPureState f}]
    (F : X → {f : WeakDual ℂ D // IsPureState f}) (hF : Measurable F)
    (hT : DiscretePropertyT.{v, max u w} Γ) (hAction : Measurable (fun z : Γ × X => z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ)
    (hOrbit : ∀ (g : Γ) (x : X), pureStateGNSEquivalent (F x) (F (g • x))) :
    ∃ x₀, ∀ᵐ x ∂μ, pureStateGNSEquivalent (F x) (F x₀) := by
  obtain ⟨a, ha⟩ := exists_dense_seq D
  let _ : MeasurableSpace (Option ℕ) := ⊤
  let _ : MeasurableSingletonClass (Option ℕ) := ⟨fun _ => by trivial⟩
  have hCount (d : Option ℕ) : Countable (GNSPositiveDimensionIndex d) := by
    cases d with
    | none => exact inferInstanceAs (Countable ℕ)
    | some n => exact inferInstanceAs (Countable (Fin (n + 1)))
  let _ (d : Option ℕ) : SecondCountableTopology (GNSModel (GNSPositiveDimensionIndex d)) := by
    let _ := polishSpace_gnsModel (GNSPositiveDimensionIndex d)
    infer_instance
  let _ (d : Option ℕ) : SecondCountableTopology (LiftedGNSModel.{u} d) :=
    (liftGNSModel d).toHomeomorph.symm.secondCountableTopology
  let _ (d : Option ℕ) : Nontrivial (GNSModel (GNSPositiveDimensionIndex d)) :=
    gnsPositiveDimensionModel_nontrivial d
  let _ (d : Option ℕ) : Nontrivial (LiftedGNSModel.{u} d) :=
    (liftGNSModel d).toEquiv.nontrivial_congr.mp inferInstance
  let Code := GNSIrreducibleCodeSum D
  let C (x : X) := pureStateGNSCodeMap a ha (F x)
  let dimension (x : X) : Option ℕ := (C x).1
  have hC : Measurable C := (measurable_pureStateGNSCodeMap a ha).comp hF
  have hTag : Measurable (fun p : Code => p.1) :=
    measurable_gnsIrreducibleCodeSum_of_fibers _ (fun _ => measurable_const)
  have hDimension : Measurable dimension := hTag.comp hC
  have hCodeOrbit (g : Γ) (x : X) : GNSCodeUnitaryEquivalent (C x) (C (g • x)) :=
    (pureStateGNSEquivalent_iff_codeUnitaryEquivalent a ha _ _).mp (hOrbit g x)
  have hInvariant (g : Γ) (x : X) : dimension (g • x) = dimension x :=
    (hCodeOrbit g x).dimension_eq.symm
  have hMem (d : Option ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) :
      F x.val ∈ pureStateGNSPositiveDimensionStratum a d := by
    have hAll : F x.val ∈ ⋃ i, pureStateGNSPositiveDimensionStratum a i := by
      rw [pureStateGNSPositiveDimensionStratum_cover a ha]
      exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hAll
    have hEq : dimension x.val = i :=
      congrArg (fun p : Code => p.1) (pureStateGNSCodeMap_of_mem a ha hi)
    have hid : i = d := hEq.symm.trans x.property
    simpa only [hid] using hi
  let S (d : Option ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) :
      pureStateGNSPositiveDimensionStratum a d := ⟨F x.val, hMem d x⟩
  let Q (d : Option ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) :=
    pureStateGNSCodeAtDimension a ha d (S d x)
  let L (d : Option ℕ) := liftGNSModel.{u} d
  let π (d : Option ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) :
      RepOn D (LiftedGNSModel.{u} d) := (L d).conjStarAlgEquiv.toStarAlgHom.comp (Q d x).val
  have hπ (d : Option ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) (b : D)
      (v : LiftedGNSModel.{u} d) : π d x b v = L d ((Q d x).val b ((L d).symm v)) :=
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply _ _ _
  have hQ (d : Option ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) :
      C x.val = (⟨d, Q d x⟩ : Code) :=
    pureStateGNSCodeMap_of_mem a ha (hMem d x)
  have hIrred (d : Option ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) :
      IsIrreducibleRep (π d x) := by
    intro K hK hInv
    let K' : Submodule ℂ (GNSModel (GNSPositiveDimensionIndex d)) :=
      K.comap (L d).toLinearEquiv.toLinearMap
    have hK' : IsClosed (K' : Set (GNSModel (GNSPositiveDimensionIndex d))) :=
      hK.preimage (L d).continuous
    have hMap : K = K'.map (L d).toLinearEquiv.toLinearMap :=
      (Submodule.map_comap_eq_of_surjective (L d).surjective K).symm
    rcases (Q d x).property K' hK' fun b ξ hξ ↦ by
        have h1 := hInv b (L d ξ) hξ
        rw [hπ, (L d).symm_apply_apply] at h1
        exact h1 with h | h
    · left
      rw [hMap, h, Submodule.map_bot]
    · right
      rw [hMap, h, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr (L d).surjective
  have hEval (d : Option ℕ) (b : D) (v : LiftedGNSModel.{u} d) :
      @Measurable (collapseDimensionSubMulAction dimension hInvariant d) (LiftedGNSModel.{u} d)
        inferInstance (borel (LiftedGNSModel.{u} d)) (fun x => π d x b v) := by
    let H := GNSModel (GNSPositiveDimensionIndex d)
    let _ : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
    let _ : MeasurableSpace (RepOn D H) := borel _
    let _ : BorelSpace (RepOn D H) := ⟨rfl⟩
    let _ : MeasurableSpace H := borel _
    let _ : BorelSpace H := ⟨rfl⟩
    let _ : MeasurableSpace (LiftedGNSModel.{u} d) := borel _
    let _ : BorelSpace (LiftedGNSModel.{u} d) := ⟨rfl⟩
    have hS : Measurable (S d) := (hF.comp measurable_subtype_coe).subtype_mk
    have hLocal : Measurable (Q d) := (measurable_pureStateGNSCodeAtDimension a ha d).comp hS
    have h1 : Measurable fun x ↦ (Q d x).val b ((L d).symm v) :=
      ((continuous_pointwiseSOTEval D H b ((L d).symm v)).measurable.comp
        measurable_subtype_coe).comp hLocal
    simp only [hπ]
    exact (L d).continuous.measurable.comp h1
  have hLocalOrbit (d : Option ℕ) (g : Γ)
      (x : collapseDimensionSubMulAction dimension hInvariant d) :
      ∃ U : LiftedGNSModel.{u} d ≃ₗᵢ[ℂ] LiftedGNSModel.{u} d,
        ∀ b v, U (π d x b v) = π d (g • x) b (U v) := by
    have h := hCodeOrbit g x.val
    change GNSCodeUnitaryEquivalent (C x.val) (C (g • x).val) at h
    rw [hQ d x, hQ d (g • x)] at h
    obtain ⟨U, hU⟩ := h
    refine ⟨((L d).symm.trans U).trans (L d), fun b v ↦ ?_⟩
    change L d (U ((L d).symm (π d x b v))) = π d (g • x) b (L d (U ((L d).symm v)))
    rw [hπ, hπ, (L d).symm_apply_apply, (L d).symm_apply_apply]
    exact congrArg (L d) (hU b _)
  obtain ⟨d, x₀, hAlmost⟩ := ae_equivalent_of_averaging_representation_field (μ := μ) hD
    dimension hDimension hInvariant π hIrred hEval hT hAction hPreserving hLocalOrbit
  refine ⟨x₀.val, ?_⟩
  filter_upwards [hAlmost] with x hx
  obtain ⟨hd, W, hW⟩ := hx
  apply (pureStateGNSEquivalent_iff_codeUnitaryEquivalent a ha _ _).mpr
  change GNSCodeUnitaryEquivalent (C x) (C x₀.val)
  rw [hQ d ⟨x, hd⟩, hQ d x₀]
  refine ⟨((L d).trans W).trans (L d).symm, fun b v ↦ ?_⟩
  change (L d).symm (W (L d ((Q d ⟨x, hd⟩).val b v))) =
    (Q d x₀).val b ((L d).symm (W (L d v)))
  apply (L d).injective
  have h := hW b (L d v)
  rw [hπ, hπ, (L d).symm_apply_apply] at h
  rw [(L d).apply_symm_apply]
  exact h

end Papers.DixmierSpectra260926319v2.Certificate
