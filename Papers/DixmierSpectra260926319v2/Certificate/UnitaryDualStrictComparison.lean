module

public import Papers.DixmierSpectra260926319v2.Certificate.FreeGroupCStarQuotient
public import Papers.DixmierSpectra260926319v2.Certificate.GNSQuotientPullback
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedSeparability
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicAntiliminarity
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicCollapse
public import Papers.DixmierSpectra260926319v2.Certificate.UnitaryDualCodes

/-!
# The unitary dual of the free group and the duals of amenable groups

Let F be the free group on countably many generators. There is one probability on the irreducible
unitary representations of F of infinite dimension that collapses their unitary equivalence to that
of the irreducible unitary representations of every countable amenable group. Hence the unitary dual
of a countable amenable group is strictly below that of F in the Borel reducibility order.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Tricks.Analysis.Normed
open DiscreteFullGroupCStar
open Toolkit.Foundations.Operator.Schatten (BoundedOperator)

universe u

/-! ### Reductions to pure states -/

private theorem exists_dense_seq_zero_eq {X : Type*} [TopologicalSpace X] [SeparableSpace X]
    (x : X) : ∃ a : ℕ → X, DenseRange a ∧ a 0 = x := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨a, ha⟩ := exists_dense_seq X
  refine ⟨fun n ↦ Nat.casesOn n x a, ha.mono ?_, rfl⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, rfl⟩

/-- The irreducible unitary representations of [a countable group](hyp:G) [reduce to the pure states
of its full C*-algebra](goal). -/
theorem unitaryDualEquivalent_borelReduces_pureState (G : Type) [Group G] [Countable G]
    [MeasurableSpace (WeakDual ℂ (MaximalGroupCStar G))]
    [BorelSpace (WeakDual ℂ (MaximalGroupCStar G))] :
    BorelReduces (UnitaryDualEquivalent (G := G))
      (pureStateGNSEquivalent (A := MaximalGroupCStar G)) := by
  obtain ⟨a, ha, h1⟩ := exists_dense_seq_zero_eq (1 : MaximalGroupCStar G)
  refine ⟨gnsCodeFirstVectorPureState ∘ unitaryDualCodeEquiv G,
    measurable_gnsCodeFirstVectorPureState.comp (unitaryDualCodeEquiv G).measurable, fun ρ σ ↦ ?_⟩
  exact (unitaryDualCodeEquiv_equivalent_iff ρ σ).trans
    (gnsCodeUnitaryEquivalent_iff_firstVector a ha h1 _ _)

/-- Every countable group is a quotient of F, and [the unitary dual of a countable group reduces to
that of F by a map that preserves the dimension](goal). -/
theorem unitaryDual_exists_reduction_to_free (G : Type) [Group G] [Countable G] :
    ∃ f : UnitaryDualCode G → UnitaryDualCode (FreeGroup ℕ), Measurable f ∧
      (∀ ρ, (f ρ).1 = ρ.1) ∧
        ∀ ρ σ, UnitaryDualEquivalent ρ σ ↔ UnitaryDualEquivalent (f ρ) (f σ) := by
  obtain ⟨e, he⟩ := exists_surjective_nat G
  have hp : Function.Surjective (FreeGroup.lift e) := fun g ↦ by
    obtain ⟨n, rfl⟩ := he g
    exact ⟨FreeGroup.of n, FreeGroup.lift_apply_of⟩
  exact ⟨UnitaryDualCode.pullback _ hp, (UnitaryDualCode.measurable_pullback _ hp).1,
    fun _ ↦ rfl, (UnitaryDualCode.measurable_pullback _ hp).2⟩

/-- **Pullback from the free group.** For [a separable unital C*-algebra D](hyp:D), [there are a
homomorphism q of F to the unitary group of D and a Borel embedding j of the pure states of D into
the irreducible representations of F such that j reduces the equivalence of GNS representations to
unitary equivalence, and j(p) is unitarily equivalent to the composition of the GNS representation
of p with q](goal). The last clause records that the Hilbert space of j(p) carries an irreducible
representation of D. -/
theorem pureState_exists_embedding_free (D : Type) [CStarAlgebra D] [Nontrivial D]
    [SeparableSpace D] [MeasurableSpace (WeakDual ℂ D)] [BorelSpace (WeakDual ℂ D)] :
    ∃ (q : FreeGroup ℕ →* unitary D)
      (j : {p : WeakDual ℂ D // IsPureState p} → UnitaryDualCode (FreeGroup ℕ)),
      MeasurableEmbedding j ∧
      (∀ p q, pureStateGNSEquivalent p q ↔ UnitaryDualEquivalent (j p) (j q)) ∧
      (∀ p, ∃ U : (pureStateGNS p).rep.val.H ≃ₗᵢ[ℂ] FixedHilbert (j p).1, ∀ g x,
        U ((pureStateGNS p).rep.val.hom (q g : D) x) =
          ((j p).2.val g : BoundedOperator (FixedHilbert (j p).1)) (U x)) ∧
      ∀ p, ∃ π : GNSIrreducibleCodeSum D, π.1 = (j p).1 := by
  let _ : PolishSpace {p : WeakDual ℂ D // IsPureState p} := polishSpace_pureStateWeakStar D
  obtain ⟨d, hd, h1⟩ := exists_dense_seq_zero_eq (1 : D)
  obtain ⟨q, hq⟩ := exists_surjectiveStarAlgHom_of_freeGroupLift (D := D)
    (maximalGroupCStarUnitaryHom (FreeGroup ℕ))
    fun ρ ↦ ⟨maximalGroupCStarLift (FreeGroup ℕ) ρ, fun g ↦ rfl⟩
  have hinj : Function.Injective (gnsCodePullback q hq ∘ pureStateGNSCodeMap d hd) :=
    (gnsCodePullback_injective q hq).comp
      (gnsCodeFirstVectorPureState_leftInverse d hd h1).injective
  have hmeas : Measurable (gnsCodePullback q hq ∘ pureStateGNSCodeMap d hd) :=
    (gnsCodePullback_measurable q hq).comp (measurable_pureStateGNSCodeMap d hd)
  let e := unitaryDualCodeEquiv (FreeGroup ℕ)
  let q₀ : FreeGroup ℕ →* unitary D :=
    { toFun := fun g ↦ ⟨q (maximalGroupCStarUnitaryHom (FreeGroup ℕ) g : MaximalGroupCStar _),
        Unitary.map_mem q (maximalGroupCStarUnitaryHom (FreeGroup ℕ) g).property⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g h ↦ Subtype.ext (by simp) }
  refine ⟨q₀,
    e.symm ∘ gnsCodePullback q hq ∘ pureStateGNSCodeMap d hd,
    e.symm.measurableEmbedding.comp (hmeas.measurableEmbedding hinj), fun p r ↦ ?_, fun p ↦ ?_,
    fun p ↦ ⟨pureStateGNSCodeMap d hd p, rfl⟩⟩
  swap
  · obtain ⟨U, hU⟩ := gnsCodeMap_coordinateIntertwiner d hd p
    exact ⟨U, fun g x ↦ hU _ x⟩
  rw [unitaryDualCodeEquiv_equivalent_iff, pureStateGNSEquivalent_iff_codeUnitaryEquivalent d hd,
    ← gnsCodeUnitaryEquivalent_pullback_iff q hq]
  change _ ↔ GNSCodeUnitaryEquivalent (e (e.symm _)) (e (e.symm _))
  rw [e.apply_symm_apply, e.apply_symm_apply]
  rfl

/-- [The irreducible representations](hyp:π) of [a simple](hyp:hD) C*-algebra [of infinite
dimension](hyp:hInf) [have infinite dimension](goal). -/
theorem gnsIrreducibleCode_dimension_of_simple {D : Type*} [CStarAlgebra D]
    (hD : IsTopologicallySimpleCStarAlgebra D) (hInf : ¬ FiniteDimensional ℂ D)
    (π : GNSIrreducibleCodeSum D) : π.1 = none := by
  obtain ⟨d, π⟩ := π
  cases d with
  | none => rfl
  | some n =>
    refine (hInf ?_).elim
    let H := GNSModel (GNSPositiveDimensionIndex (some n))
    let _ : Fintype (GNSPositiveDimensionIndex (some n)) := inferInstanceAs (Fintype (Fin (n + 1)))
    have hker : IsClosed (TwoSidedIdeal.ker π.val : Set D) := by
      have h1 : (TwoSidedIdeal.ker π.val : Set D) = π.val ⁻¹' {0} := by
        ext x
        exact TwoSidedIdeal.mem_ker _
      let _ := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
        (F := D →⋆ₙₐ[ℂ] (H →L[ℂ] H))
      rw [h1]
      exact isClosed_singleton.preimage (map_continuous π.val.toNonUnitalStarAlgHom)
    have hinj : Function.Injective π.val := by
      rcases hD.2 _ hker with h | h
      · exact (TwoSidedIdeal.ker_eq_bot _).mp h
      · have h1 : (1 : D) ∈ TwoSidedIdeal.ker π.val := h ▸ trivial
        rw [TwoSidedIdeal.mem_ker, map_one] at h1
        exact (one_ne_zero h1).elim
    let coord : H →ₗ[ℂ] (GNSPositiveDimensionIndex (some n) → ℂ) :=
      { toFun := fun x i ↦ x i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have : FiniteDimensional ℂ H :=
      FiniteDimensional.of_injective coord fun x y h ↦ lp.ext h
    exact FiniteDimensional.of_injective π.val.toAlgHom.toLinearMap hinj

/-! ### The strict comparison -/

attribute [local instance] sl3DyadicCollapseAction sl3DyadicCollapseContinuousAction
  sl3DyadicCollapseGroupCountable sl3DyadicCollapsePureMeasurableSpace
  sl3DyadicCollapsePureBorelSpace

set_option maxHeartbeats 1800000 in
-- unfolding the crossed product and its action needs more time
/-- **The collapsing measure on the dual of the free group**: [there is one probability η on the
irreducible unitary representations of the free group F on countably many generators, supported on
the representations of infinite dimension, that collapses unitary equivalence to the equivalence of
the pure states of every separable unital C*-algebra with an averaging](goal). -/
theorem freeGroup_exists_collapsingMeasure_averaging :
    ∃ η : Measure (UnitaryDualCode (FreeGroup ℕ)), IsProbabilityMeasure η ∧
      η {ρ | ρ.1 = none} = 1 ∧
      ∀ (D : Type u) [CStarAlgebra D] [SeparableSpace D] [MeasurableSpace (WeakDual ℂ D)]
        [BorelSpace (WeakDual ℂ D)], HasTraceAveraging D →
        CollapsingMeasure η (UnitaryDualEquivalent (G := FreeGroup ℕ))
          (pureStateGNSEquivalent (A := D)) := by
  obtain ⟨ν, hν, hcollapse⟩ := sl3Dyadic_exists_collapsingMeasure.{u}
  let B := ReducedPointCrossedProduct SL3Integer SL3DyadicCompletion
  have hSimple : IsTopologicallySimpleCStarAlgebra B := sl3Dyadic_crossedProduct_simple
  have : Nontrivial B := hSimple.1
  have : SeparableSpace B := sl3Dyadic_crossedProduct_separableSpace
  obtain ⟨_, j, hj, hjQ, _, hdim⟩ := pureState_exists_embedding_free B
  have hη : IsProbabilityMeasure (ν.map j) :=
    Measure.isProbabilityMeasure_map hj.measurable.aemeasurable
  refine ⟨ν.map j, hη, ?_, fun D _ _ _ _ hD ↦
    (hcollapse D hD).map hj unitaryDualEquivalent_equivalence hjQ⟩
  rw [hj.map_apply]
  have h1 : j ⁻¹' {ρ | ρ.1 = none} = univ := eq_univ_of_forall fun p ↦ by
    obtain ⟨π, hπ⟩ := hdim p
    exact hπ.symm.trans (gnsIrreducibleCode_dimension_of_simple hSimple
      sl3DyadicCrossedProduct_not_finiteDimensional π)
  rw [h1, measure_univ]

/-- **Theorem G, the measured form**: [there is one probability η on the irreducible unitary
representations of the free group F on countably many generators, supported on the representations
of infinite dimension, for which every equivalence class is null and every Borel map that respects
unitary equivalence into the irreducible unitary representations of a countable amenable group is
essentially constant modulo equivalence, on each Borel set of positive measure](goal). -/
theorem freeGroup_exists_collapsingMeasure :
    ∃ η : Measure (UnitaryDualCode (FreeGroup ℕ)), IsProbabilityMeasure η ∧
      η {ρ | ρ.1 = none} = 1 ∧
      ∀ (H : Type) [Group H] [Countable H], DiscreteGroupAmenable H →
        CollapsingMeasure η (UnitaryDualEquivalent (G := FreeGroup ℕ))
          (UnitaryDualEquivalent (G := H)) := by
  obtain ⟨η, hη, h1, h⟩ := freeGroup_exists_collapsingMeasure_averaging.{1}
  refine ⟨η, hη, h1, fun H _ _ hH ↦ ?_⟩
  let _ : MeasurableSpace (WeakDual ℂ (MaximalGroupCStar H)) := borel _
  have : BorelSpace (WeakDual ℂ (MaximalGroupCStar H)) := ⟨rfl⟩
  exact (h (MaximalGroupCStar H) hH.hasTraceAveraging_maximalGroupCStar).of_borelReduces
    (unitaryDualEquivalent_borelReduces_pureState H) pureStateGNSEquivalent_equivalence

/-- **Theorem G**: the unitary dual of [a countable amenable group H](hyp:hH) [is strictly below the
unitary dual of the free group F on countably many generators](goal). -/
theorem unitaryDual_strictBorelReduces_free {H : Type} [Group H] [Countable H]
    (hH : DiscreteGroupAmenable H) :
    StrictBorelReduces (UnitaryDualEquivalent (G := H))
      (UnitaryDualEquivalent (G := FreeGroup ℕ)) := by
  obtain ⟨f, hf, -, hfQ⟩ := unitaryDual_exists_reduction_to_free H
  obtain ⟨η, hη, -, h⟩ := freeGroup_exists_collapsingMeasure
  exact ⟨⟨f, hf, hfQ⟩, (h H hH).not_borelReduces unitaryDualEquivalent_equivalence⟩

/-- [Unitary equivalence of the irreducible unitary representations of infinite dimension](goal). -/
def UnitaryDualEquivalentInfinite (G : Type) [Group G]
    (ρ σ : {ρ : UnitaryDualCode G // ρ.1 = none}) : Prop :=
  UnitaryDualEquivalent ρ.val σ.val

/-- **Theorem G for infinite dimension**: [the same strict comparison holds for the irreducible
representations of infinite dimension](goal) of [a countable amenable group H](hyp:hH) and of F. -/
theorem unitaryDual_infinite_strictBorelReduces_free {H : Type} [Group H] [Countable H]
    (hH : DiscreteGroupAmenable H) :
    StrictBorelReduces (UnitaryDualEquivalentInfinite H)
      (UnitaryDualEquivalentInfinite (FreeGroup ℕ)) := by
  obtain ⟨f, hf, hdim, hfQ⟩ := unitaryDual_exists_reduction_to_free H
  obtain ⟨η, hη, h1, h⟩ := freeGroup_exists_collapsingMeasure
  refine ⟨⟨fun ρ ↦ ⟨f ρ, (hdim _).trans ρ.property⟩, (hf.comp measurable_subtype_coe).subtype_mk,
    fun ρ σ ↦ hfQ _ _⟩, ?_⟩
  rintro ⟨g, hg, hgQ⟩
  exact (h H hH).not_borelReduces_restrict unitaryDualEquivalent_equivalence
    (measurableSet_unitaryDualCode_dimension none) (h1 ▸ zero_lt_one)
    ⟨fun ρ ↦ (g ρ).val, measurable_subtype_coe.comp hg, hgQ⟩

end Papers.DixmierSpectra260926319v2.Certificate
