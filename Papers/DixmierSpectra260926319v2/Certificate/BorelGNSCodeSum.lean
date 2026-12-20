module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSDimensionPartition
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSFixedIrreducibility

/-!
# The Borel GNS map into the sum of irreducible representation codes

The codomain is the measurable disjoint sum of the pointwise-SOT
irreducible code subtypes, using the fixed finite and infinite models.
The maps on the Borel dimension strata glue along their countable
partition of the pure-state carrier.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed
open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2IrreducibleRepresentationGDelta

universe u

variable {A : Type u} [CStarAlgebra A]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}

/-- Standard basis index types for positive finite or infinite dimension. -/
def GNSPositiveDimensionIndex : Option ℕ → Type
  | some n => Fin (n + 1)
  | none => ℕ

/-- The fixed Hilbert space in each summand is nontrivial. -/
instance gnsPositiveDimensionModel_nontrivial (i : Option ℕ) :
    Nontrivial (GNSModel (GNSPositiveDimensionIndex i)) := by
  classical
  have hIndex : Nonempty (GNSPositiveDimensionIndex i) := by
    cases i with
    | none =>
        change Nonempty ℕ
        exact ⟨0⟩
    | some n => exact ⟨⟨0, Nat.zero_lt_succ n⟩⟩
  obtain ⟨j⟩ := hIndex
  refine ⟨⟨(lp.single 2 j 1 : GNSModel (GNSPositiveDimensionIndex i)), 0, ?_⟩⟩
  intro h
  have hValue := congrArg (fun x : GNSModel (GNSPositiveDimensionIndex i) => x j) h
  exact one_ne_zero (by simpa only [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] using hValue)

/-- The irreducible fixed-space representation codes in one summand. -/
abbrev GNSIrreducibleCode (A : Type u) [CStarAlgebra A] (i : Option ℕ) :=
  {π : RepOn A (GNSModel (GNSPositiveDimensionIndex i)) // IsIrreducibleRep π}

/-- Equip each irreducible carrier with the induced pointwise-SOT Borel structure. -/
noncomputable instance gnsIrreducibleCode_measurableSpace (i : Option ℕ) :
    MeasurableSpace (GNSIrreducibleCode A i) :=
  MeasurableSpace.comap Subtype.val
    (@borel _ (pointwiseSOTTopology A (GNSModel (GNSPositiveDimensionIndex i))))

/-- The countable sum of the fixed-space irreducible codes. -/
def GNSIrreducibleCodeSum (A : Type u) [CStarAlgebra A] :=
  Σ i : Option ℕ, GNSIrreducibleCode A i

/-- A set in the sum is measurable when its pullback to each summand is measurable. -/
noncomputable instance gnsIrreducibleCodeSum_measurableSpace :
    MeasurableSpace (GNSIrreducibleCodeSum A) :=
  Sigma.instMeasurableSpace

/-- Each summand inclusion is measurable for the disjoint-sum structure. -/
theorem measurable_gnsIrreducibleCode_inclusion (i : Option ℕ) :
    Measurable (fun π : GNSIrreducibleCode A i => (⟨i, π⟩ : GNSIrreducibleCodeSum A)) :=
  Measurable.of_le_map (iInf_le _ i)

/-- A map out of the disjoint sum is measurable if its restrictions to
the summands are measurable. -/
theorem measurable_gnsIrreducibleCodeSum_of_fibers {Y : Type*} [MeasurableSpace Y]
    (F : GNSIrreducibleCodeSum A → Y)
    (hF : ∀ i, Measurable (fun π : GNSIrreducibleCode A i => F ⟨i, π⟩)) :
    Measurable F := by
  intro s hs
  let fiberSpace (i : Option ℕ) : MeasurableSpace (GNSIrreducibleCodeSum A) :=
    @MeasurableSpace.map (GNSIrreducibleCode A i) (GNSIrreducibleCodeSum A)
      (fun π => ⟨i, π⟩) (gnsIrreducibleCode_measurableSpace i)
  change @MeasurableSet (GNSIrreducibleCodeSum A) (⨅ i, fiberSpace i) (F ⁻¹' s)
  exact (MeasurableSpace.measurableSet_iInf (m := fiberSpace)).2 fun i => hF i hs

/-- The GNS representation as an irreducible code on its dimension stratum. -/
noncomputable def pureStateGNSCodeAtDimension (a : ℕ → A) (ha : DenseRange a) :
    ∀ i, pureStateGNSPositiveDimensionStratum a i → GNSIrreducibleCode A i
  | none, f => by
      letI : Nontrivial (GNSModel ℕ) := gnsPositiveDimensionModel_nontrivial none
      exact ⟨pureStateGNSInfiniteRep a ha f,
        isIrreducibleRep_pureStateGNSFixedRep (pureStateGNS f.val) a ha
          (pureStateGNSInfiniteRankEquiv a f.val f.property)⟩
  | some n, f => by
      letI : Nontrivial (GNSModel (Fin (n + 1))) := gnsPositiveDimensionModel_nontrivial (some n)
      exact ⟨pureStateGNSFiniteRep a ha (n + 1) f,
        isIrreducibleRep_pureStateGNSFixedRep (pureStateGNS f.val) a ha
          (pureStateGNSFiniteRankEquiv a f.val f.property)⟩

/-- Each restricted GNS map is Borel into its irreducible code subtype. -/
theorem measurable_pureStateGNSCodeAtDimension [MeasurableSpace Pure] [BorelSpace Pure]
    (a : ℕ → A) (ha : DenseRange a) (i : Option ℕ) :
    Measurable (pureStateGNSCodeAtDimension a ha i) := by
  cases i with
  | none =>
      exact (measurable_pureStateGNSInfiniteRep a ha).subtype_mk
        (h := fun f => (pureStateGNSCodeAtDimension a ha none f).property)
  | some n =>
      exact (measurable_pureStateGNSFiniteRep a ha (n + 1)).subtype_mk
        (h := fun f => (pureStateGNSCodeAtDimension a ha (some n) f).property)

/-- The dimension-local code maps agree on intersections of their domains. -/
theorem pureStateGNSCodeAtDimension_agree (a : ℕ → A) (ha : DenseRange a)
    (i j : Option ℕ) (f : Pure) (hi : f ∈ pureStateGNSPositiveDimensionStratum a i)
    (hj : f ∈ pureStateGNSPositiveDimensionStratum a j) :
    (⟨i, pureStateGNSCodeAtDimension a ha i ⟨f, hi⟩⟩ : GNSIrreducibleCodeSum A) =
      ⟨j, pureStateGNSCodeAtDimension a ha j ⟨f, hj⟩⟩ := by
  have h := pureStateGNSPositiveDimensionStratum_eq_of_mem a hi hj
  subst j
  rfl

/-- Glue the dimension-local maps to obtain the GNS code of every pure state. -/
noncomputable def pureStateGNSCodeMap (a : ℕ → A) (ha : DenseRange a) :
    Pure → GNSIrreducibleCodeSum A :=
  Set.liftCover (pureStateGNSPositiveDimensionStratum a)
    (fun i f => ⟨i, pureStateGNSCodeAtDimension a ha i f⟩)
    (pureStateGNSCodeAtDimension_agree a ha)
    (pureStateGNSPositiveDimensionStratum_cover a ha)

/-- On each stratum the glued GNS code is the corresponding transported action. -/
theorem pureStateGNSCodeMap_of_mem (a : ℕ → A) (ha : DenseRange a) {f : Pure}
    {i : Option ℕ} (hi : f ∈ pureStateGNSPositiveDimensionStratum a i) :
    pureStateGNSCodeMap a ha f = ⟨i, pureStateGNSCodeAtDimension a ha i ⟨f, hi⟩⟩ :=
  Set.liftCover_of_mem hi

/-- The GNS map from pure states to the sum of fixed-space irreducible codes is Borel. -/
theorem measurable_pureStateGNSCodeMap [MeasurableSpace Pure] [BorelSpace Pure]
    (a : ℕ → A) (ha : DenseRange a) : Measurable (pureStateGNSCodeMap a ha) :=
  measurable_liftCover (β := GNSIrreducibleCodeSum A)
    (pureStateGNSPositiveDimensionStratum a)
    (measurableSet_pureStateGNSPositiveDimensionStratum a)
    (fun i f => ⟨i, pureStateGNSCodeAtDimension a ha i f⟩)
    (fun i => (measurable_gnsIrreducibleCode_inclusion (A := A) i).comp
      (measurable_pureStateGNSCodeAtDimension a ha i))
    (pureStateGNSCodeAtDimension_agree a ha)
    (pureStateGNSPositiveDimensionStratum_cover a ha)

end Papers.DixmierSpectra260926319v2.Certificate
