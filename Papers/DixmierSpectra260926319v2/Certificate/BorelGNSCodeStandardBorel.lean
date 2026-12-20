module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCodeSum
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCountableTests

/-!
# The standard Borel representation-code space

In each dimension irreducibility is the Gδ condition given by the
countable tests. The countable disjoint sum has its usual standard
Borel structure, given by the Borel sets of the sum of Polish topologies.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace
open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2IrreducibleRepresentationGDelta
open CollapseS2RepresentationClosedRange

private theorem standardBorel_countableSigma {I : Type*} [Countable I]
    {F : I → Type*} [∀ i, MeasurableSpace (F i)] [∀ i, StandardBorelSpace (F i)] :
    StandardBorelSpace (Σ i, F i) := by
  let T (i : I) := upgradeStandardBorel (F i)
  letI : ∀ i, TopologicalSpace (F i) := fun i => (T i).toTopologicalSpace
  letI : ∀ i, PolishSpace (F i) := fun i => (T i).toPolishSpace
  letI : ∀ i, BorelSpace (F i) := fun i => (T i).toBorelSpace
  let m : MeasurableSpace (Σ i, F i) := Sigma.instMeasurableSpace
  have hEq : m = borel (Σ i, F i) := by
    letI : MeasurableSpace (Σ i, F i) := borel _
    letI : BorelSpace (Σ i, F i) := ⟨rfl⟩
    have hFib (i : I) : MeasurableEmbedding (Sigma.mk i : F i → Σ j, F j) :=
      IsOpenEmbedding.sigmaMk.measurableEmbedding
    have hBorel_le : borel (Σ i, F i) ≤ m := by
      change borel (Σ i, F i) ≤ ⨅ i, (inferInstance : MeasurableSpace (F i)).map (Sigma.mk i)
      exact le_iInf fun i => (hFib i).measurable.le_map
    have hm_le : m ≤ borel (Σ i, F i) := by
      intro U hU
      have hPull (i : I) : MeasurableSet (Sigma.mk i ⁻¹' U : Set (F i)) :=
        (MeasurableSpace.measurableSet_iInf.mp hU) i
      have hUnion : U = ⋃ i, Sigma.mk i '' (Sigma.mk i ⁻¹' U : Set (F i)) := by
        ext z
        constructor
        · rcases z with ⟨i, x⟩
          intro hx
          exact mem_iUnion.mpr ⟨i, x, hx, rfl⟩
        · intro hz
          obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hz
          exact hx
      rw [hUnion]
      exact MeasurableSet.iUnion fun i => (hFib i).measurableSet_image.mpr (hPull i)
    exact le_antisymm hm_le hBorel_le
  exact ⟨⟨inferInstance, ⟨hEq⟩, inferInstance⟩⟩

universe u

variable {A : Type u} [CStarAlgebra A]

/-- A fixed-dimension code space is standard Borel for the induced
pointwise strong-operator Borel structure. -/
theorem standardBorelSpace_gnsIrreducibleCode (a : ℕ → A) (ha : DenseRange a)
    (i : Option ℕ) : StandardBorelSpace (GNSIrreducibleCode A i) := by
  letI : SeparableSpace A := SeparableSpace.of_denseRange a ha
  letI : Countable (GNSPositiveDimensionIndex i) := by
    cases i with
    | none => exact inferInstanceAs (Countable ℕ)
    | some n => exact inferInstanceAs (Countable (Fin (n + 1)))
  let H := GNSModel (GNSPositiveDimensionIndex i)
  letI : SeparableSpace H := separableSpace_gnsModel (GNSPositiveDimensionIndex i)
  letI : PolishSpace H := polishSpace_gnsModel (GNSPositiveDimensionIndex i)
  letI : Nontrivial H := gnsPositiveDimensionModel_nontrivial i
  letI : TopologicalSpace (RepOn A H) := pointwiseSOTTopology A H
  letI : MeasurableSpace (RepOn A H) := borel _
  letI : BorelSpace (RepOn A H) := ⟨rfl⟩
  obtain ⟨v, hv⟩ := exists_dense_seq H
  letI : Countable (Set.range a) := (Set.countable_range a).to_subtype
  letI : Countable (Set.range v) := (Set.countable_range v).to_subtype
  letI : PolishSpace (RepOn A H) := polish_representationSpace_pointwiseSOT (D := A) (H := H) ha hv
  obtain ⟨tests⟩ := nonempty_countableIrredTests (H := H) A
  have hMeas : MeasurableSet {π : RepOn A H | IsIrreducibleRep π} :=
    (CollapseS2IrredRepresentationIsGdelta.irreducibleSet_isGδ tests).measurableSet
  exact hMeas.standardBorel

/-- The countable sum of fixed-model irreducible codes is standard Borel. -/
instance gnsIrreducibleCodeSum_standardBorelSpace [SeparableSpace A] :
    StandardBorelSpace (GNSIrreducibleCodeSum A) := by
  obtain ⟨a, ha⟩ := exists_dense_seq A
  letI : ∀ i, StandardBorelSpace (GNSIrreducibleCode A i) :=
    fun i => standardBorelSpace_gnsIrreducibleCode a ha i
  exact standardBorel_countableSigma

end Papers.DixmierSpectra260926319v2.Certificate
