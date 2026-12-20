module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSFixedRepresentation
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2RepresentationClosedRange
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphSelector
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Borel measurability of fixed-space representations from their matrix entries

The countable family of scalar matrix coefficients continuously separates
representations. The cited Lusin–Souslin result gives its measurable
embedding into the countable product and recovers measurability for
the pointwise strong topology.
-/

@[expose] public section

open scoped BigOperators
open InnerProductSpace Set Topology TopologicalSpace

namespace Papers.DixmierSpectra260926319v2.Certificate

open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2RepresentationClosedRange

/-- Finite sums of the standard coordinates form a dense separable subset
of a fixed countably indexed square-summable space. -/
theorem separableSpace_gnsModel (ι : Type*) [Countable ι] :
    SeparableSpace (GNSModel ι) := by
  classical
  let F (s : Finset ι) (x : ι → ℂ) : GNSModel ι := ∑ i ∈ s, lp.single 2 i (x i)
  have hF (s : Finset ι) : Continuous (F s) := by
    apply continuous_finset_sum
    intro i _
    exact (lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 i).continuous.comp
      (continuous_apply i)
  have hSep : IsSeparable (⋃ s : Finset ι, Set.range (F s)) :=
    IsSeparable.iUnion (fun s => isSeparable_range (hF s))
  have hDense : Dense (⋃ s : Finset ι, Set.range (F s)) := by
    intro x
    apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
    exact Filter.Eventually.of_forall fun s => Set.mem_iUnion.mpr ⟨s, ⟨fun i => x i, rfl⟩⟩
  exact hDense.isSeparable_iff.mp hSep

/-- The fixed square-summable model is Polish for its norm topology. -/
theorem polishSpace_gnsModel (ι : Type*) [Countable ι] : PolishSpace (GNSModel ι) := by
  letI := separableSpace_gnsModel ι
  infer_instance

section

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [DecidableEq ι]

/-- Read the complex matrix entries at the specified algebra coordinates. -/
noncomputable def gnsModelRepCoordinates (a : ℕ → A) (π : RepOn A (GNSModel ι)) :
    ℕ → ι → ι → ℂ :=
  fun n i j => (π (a n) (lp.single 2 j 1)) i

/-- The entries at a norm-dense algebra sequence determine a representation. -/
theorem gnsModelRepCoordinates_injective (a : ℕ → A) (ha : DenseRange a) :
    Function.Injective (gnsModelRepCoordinates (ι := ι) a) := by
  intro π ρ h
  have hColumn (n : ℕ) (j : ι) :
      π (a n) (lp.single 2 j 1) = ρ (a n) (lp.single 2 j 1) := by
    apply Subtype.ext
    funext i
    exact congrArg (fun f : ℕ → ι → ι → ℂ => f n i j) h
  have hTest (n : ℕ) : π (a n) = ρ (a n) := by
    refine lp.ext_continuousLinearMap (𝕜 := ℂ) (E := fun _ : ι => ℂ) (p := 2)
      (F := GNSModel ι) ENNReal.ofNat_ne_top ?_
    intro j
    apply ContinuousLinearMap.ext
    intro z
    simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
    have hScale : (lp.single 2 j z : GNSModel ι) = z • lp.single 2 j 1 := by
      simpa only [smul_eq_mul, mul_one] using
        (lp.single_smul (E := fun _ : ι => ℂ) 2 j z (1 : ℂ))
    simp only [hScale, map_smul, hColumn n j]
  let _ := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
    (F := A →⋆ₙₐ[ℂ] (GNSModel ι →L[ℂ] GNSModel ι))
  have hContinuous (σ : RepOn A (GNSModel ι)) : Continuous (fun b : A => σ b) := by
    change Continuous (σ.toNonUnitalStarAlgHom : A → (GNSModel ι →L[ℂ] GNSModel ι))
    exact map_continuous _
  have hRep : (fun b : A => π b) = fun b => ρ b := by
    apply Continuous.ext_on ha (hContinuous π) (hContinuous ρ)
    rintro _ ⟨n, rfl⟩
    exact hTest n
  exact DFunLike.ext _ _ (congrFun hRep)

/-- Reading scalar entries is continuous for the pointwise strong operator topology. -/
theorem continuous_gnsModelRepCoordinates (a : ℕ → A) :
    letI : TopologicalSpace (RepOn A (GNSModel ι)) := pointwiseSOTTopology A (GNSModel ι)
    Continuous (gnsModelRepCoordinates (ι := ι) a) := by
  letI : TopologicalSpace (RepOn A (GNSModel ι)) := pointwiseSOTTopology A (GNSModel ι)
  refine continuous_pi fun n => continuous_pi fun i => continuous_pi fun j => ?_
  exact (lp.evalCLM ℂ (fun _ : ι => ℂ) 2 i).continuous.comp
    (continuous_pointwiseSOTEval A (GNSModel ι) (a n) (lp.single 2 j 1))

/-- A map into the pointwise-SOT representation space is Borel if its
matrix coefficients at a norm-dense algebra sequence are Borel. -/
theorem measurable_gnsModelRep_of_coordinates [Countable ι] {X : Type*} [MeasurableSpace X]
    (a : ℕ → A) (ha : DenseRange a) (F : X → RepOn A (GNSModel ι))
    (hF : ∀ n i j, Measurable (fun x => gnsModelRepCoordinates a (F x) n i j)) :
    letI : TopologicalSpace (RepOn A (GNSModel ι)) := pointwiseSOTTopology A (GNSModel ι)
    letI : MeasurableSpace (RepOn A (GNSModel ι)) := borel (RepOn A (GNSModel ι))
    Measurable F := by
  letI : TopologicalSpace (RepOn A (GNSModel ι)) := pointwiseSOTTopology A (GNSModel ι)
  letI : MeasurableSpace (RepOn A (GNSModel ι)) := borel (RepOn A (GNSModel ι))
  letI : BorelSpace (RepOn A (GNSModel ι)) := ⟨rfl⟩
  letI := polishSpace_gnsModel ι
  letI := separableSpace_gnsModel ι
  obtain ⟨v, hv⟩ := exists_dense_seq (GNSModel ι)
  letI : Countable (Set.range a) := (Set.countable_range a).to_subtype
  letI : Countable (Set.range v) := (Set.countable_range v).to_subtype
  letI : PolishSpace (RepOn A (GNSModel ι)) :=
    polish_representationSpace_pointwiseSOT (D := A) (H := GNSModel ι) ha hv
  letI : PolishSpace ℂ := Complex.equivRealProdCLM.toHomeomorph.isClosedEmbedding.polishSpace
  letI : StandardBorelSpace ℂ := standardBorel_of_polish
  letI : StandardBorelSpace (ι → ℂ) :=
    StandardBorelSpace.pi_countable (ι := ι) (α := fun _ => ℂ)
  letI : StandardBorelSpace (ι → ι → ℂ) :=
    StandardBorelSpace.pi_countable (ι := ι) (α := fun _ => ι → ℂ)
  letI : StandardBorelSpace (ℕ → ι → ι → ℂ) :=
    StandardBorelSpace.pi_countable (ι := ℕ) (α := fun _ => ι → ι → ℂ)
  have hEmbedding :=
    CollapseS2BorelGraphSelector.kechris1995_corollary_15_2_lusin_souslin
      (gnsModelRepCoordinates (ι := ι) a)
      (continuous_gnsModelRepCoordinates (ι := ι) a).measurable
      (gnsModelRepCoordinates_injective (ι := ι) a ha)
  exact hEmbedding.measurable_comp_iff.mp <|
    measurable_pi_iff.mpr fun n => measurable_pi_iff.mpr fun i =>
      measurable_pi_iff.mpr fun j => hF n i j

end

end Papers.DixmierSpectra260926319v2.Certificate
