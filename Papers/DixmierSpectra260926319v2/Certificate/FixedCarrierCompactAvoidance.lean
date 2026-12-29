module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredRepresentationIsGdelta
public import Toolkit.Foundations.Operator.CompactsInRange

/-!
# Fixed compact-operator avoidance in the representation space

The proof of the ZF endpoint in arXiv:2609.26319v2 uses a fixed rank-one projection
and a positive rational lower bound along a dense algebra sequence. This module proves
the fixed-carrier norm criterion, its Borelness, and a projection theorem for Borel
families of fixed-carrier representations. The ambient algebra in the Borel
specialization is unital, as in the existing pointwise-SOT representation space.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.FixedCarrierCompactAvoidance

open scoped CStarAlgebra
open MeasureTheory
open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2IrreducibleRepresentationGDelta
open CollapseS2IrredCountableDensityBridge
open CollapseS2IrredRepresentationIsGdelta

/-- A norm-closed range omits a point exactly when its distances from the images
of a dense sequence admit a uniform strictly positive rational lower bound. -/
theorem not_mem_range_iff_exists_rat_distance
    {A Y : Type*} [TopologicalSpace A] [PseudoMetricSpace Y]
    {f : A → Y} (hf : Continuous f) (hclosed : IsClosed (Set.range f))
    {d : ℕ → A} (hd : DenseRange d) (p : Y) :
    p ∉ Set.range f ↔ ∃ r : ℚ, 0 < r ∧ ∀ n, (r : ℝ) ≤ dist (f (d n)) p := by
  constructor
  · intro hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl p hp
    obtain ⟨r, hr, hrε⟩ := exists_rat_btwn hε
    refine ⟨r, by exact_mod_cast hr, fun n => ?_⟩
    apply hrε.le.trans
    apply le_of_not_gt
    intro h
    exact (hball (Metric.mem_ball.mpr h)) ⟨d n, rfl⟩
  · rintro ⟨r, hr, hgap⟩ ⟨a, rfl⟩
    have hclosedTest : IsClosed {b : A | (r : ℝ) ≤ dist (f b) (f a)} :=
      isClosed_le continuous_const (hf.dist continuous_const)
    have hsub : Set.range d ⊆ {b : A | (r : ℝ) ≤ dist (f b) (f a)} := by
      rintro _ ⟨n, rfl⟩
      exact hgap n
    have hle : (r : ℝ) ≤ dist (f a) (f a) := closure_minimal hsub hclosedTest (hd a)
    rw [dist_self] at hle
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    exact (not_lt_of_ge hle) hr'

universe u v

section Operators

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pointwise Borel evaluation on a dense sequence suffices for Borel measurability
of the operator norm. -/
theorem measurable_operatorNorm_of_dense_eval
    {R : Type*} [MeasurableSpace R] [MeasurableSpace H] [BorelSpace H]
    {ξ : ℕ → H} (hξ : DenseRange ξ) {T : R → H →L[ℂ] H}
    (hEval : ∀ n, Measurable (fun x => T x (ξ n))) :
    Measurable (fun x => ‖T x‖) := by
  apply measurable_of_Iic
  intro c
  by_cases hc : 0 ≤ c
  · have hset :
        (fun x => ‖T x‖) ⁻¹' Set.Iic c =
          ⋂ n, {x | ‖T x (ξ n)‖ ≤ c * ‖ξ n‖} := by
      ext x
      change ‖T x‖ ≤ c ↔ x ∈ ⋂ n, {y | ‖T y (ξ n)‖ ≤ c * ‖ξ n‖}
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      rw [ContinuousLinearMap.opNorm_le_iff hc]
      refine ⟨fun h n => h (ξ n), fun h y => ?_⟩
      have hclosed : IsClosed {z : H | ‖T x z‖ ≤ c * ‖z‖} :=
        isClosed_le (T x).continuous.norm (continuous_const.mul continuous_norm)
      have hsub : Set.range ξ ⊆ {z : H | ‖T x z‖ ≤ c * ‖z‖} := by
        rintro _ ⟨n, rfl⟩
        exact h n
      exact closure_minimal hsub hclosed (hξ y)
    rw [hset]
    exact MeasurableSet.iInter fun n => measurableSet_le (hEval n).norm measurable_const
  · have hset : (fun x => ‖T x‖) ⁻¹' Set.Iic c = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hc ((norm_nonneg (T x)).trans (show ‖T x‖ ≤ c from hx))
    rw [hset]
    exact MeasurableSet.empty

end Operators

section Representations

variable {D : Type u} {H : Type v} [CStarAlgebra D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Murphy, *C\*-Algebras and Operator Theory* (1990), Theorem 2.4.9, printed pp. 58–59. The
image of an irreducible representation contains every compact operator if it contains a nonzero
compact operator. The toolkit proves this for irreducible representations of C*-algebras. -/
theorem murphy_2_4_9_compacts_of_nonzero
    [Nontrivial H] (π : RepOn D H) (hπ : IsIrreducibleRep π)
    (h : ∃ T : H →L[ℂ] H, IsCompactOperator T ∧ T ≠ 0 ∧ T ∈ Set.range π) :
    ∀ T : H →L[ℂ] H, IsCompactOperator T → T ∈ Set.range π := by
  obtain ⟨_, hc, h0, a, rfl⟩ := h
  have hρ : Toolkit.Foundations.Operator.IsIrreducibleAction π.toNonUnitalStarAlgHom :=
    ⟨⟨a, h0⟩, fun K hK hinv ↦ hπ K hK fun a ξ hξ ↦ hinv a ξ hξ⟩
  exact fun T hT ↦
    Toolkit.Foundations.Operator.IsIrreducibleAction.mem_range_of_isCompactOperator hρ hc h0 hT

/-- The paper's countable test with a fixed operator (in particular, a rank-one
projection) on the chosen carrier. -/
def CompactAvoidanceTest (d : ℕ → D) (p : H →L[ℂ] H) (π : RepOn D H) : Prop :=
    ∃ r : ℚ, 0 < r ∧ ∀ n, (r : ℝ) ≤ ‖π (d n) - p‖

/-- In an irreducible representation, the range fails to contain all compact
operators exactly when the countable test succeeds for the chosen nonzero
compact operator. -/
theorem not_contains_all_compacts_iff_avoidanceTest
    [Nontrivial H] {d : ℕ → D} (hd : DenseRange d) (π : RepOn D H)
    (hπ : IsIrreducibleRep π) {p : H →L[ℂ] H} (hp : IsCompactOperator p) (hpne : p ≠ 0) :
    (¬ ∀ T : H →L[ℂ] H, IsCompactOperator T → T ∈ Set.range π) ↔
      CompactAvoidanceTest d p π := by
  have hclosed : IsClosed (Set.range π) := murphy_3_1_6_starHom_range_closed π
  have hcont : Continuous (π : D → H →L[ℂ] H) := by
    let _ := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
      (F := D →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    change Continuous (π.toNonUnitalStarAlgHom : D → H →L[ℂ] H)
    exact map_continuous _
  have htest : p ∉ Set.range π ↔ CompactAvoidanceTest d p π := by
    simpa only [CompactAvoidanceTest, dist_eq_norm] using
      not_mem_range_iff_exists_rat_distance hcont hclosed hd p
  rw [← htest]
  exact ⟨fun h hpIn => h (murphy_2_4_9_compacts_of_nonzero π hπ
    ⟨p, hp, hpne, hpIn⟩), fun h hall => h (hall p hp)⟩

local instance : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
local instance : MeasurableSpace (RepOn D H) := borel (RepOn D H)
local instance : BorelSpace (RepOn D H) := ⟨rfl⟩

/-- A fixed compact-operator avoidance test is Borel for the pointwise-SOT coding. -/
theorem measurableSet_compactAvoidanceTest
    [MeasurableSpace H] [BorelSpace H] {ξ : ℕ → H} (hξ : DenseRange ξ)
    (d : ℕ → D) (p : H →L[ℂ] H) :
    MeasurableSet {π : RepOn D H | CompactAvoidanceTest d p π} := by
  have hnorm (a : D) : Measurable (fun π : RepOn D H => ‖π a - p‖) := by
    apply measurable_operatorNorm_of_dense_eval hξ
    intro n
    have hEval : Continuous (fun π : RepOn D H => π a (ξ n)) :=
      continuous_pointwiseSOTEval D H a (ξ n)
    have hDiff : Continuous (fun π : RepOn D H => π a (ξ n) - p (ξ n)) :=
      hEval.sub continuous_const
    simpa only [ContinuousLinearMap.sub_apply] using hDiff.measurable
  have hset :
      {π : RepOn D H | CompactAvoidanceTest d p π} =
        ⋃ r : {r : ℚ // 0 < r}, ⋂ n, {π | (r.val : ℝ) ≤ ‖π (d n) - p‖} := by
    ext π
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    exact ⟨fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩, fun ⟨r, h⟩ => ⟨r, r.property, h⟩⟩
  rw [hset]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    measurableSet_le measurable_const (hnorm (d n))

/-- Analytic projection for a Borel family of representations on the same carrier.
The source space consists of a parameter and a proposed witness. The conclusion
projects out the witness while retaining irreducibility and the rational norm test. -/
theorem analyticSet_exists_irreducible_compactAvoidance
    [Nontrivial H] [MeasurableSpace H] [BorelSpace H]
    {I J K : Type*} [Countable I] [Countable J] [Countable K]
    (tests : CountableIrredTestFamilies D H I J K)
    {ξ : ℕ → H} (hξ : DenseRange ξ) (d : ℕ → D) (p : H →L[ℂ] H)
    {X R : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [StandardBorelSpace X] [MeasurableSpace R] [StandardBorelSpace R]
    {code : X × R → RepOn D H} (hcode : Measurable code) :
    AnalyticSet {x : X | ∃ r : R,
      IsIrreducibleRep (code (x, r)) ∧ CompactAvoidanceTest d p (code (x, r))} := by
  have hirred : MeasurableSet {π : RepOn D H | IsIrreducibleRep π} :=
    (irreducibleSet_isGδ tests).measurableSet
  have hgood : MeasurableSet {z : X × R |
      IsIrreducibleRep (code z) ∧ CompactAvoidanceTest d p (code z)} :=
    (hirred.inter (measurableSet_compactAvoidanceTest hξ d p)).preimage hcode
  have heq : Prod.fst '' {z : X × R |
      IsIrreducibleRep (code z) ∧ CompactAvoidanceTest d p (code z)} =
      {x : X | ∃ r : R,
        IsIrreducibleRep (code (x, r)) ∧ CompactAvoidanceTest d p (code (x, r))} := by
    ext x
    constructor
    · rintro ⟨⟨y, r⟩, hr, rfl⟩
      exact ⟨r, hr⟩
    · rintro ⟨r, hr⟩
      exact ⟨(x, r), hr, rfl⟩
  rw [← heq]
  exact hgood.analyticSet_image measurable_fst

end Representations

end Papers.DixmierSpectra260926319v2.Certificate.FixedCarrierCompactAvoidance

end
