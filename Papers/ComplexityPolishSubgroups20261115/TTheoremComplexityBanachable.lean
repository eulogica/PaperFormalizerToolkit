module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachLimitExclusion
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactFractionalPointclass
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SuccessorBanachRange
public import Papers.ComplexityPolishSubgroups20261115.TCorBanachFixedTarget
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy FractionalOrdinal CosetComplexity
open CanonicalModels LimitDifference BanachRealizations CompactTargetTransfer
open scoped ZeroAtInfty

universe u v

/-- The upper index bound and exact table for an injective operator from a
separable Banach space into a separable Fréchet space, with proper range. -/
theorem properBanachInjection_exactClass {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F] [SeparableSpace F]
    {S : Set F} (R : E →L[ℝ] F) (hR : Function.Injective R)
    (hRange : range R = S) (hProper : S ≠ univ) :
    letI : MeasurableSpace F := borel F
    letI : BorelSpace F := ⟨rfl⟩
    ∃ hBorel : MeasurableSet S, IsBanachIndex (borelIndex F S hBorel) ∧
      ExactFractionalPointclass F S (borelIndex F S hBorel) := by
  let : Filter.IsCountablyGenerated (uniformity F) := IsUniformAddGroup.uniformity_countably_generated
  let : PolishSpace F := inferInstance
  let : PolishSpace (Multiplicative F) := inferInstanceAs (PolishSpace F)
  let : IsTopologicalGroup (Multiplicative F) := inferInstance
  let : PathConnectedSpace F := IsTopologicalAddGroup.pathConnectedSpace
  let : PreconnectedSpace (Multiplicative F) := inferInstanceAs (PreconnectedSpace F)
  let H := operatorPolishRange R hR
  change (H.subgroup : Set (Multiplicative F)) = S at hRange
  have hNotOpen : ¬ IsOpen (H.subgroup : Set (Multiplicative F)) := by
    intro hOpen
    have hClopen : IsClopen (H.subgroup : Set (Multiplicative F)) :=
      ⟨H.subgroup.isClosed_of_isOpen hOpen, hOpen⟩
    exact hProper (hRange.symm.trans (hClopen.eq_univ ⟨1, H.subgroup.one_mem⟩))
  obtain ⟨hDelta, hExact⟩ := exactFractionalPointclass_cosetBorelIndex H hNotOpen
  have hBanach : IsBanachIndex (cosetBorelIndex H) := by
    refine ⟨hDelta, ?_⟩
    rintro ⟨hTag, hLimit⟩
    have hWhole : cosetBorelIndex H = whole (base (cosetBorelIndex H)) :=
      eq_of_base_tag_eq (by rw [base_whole]) (by rwa [tag_whole])
    exact operatorIndex_ne_limit_whole R hR _ hLimit hWhole
  rw [← hRange]
  exact ⟨H.borel_carrier, hBanach, hExact⟩

/-- The upper index bound and exact table for a proper Banach subspace in a
separable Fréchet space. The index uses the original ambient topology. -/
theorem properBanachRange_exactClass {F : Type*} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [BanachTree.FrechetSpace F] [SeparableSpace F] {S : Set F}
    (P : BanachRangePresentation F S) (hProper : S ≠ univ) :
    letI : MeasurableSpace F := borel F
    letI : BorelSpace F := ⟨rfl⟩
    ∃ hBorel : MeasurableSet S, IsBanachIndex (borelIndex F S hBorel) ∧
      ExactFractionalPointclass F S (borelIndex F S hBorel) := by
  let : NormedAddCommGroup P.Carrier := P.instNormedAddCommGroup
  let : NormedSpace ℝ P.Carrier := P.instNormedSpace
  let : CompleteSpace P.Carrier := P.instCompleteSpace
  let : SeparableSpace P.Carrier := P.instSeparableSpace
  exact properBanachInjection_exactClass P.embed P.injective P.range_eq hProper

/-- The zero case in the fixed vector-valued c₀ target is realized by a line.
The ambient space is infinite-dimensional, so the line is proper. -/
theorem exists_proper_closed_c0Range (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Nontrivial Z] :
    ∃ W : CompactRangeOperator C₀(ℕ, Z), W.HasIndex (whole CountableOrdinal.zero) ∧
      range W.operator ≠ univ := by
  let Y := C₀(ℕ, Z)
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨z, hz⟩ := exists_ne (0 : Z)
  let y : Y := c0TargetSingle 0 z
  have hy : y ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : Y ↦ f 0) h
    change c0TargetSingle 0 z 0 = (0 : Z) at h0
    rw [c0TargetSingle_apply, if_pos rfl] at h0
    exact hz h0
  let T := ContinuousLinearMap.toSpanSingleton ℝ y
  obtain ⟨hC, hI, hB, hIdx⟩ := closedIndex_of_toSpanSingleton y hy
  refine ⟨⟨ℝ, T, hI, hC⟩, ⟨hB, hIdx⟩, ?_⟩
  intro hTop
  exact c0Target_not_finiteDimensional (Z := Z)
    (FiniteDimensional.of_surjective T.toLinearMap (Set.range_eq_univ.mp hTop))

/-- Theorem 11.2, with a proper ambient Banach range and a compact realization
in the literal supremum-norm space of null sequences over each prescribed Z. -/
-- @node: thm:theorem-complexity-banachable
theorem theorem_complexity_banachable :
    (∀ {F : Type u} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
      [BanachTree.FrechetSpace F] [SeparableSpace F] {S : Set F},
      Nonempty (BanachRangePresentation F S) → S ≠ univ →
      letI : MeasurableSpace F := borel F
      letI : BorelSpace F := ⟨rfl⟩
      ∃ hBorel : MeasurableSet S, IsBanachIndex (borelIndex F S hBorel)) ∧
    (∀ (ξ : FractionalOrdinal), IsBanachIndex ξ →
      ∀ (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        [CompleteSpace Z] [SeparableSpace Z] [Nontrivial Z],
      ∃ W : CompactRangeOperator C₀(ℕ, Z), W.HasIndex ξ ∧ range W.operator ≠ univ) := by
  constructor
  · intro F _ _ _ _ _ S hP hProper
    obtain ⟨P⟩ := hP
    obtain ⟨hBorel, hIdx, _⟩ := properBanachRange_exactClass P hProper
    exact ⟨hBorel, hIdx⟩
  · intro ξ hξ Z _ _ _ _ _
    by_cases hZero : ξ = whole CountableOrdinal.zero
    · rw [hZero]
      exact exists_proper_closed_c0Range Z
    · obtain ⟨W, hIndex, _⟩ := (cor_banach_fixed_target.{0, v} ξ hξ).2 Z
      have hPos := lt_of_le_of_ne (whole_zero_le ξ) (Ne.symm hZero)
      exact ⟨W, hIndex, W.proper_of_positive_index hIndex hPos⟩

end Papers.ComplexityPolishSubgroups20261115
