module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtProduct
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiClosedTransform
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRankFromOpenness

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace Order
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The geometric successor step for the left action on the ambient group. The closed
condition uses the intrinsic topology of the preceding stage. -/
def SoleckiSuccessorVaughtClosed (H : PolishSubgroup G) (a : CountableOrdinal) : Prop :=
  let T := soleckiStage H a
  let S := soleckiStage H (CountableOrdinal.succ a)
  letI : TopologicalSpace H.subgroup := H.topology
  letI : TopologicalSpace T.subgroup := T.topology
  letI : TopologicalSpace S.subgroup := S.topology
  letI : MulAction H.subgroup G := H.intrinsicLeftAction
  ∀ (U : Set H.subgroup) (A : Set G), IsOpen U → IsClosed (T.subgroup.subtype ⁻¹' A) →
    IsOpen (S.subgroup.subtype ⁻¹' VaughtTransforms.delta U A)

/-- Degree-zero Vaught openness on stage zero follows directly from ambient openness. -/
theorem soleckiStageVaughtOpen_zero (H : PolishSubgroup G) :
    SoleckiStageVaughtOpen H (⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩) := by
  let a : CountableOrdinal := ⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩
  let S := soleckiStage H a
  let : TopologicalSpace H.subgroup := H.topology
  let : PolishSpace H.subgroup := H.polish
  let : TopologicalSpace S.subgroup := S.topology
  let : MulAction H.subgroup G := H.intrinsicLeftAction
  let : ContinuousSMul H.subgroup G := H.intrinsicLeftAction_continuous
  change ∀ (U : Set H.subgroup) (A : Set G), IsOpen U → BorelHierarchy.IsSigma G (1 + a.val) A →
    IsOpen (S.subgroup.subtype ⁻¹' VaughtTransforms.delta U A)
  intro U A hU hA
  have hOne : 1 + a.val = 1 := add_zero 1
  have hAopen := (BorelHierarchy.isSigma_one_iff G).mp (hOne ▸ hA)
  exact (VaughtTransforms.isOpen_delta_of_isOpen hU hAopen).preimage S.continuous_inclusion

/-- The successor of the Vaught openness induction. The analytic argument uses the explicit
closed-set transfer for the actual pair of consecutive stages. -/
theorem soleckiStageVaughtOpen_succ (H : PolishSubgroup G) (a : CountableOrdinal)
    (hPrev : SoleckiStageVaughtOpen H a) (hClosed : SoleckiSuccessorVaughtClosed H a) :
    SoleckiStageVaughtOpen H (CountableOrdinal.succ a) := by
  let T := soleckiStage H a
  let S := soleckiStage H (CountableOrdinal.succ a)
  let : TopologicalSpace H.subgroup := H.topology
  let : PolishSpace H.subgroup := H.polish
  let : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let : TopologicalSpace T.subgroup := T.topology
  let : TopologicalSpace S.subgroup := S.topology
  let : MulAction H.subgroup G := H.intrinsicLeftAction
  let : ContinuousSMul H.subgroup G := H.intrinsicLeftAction_continuous
  let : PseudoMetricSpace G := TopologicalSpace.pseudoMetrizableSpacePseudoMetric G
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace H.subgroup := borel H.subgroup
  let : BorelSpace H.subgroup := ⟨rfl⟩
  change ∀ (U : Set H.subgroup) (A : Set G), IsOpen U →
    BorelHierarchy.IsSigma G (1 + (CountableOrdinal.succ a).val) A →
    IsOpen (S.subgroup.subtype ⁻¹' VaughtTransforms.delta U A)
  intro U A hU hA
  have hRank : 0 < (1 + a.val : Ordinal.{0}) := zero_lt_one.trans_le le_self_add
  have hCompl : BorelHierarchy.IsPi G (1 + a.val + 1) Aᶜ := by
    simpa only [BorelHierarchy.IsPi, compl_compl, CountableOrdinal.succ_val, add_assoc] using hA
  obtain ⟨D, hD, hEq⟩ := hCompl.exists_iInter_isSigma hRank
  have hUnion : A = ⋃ n, (D n)ᶜ := by
    simpa only [compl_compl, compl_iInter] using congrArg (fun E : Set G ↦ Eᶜ) hEq
  rw [hUnion, VaughtTransforms.delta_iUnion, Set.preimage_iUnion]
  apply isOpen_iUnion
  intro n
  have hPi : BorelHierarchy.IsPi G (1 + a.val) (D n)ᶜ :=
    by simpa only [BorelHierarchy.IsPi, compl_compl] using hD n
  have hBaire (x : G) : BaireMeasurableSet {g : H.subgroup | g • x ∈ (D n)ᶜ} :=
    ((continuous_id.smul continuous_const).measurable
      (BorelHierarchy.IsPi.measurable G hPi)).baireMeasurableSet
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨W, V, hW, hOne, hV, hWV, hxV⟩ :=
    (VaughtTransforms.mem_delta_iff_exists_delta_star U hU (D n)ᶜ (x : G) (hBaire x)).mp hx
  have hStarClosed : IsClosed (T.subgroup.subtype ⁻¹' VaughtTransforms.star W (D n)ᶜ) := by
    apply isOpen_compl_iff.mp
    rw [← Set.preimage_compl, VaughtTransforms.compl_star, compl_compl]
    exact hPrev W (D n) hW (hD n)
  have hN : S.subgroup.subtype ⁻¹' VaughtTransforms.delta V (VaughtTransforms.star W (D n)ᶜ)
      ∈ 𝓝 x := (hClosed V _ hV hStarClosed).mem_nhds hxV
  apply Filter.mem_of_superset hN
  intro y hy
  exact (VaughtTransforms.mem_delta_iff_exists_delta_star U hU (D n)ᶜ (y : G) (hBaire y)).mpr
    ⟨W, V, hW, hOne, hV, hWV, hy⟩

/-- At a limit index, each term of the countable additive-class decomposition has an
additive rank permitted at an earlier stage. Pull back through its continuous inclusion. -/
theorem soleckiStageVaughtOpen_limit (H : PolishSubgroup G) (a : CountableOrdinal)
    (ha : IsSuccLimit a.val) (hEarlier : ∀ b : CountableOrdinal, b.val < a.val →
      SoleckiStageVaughtOpen H b) : SoleckiStageVaughtOpen H a := by
  let S := soleckiStage H a
  let : TopologicalSpace H.subgroup := H.topology
  let : PolishSpace H.subgroup := H.polish
  let : TopologicalSpace S.subgroup := S.topology
  let : MulAction H.subgroup G := H.intrinsicLeftAction
  let : ContinuousSMul H.subgroup G := H.intrinsicLeftAction_continuous
  change ∀ (U : Set H.subgroup) (A : Set G), IsOpen U → BorelHierarchy.IsSigma G (1 + a.val) A →
    IsOpen (S.subgroup.subtype ⁻¹' VaughtTransforms.delta U A)
  intro U A hU hA
  suffices aux : ∀ {r : Ordinal.{0}} {B : Set G}, BorelHierarchy.IsSigma G r B →
      r ≤ 1 + a.val → IsOpen (S.subgroup.subtype ⁻¹' VaughtTransforms.delta U B) from aux hA le_rfl
  intro r B hB
  cases hB with
  | openSet hB =>
      intro _
      exact (VaughtTransforms.isOpen_delta_of_isOpen hU hB).preimage S.continuous_inclusion
  | lowerUnion ranks D hRanks hTerms =>
      intro hLe
      rw [VaughtTransforms.delta_iUnion, Set.preimage_iUnion]
      apply isOpen_iUnion
      intro n
      obtain ⟨b, hba, hRank⟩ := (Ordinal.lt_add_iff_of_isSuccLimit ha).mp
        ((hRanks n).2.trans_le hLe)
      let c : CountableOrdinal := ⟨b, hba.trans a.property⟩
      let T := soleckiStage H c
      let : TopologicalSpace T.subgroup := T.topology
      have hTerm : BorelHierarchy.IsSigma G (1 + c.val) (D n) := by
        simpa only [compl_compl] using BorelHierarchy.IsSigma.compl_at G
          (hTerms n) (hRanks n).1 hRank
      let hIncl : S.subgroup ≤ T.subgroup := soleckiStage_antitone H c a hba.le
      have h := (hEarlier c hba U (D n) hU hTerm).preimage
        (PolishSubgroup.continuous_subgroup_inclusion hIncl)
      exact h

end Papers.ComplexityPolishSubgroups20261115
