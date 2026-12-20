module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiSuccessorVaught
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtStarCover
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiCharacterization

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace Order
open scoped Ordinal

namespace BorelHierarchy

variable {Y : Type*} [TopologicalSpace Y]

/-- An additive class above one is represented by a union from strictly lower levels. -/
theorem IsSigma.exists_iUnion_lowerPi {r : Ordinal.{0}} {A : Set Y} (hr : 1 < r)
    (hA : IsSigma Y r A) :
    ∃ (F : ℕ → Set Y) (q : ℕ → Ordinal.{0}),
      (∀ n, 0 < q n ∧ q n < r ∧ IsPi Y (q n) (F n)) ∧ A = ⋃ n, F n := by
  cases hA with
  | openSet _ => exact (lt_irrefl _ hr).elim
  | lowerUnion ranks F hRank hF => exact ⟨F, ranks, fun n ↦ ⟨(hRank n).1, (hRank n).2, hF n⟩, rfl⟩

/-- The countable union constructor accepts an arbitrary countable index set. -/
theorem IsSigma.iUnion_lowerPi {ι : Type*} [Countable ι] {r : Ordinal.{0}} (hr : 0 < r)
    (F : ι → Set Y) (q : ι → Ordinal.{0})
    (hF : ∀ i, 0 < q i ∧ q i < r ∧ IsPi Y (q i) (F i)) : IsSigma Y r (⋃ i, F i) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rw [iUnion_of_empty]
    exact IsSigma.empty_of_pos hr
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    rw [← he.iUnion_comp F]
    exact IsSigma.lowerUnion (q ∘ e) (F ∘ e)
      (fun n ↦ ⟨(hF (e n)).1, (hF (e n)).2.1⟩) (fun n ↦ (hF (e n)).2.2)

end BorelHierarchy

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The definite Borel shift for both Vaught transforms on the actual Solecki stage. -/
-- @node: lem:lemma-relativize
theorem relativize (H : PolishSubgroup G) (a b : CountableOrdinal) :
    let S := soleckiStage H a
    letI : TopologicalSpace H.subgroup := H.topology
    letI : TopologicalSpace S.subgroup := S.topology
    letI : MulAction H.subgroup G := H.intrinsicLeftAction
    ∀ U : Set H.subgroup, IsOpen U →
      (∀ A : Set G, BorelHierarchy.IsSigma G (1 + a.val + b.val) A →
        BorelHierarchy.IsSigma S.subgroup (1 + b.val)
          (S.subgroup.subtype ⁻¹' VaughtTransforms.delta U A)) ∧
      (∀ B : Set G, BorelHierarchy.IsPi G (1 + a.val + b.val) B →
        BorelHierarchy.IsPi S.subgroup (1 + b.val)
          (S.subgroup.subtype ⁻¹' VaughtTransforms.star U B)) := by
  let S := soleckiStage H a
  let : TopologicalSpace H.subgroup := H.topology
  let : TopologicalSpace S.subgroup := S.topology
  let : PolishSpace H.subgroup := H.polish
  let : BaireSpace H.subgroup := inferInstance
  let : MulAction H.subgroup G := H.intrinsicLeftAction
  let : ContinuousSMul H.subgroup G := H.intrinsicLeftAction_continuous
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace H.subgroup := borel H.subgroup
  let : BorelSpace H.subgroup := ⟨rfl⟩
  let : PseudoMetricSpace G := pseudoMetrizableSpacePseudoMetric G
  let r : Ordinal.{0} := 1 + a.val
  have hr : 1 ≤ r := le_self_add
  let P (β : Ordinal.{0}) : Prop := ∀ (U : Set H.subgroup), IsOpen U →
    ∀ A : Set G, BorelHierarchy.IsSigma G (r + β) A →
      BorelHierarchy.IsSigma S.subgroup (1 + β) (S.subgroup.subtype ⁻¹' VaughtTransforms.delta U A)
  have hDual {β : Ordinal.{0}} (hP : P β) (V : Set H.subgroup) (hV : IsOpen V)
      (B : Set G) (hB : BorelHierarchy.IsPi G (r + β) B) :
      BorelHierarchy.IsPi S.subgroup (1 + β) (S.subgroup.subtype ⁻¹' VaughtTransforms.star V B) := by
    unfold BorelHierarchy.IsPi
    rw [← preimage_compl, VaughtTransforms.compl_star]
    exact hP V hV Bᶜ hB
  have hAll (β : Ordinal.{0}) : P β := by
    refine wellFounded_lt.induction β ?_
    intro ζ ih U hU A hA
    by_cases hZero : ζ = 0
    · subst ζ
      simpa only [add_zero, BorelHierarchy.isSigma_one_iff] using
        soleckiStage_vaughtOpen H a U A hU (by simpa only [add_zero] using hA)
    have hζ : 0 < ζ := bot_lt_iff_ne_bot.mpr hZero
    have hrr : r < r + ζ := by
      simpa only [add_zero] using (add_lt_add_iff_left r).mpr hζ
    obtain ⟨F, q, hq, hEq⟩ := hA.exists_iUnion_lowerPi (hr.trans_lt hrr)
    have hSections (n : ℕ) (x : G) : BaireMeasurableSet {g : H.subgroup | g • x ∈ F n} := by
      have hc : Continuous (fun g : H.subgroup ↦ g • x) := continuous_id.smul continuous_const
      exact (((hq n).2.2.measurable G).preimage hc.measurable).baireMeasurableSet
    have hTerms (n : ℕ) : ∃ η : Ordinal.{0}, η < ζ ∧ ∀ V : Set H.subgroup, IsOpen V →
        BorelHierarchy.IsPi S.subgroup (1 + η)
          (S.subgroup.subtype ⁻¹' VaughtTransforms.star V (F n)) := by
      by_cases hSmall : q n ≤ r
      · refine ⟨0, hζ, fun V hV ↦ hDual (ih 0 hζ) V hV (F n) ?_⟩
        simpa only [add_zero] using ((hq n).2.2.mono (hq n).1 hSmall)
      · obtain ⟨η, hη⟩ := exists_add_of_le (le_of_not_ge hSmall)
        have hh : η < ζ := (add_lt_add_iff_left r).mp (hη ▸ (hq n).2.1)
        exact ⟨η, hh, fun V hV ↦ hDual (ih η hh) V hV (F n) (hη ▸ (hq n).2.2)⟩
    choose η hη hPi using hTerms
    let ι := ℕ × VaughtTransforms.BasicWithin U
    let D (i : ι) := S.subgroup.subtype ⁻¹'
      VaughtTransforms.star (U ∩ (i.2.1 : Set H.subgroup)) (F i.1)
    have hD : S.subgroup.subtype ⁻¹' VaughtTransforms.delta U A = ⋃ i : ι, D i := by
      rw [hEq, VaughtTransforms.delta_iUnion, preimage_iUnion]
      have hEach (n : ℕ) : S.subgroup.subtype ⁻¹' VaughtTransforms.delta U (F n) =
          ⋃ V : VaughtTransforms.BasicWithin U, D (n, V) := by
        rw [VaughtTransforms.delta_eq_iUnion_star U hU (F n) (hSections n), preimage_iUnion]
      simp only [hEach]
      ext x
      simp only [mem_iUnion, ι, Prod.exists]
    rw [hD]
    apply BorelHierarchy.IsSigma.iUnion_lowerPi (zero_lt_one.trans_le le_self_add) D
      (fun i ↦ 1 + η i.1)
    intro i
    exact ⟨zero_lt_one.trans_le le_self_add, (add_lt_add_iff_left 1).mpr (hη i.1),
      hPi i.1 (U ∩ (i.2.1 : Set H.subgroup))
        (hU.inter ((isBasis_countableBasis H.subgroup).isOpen i.2.1.2))⟩
  exact fun U hU ↦ ⟨hAll b.val U hU, hDual (hAll b.val) U hU⟩

namespace BorelHierarchy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An additive trace bound for open sets shifts every additive and multiplicative level. -/
theorem trace_shift_of_open {f : X → Y} {r : Ordinal.{0}} (hr : 0 < r)
    (hOpen : OpenHasTrace f r) (β : Ordinal.{0}) :
    (∀ A : Set X, IsSigma X (1 + β) A → ∃ B : Set Y, IsSigma Y (r + β) B ∧ f ⁻¹' B = A) ∧
    (∀ A : Set X, IsPi X (1 + β) A → ∃ B : Set Y, IsPi Y (r + β) B ∧ f ⁻¹' B = A) := by
  let P (ζ : Ordinal.{0}) :=
    ∀ A : Set X, IsSigma X (1 + ζ) A → ∃ B : Set Y, IsSigma Y (r + ζ) B ∧ f ⁻¹' B = A
  have dual {ζ} (h : P ζ) (A : Set X) (hA : IsPi X (1 + ζ) A) :
      ∃ B : Set Y, IsPi Y (r + ζ) B ∧ f ⁻¹' B = A := by
    obtain ⟨B, hB, hEq⟩ := h Aᶜ hA
    exact ⟨Bᶜ, by simpa only [IsPi, compl_compl] using hB,
      by simpa only [preimage_compl, compl_compl] using congrArg (fun C : Set X ↦ Cᶜ) hEq⟩
  have shift (ζ : Ordinal.{0}) : P ζ := by
    refine wellFounded_lt.induction ζ ?_
    intro δ ih A hA
    by_cases hZero : δ = 0
    · subst δ
      simpa only [add_zero] using hOpen A
        ((isSigma_one_iff X).mp (by simpa only [add_zero] using hA))
    have hδ : 0 < δ := bot_lt_iff_ne_bot.mpr hZero
    have hUpper : 1 < 1 + δ := by
      simpa only [add_zero] using (add_lt_add_iff_left (1 : Ordinal.{0})).mpr hδ
    obtain ⟨F, q, hq, hEq⟩ := hA.exists_iUnion_lowerPi hUpper
    have hOffset (n : ℕ) : ∃ ι : Ordinal.{0}, q n = 1 + ι ∧ ι < δ := by
      obtain ⟨ι, hι⟩ := exists_add_of_le (Order.one_le_iff_ne_zero.mpr (ne_of_gt (hq n).1))
      exact ⟨ι, hι, (add_lt_add_iff_left (1 : Ordinal.{0})).mp (hι ▸ (hq n).2.1)⟩
    choose ι hι hLt using hOffset
    choose D hD hTrace using fun n ↦ dual (ih (ι n) (hLt n)) (F n) (hι n ▸ (hq n).2.2)
    refine ⟨⋃ n, D n, IsSigma.lowerUnion (fun n ↦ r + ι n) D ?_ hD, ?_⟩
    · exact fun n ↦ ⟨hr.trans_le le_self_add, (add_lt_add_iff_left r).mpr (hLt n)⟩
    · rw [preimage_iUnion, hEq]
      exact iUnion_congr hTrace
  exact ⟨shift β, dual (shift β)⟩

end BorelHierarchy

/-- The additive and multiplicative trace bounds on an actual stage, at every offset. -/
-- @node: lem:lemma-unrelativize
theorem unrelativize (H : PolishSubgroup G) (a b : CountableOrdinal) :
    let S := soleckiStage H a
    letI : TopologicalSpace S.subgroup := S.topology
    (∀ A : Set S.subgroup, BorelHierarchy.IsSigma S.subgroup (1 + b.val) A →
      ∃ B : Set G, BorelHierarchy.IsSigma G (1 + a.val + b.val) B ∧ S.subgroup.subtype ⁻¹' B = A) ∧
    (∀ A : Set S.subgroup, BorelHierarchy.IsPi S.subgroup (1 + b.val) A →
      ∃ B : Set G, BorelHierarchy.IsPi G (1 + a.val + b.val) B ∧ S.subgroup.subtype ⁻¹' B = A) := by
  let S := soleckiStage H a
  exact @BorelHierarchy.trace_shift_of_open S.subgroup G S.topology inferInstance
    S.subgroup.subtype (1 + a.val) (zero_lt_one.trans_le le_self_add)
    (soleckiStage_openTrace_and_cumulative H a).1 b.val

end Papers.ComplexityPolishSubgroups20261115
