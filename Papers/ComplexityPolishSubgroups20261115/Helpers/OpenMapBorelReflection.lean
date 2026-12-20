module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OrbitPointclassRestriction
public import Mathlib.Topology.MetricSpace.Polish

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace Order BorelHierarchy
open scoped Ordinal

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
  [TopologicalSpace Y] [PolishSpace Y] (p : X → Y)

private abbrev Fiber (y : Y) := ↥(p ⁻¹' ({y} : Set Y))

private def fiberDelta (U B : Set X) : Set Y :=
  {y | ¬ IsMeagre ((Subtype.val : Fiber p y → X) ⁻¹' U ∩ Subtype.val ⁻¹' B)}

private def fiberStar (U B : Set X) : Set Y :=
  {y | IsMeagre ((Subtype.val : Fiber p y → X) ⁻¹' U ∩ Subtype.val ⁻¹' Bᶜ)}

private theorem fiberPolish (hp : Continuous p) (y : Y) : PolishSpace (Fiber p y) :=
  (isClosed_singleton.preimage hp).polishSpace

private theorem fiberDelta_of_isOpen (hp : Continuous p) {U B : Set X}
    (hU : IsOpen U) (hB : IsOpen B) : fiberDelta p U B = p '' (U ∩ B) := by
  ext y
  let : PolishSpace (Fiber p y) := fiberPolish p hp y
  change (¬ IsMeagre ((Subtype.val : Fiber p y → X) ⁻¹' U ∩ Subtype.val ⁻¹' B)) ↔ _
  constructor
  · intro h
    have hne : ((Subtype.val : Fiber p y → X) ⁻¹' U ∩ Subtype.val ⁻¹' B).Nonempty := by
      by_contra hne
      exact h (Set.not_nonempty_iff_eq_empty.mp hne ▸ IsMeagre.empty)
    obtain ⟨x, hx⟩ := hne
    exact ⟨x.val, hx, mem_singleton_iff.mp x.property⟩
  · rintro ⟨x, hx, hxy⟩
    let π : Fiber p y → X := Subtype.val
    have hπ : Continuous π := continuous_subtype_val
    have hOpen := (hU.preimage hπ).inter (hB.preimage hπ)
    exact not_isMeagre_of_isOpen hOpen ⟨⟨x, mem_singleton_iff.mpr hxy⟩, hx⟩

omit [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y] in
private theorem fiberDelta_iUnion (U : Set X) (B : ℕ → Set X) :
    fiberDelta p U (⋃ n, B n) = ⋃ n, fiberDelta p U (B n) := by
  classical
  ext y
  change (¬ IsMeagre ((Subtype.val : Fiber p y → X) ⁻¹' U ∩ Subtype.val ⁻¹' (⋃ n, B n))) ↔ _
  rw [preimage_iUnion, inter_iUnion, mem_iUnion]
  exact ⟨fun h ↦ not_forall.mp fun hn ↦ h (isMeagre_iUnion hn),
    fun ⟨n, hn⟩ h ↦ hn (h.mono (subset_iUnion
      (fun k ↦ (Subtype.val : Fiber p y → X) ⁻¹' U ∩ Subtype.val ⁻¹' B k) n))⟩

private abbrev OpenBelow (U : Set X) := {V : countableBasis X // (V : Set X) ⊆ U}

private theorem fiberDelta_eq_iUnion_star (hp : Continuous p) {U B : Set X} (hU : IsOpen U)
    (hB : @MeasurableSet X (borel X) B) :
    fiberDelta p U B = ⋃ V : OpenBelow U, (p '' (V.val : Set X)) ∩ fiberStar p V.val B := by
  classical
  ext y
  let : PolishSpace (Fiber p y) := fiberPolish p hp y
  let π : Fiber p y → X := Subtype.val
  let : MeasurableSpace (Fiber p y) := borel _
  let : BorelSpace (Fiber p y) := ⟨rfl⟩
  let : MeasurableSpace X := borel _
  let : BorelSpace X := ⟨rfl⟩
  have hπ : Continuous π := continuous_subtype_val
  have hBM : BaireMeasurableSet (π ⁻¹' B) := (hB.preimage hπ.measurable).baireMeasurableSet
  change (¬ IsMeagre (π ⁻¹' U ∩ π ⁻¹' B)) ↔ _
  rw [mem_iUnion]
  constructor
  · intro h
    obtain ⟨O, hO, hOne, hSmall⟩ := VaughtTransforms.exists_open_of_baireMeasurable_nonmeagre
      ((hU.preimage hπ).baireMeasurableSet.inter hBM) h
    have hne : (O ∩ π ⁻¹' U).Nonempty := by
      by_contra hne
      apply not_isMeagre_of_isOpen hO hOne
      apply hSmall.mono
      intro x hx
      exact ⟨hx, fun hx' ↦ hne ⟨x, hx, hx'.1⟩⟩
    obtain ⟨x, hx⟩ := hne
    obtain ⟨W, hW, hPre⟩ := isOpen_induced_iff.mp hO
    change π ⁻¹' W = O at hPre
    have hxW : π x ∈ W := show x ∈ π ⁻¹' W by rw [hPre]; exact hx.1
    obtain ⟨V, hV, hxV, hSub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
      (show π x ∈ W ∩ U from ⟨hxW, hx.2⟩) (hW.inter hU)
    refine ⟨⟨⟨V, hV⟩, hSub.trans inter_subset_right⟩,
      ⟨⟨x.val, hxV, mem_singleton_iff.mp x.property⟩, ?_⟩⟩
    change IsMeagre (π ⁻¹' V ∩ π ⁻¹' Bᶜ)
    apply hSmall.mono
    intro u hu
    constructor
    · rw [← hPre]
      exact (hSub hu.1).1
    · exact fun hAll ↦ hu.2 hAll.2
  · rintro ⟨V, ⟨⟨x, hx, hxy⟩, hStar⟩⟩ hSmall
    let W : Set (Fiber p y) := π ⁻¹' (V.val : Set X)
    have hOpen : IsOpen W := ((isBasis_countableBasis X).isOpen V.val.property).preimage hπ
    have hne : W.Nonempty := ⟨⟨x, mem_singleton_iff.mpr hxy⟩, hx⟩
    apply not_isMeagre_of_isOpen hOpen hne
    change IsMeagre (W ∩ π ⁻¹' Bᶜ) at hStar
    refine (hStar.union hSmall).mono fun z hz ↦ ?_
    by_cases hb : π z ∈ B
    · exact Or.inr ⟨V.property hz, hb⟩
    · exact Or.inl ⟨hz, hb⟩

private theorem fiberDelta_isSigma (hp : Continuous p) (hOpen : IsOpenMap p)
    {α : Ordinal.{0}} {B : Set X} (hB : IsSigma X α B) :
    ∀ U : Set X, IsOpen U → IsSigma Y α (fiberDelta p U B) := by
  let : PseudoMetricSpace Y := pseudoMetrizableSpacePseudoMetric Y
  induction hB with
  | openSet h =>
    intro U hU
    rw [fiberDelta_of_isOpen p hp hU h]
    exact IsSigma.openSet (hOpen _ (hU.inter h))
  | @lowerUnion α β B hβ hB ih =>
    intro U hU
    have hStep (n : ℕ) : fiberDelta p U (B n) =
        ⋃ V : OpenBelow U, (p '' (V.val : Set X)) ∩ fiberStar p V.val (B n) := by
      let : MeasurableSpace X := borel _
      let : BorelSpace X := ⟨rfl⟩
      exact fiberDelta_eq_iUnion_star p hp hU (IsPi.measurable X (hB n))
    have hPieces (n : ℕ) (V : OpenBelow U) :
        ∃ C : ℕ → Set Y, (p '' (V.val : Set X)) ∩ fiberStar p V.val (B n) = ⋃ j, C j ∧
          ∀ j, IsPi Y (β n) (C j) := by
      have hV := (isBasis_countableBasis X).isOpen V.val.property
      have hv := hOpen _ hV
      have hStar : IsPi Y (β n) (fiberStar p V.val (B n)) := by
        change IsSigma Y (β n) (fiberStar p V.val (B n))ᶜ
        exact ih n _ hV
      by_cases hOne : β n = 1
      · obtain ⟨F, hF, _, hUnion, _⟩ := hv.exists_iUnion_isClosed
        have hClosed := isPi_one_iff Y |>.mp (hOne ▸ hStar)
        refine ⟨fun j ↦ F j ∩ fiberStar p V.val (B n), ?_, fun j ↦ ?_⟩
        · rw [← hUnion, iUnion_inter]
        · exact hOne.symm ▸ (isPi_one_iff Y).mpr ((hF j).inter hClosed)
      · have hTwo : 2 ≤ β n := by
          have hOneLt : (1 : Ordinal.{0}) < β n := lt_of_le_of_ne
            (Order.one_le_iff_ne_zero.mpr (ne_of_gt (hβ n).1)) (Ne.symm hOne)
          simpa only [one_add_one_eq_two] using Order.add_one_le_of_lt hOneLt
        have hPi := hStar.inter_isGδ_of_two_le hTwo hv.isGδ
        refine ⟨fun _ ↦ (p '' (V.val : Set X)) ∩ fiberStar p V.val (B n), ?_, ?_⟩
        · ext y
          exact ⟨fun h ↦ mem_iUnion.mpr ⟨0, h⟩, fun h ↦ (mem_iUnion.mp h).choose_spec⟩
        · intro _
          simpa only [inter_comm] using hPi
    choose C hC hCpi using hPieces
    have hEq : (⋃ n, ⋃ V, ⋃ j, C n V j) =
        ⋃ i : ℕ × (OpenBelow U × ℕ), C i.1 i.2.1 i.2.2 := by
      ext y
      simp only [mem_iUnion, Prod.exists]
    rw [fiberDelta_iUnion]
    simp_rw [hStep, hC]
    rw [hEq]
    exact IsSigma.iUnion_lowerPi ((hβ 0).1.trans (hβ 0).2) _ (fun i ↦ β i.1)
      (fun i ↦ ⟨(hβ i.1).1, (hβ i.1).2, hCpi i.1 i.2.1 i.2.2⟩)

private theorem fiberDelta_saturated (hp : Continuous p) (hSurj : Function.Surjective p)
    (A : Set Y) : fiberDelta p univ (p ⁻¹' A) = A := by
  ext y
  let : PolishSpace (Fiber p y) := fiberPolish p hp y
  obtain ⟨x, hx⟩ := hSurj y
  let : Nonempty (Fiber p y) := ⟨⟨x, mem_singleton_iff.mpr hx⟩⟩
  have hAt (z : Fiber p y) : p z.val = y := mem_singleton_iff.mp z.property
  change ¬ IsMeagre ((Subtype.val : Fiber p y → X) ⁻¹' univ ∩ Subtype.val ⁻¹' (p ⁻¹' A)) ↔ y ∈ A
  simp only [preimage_univ, univ_inter]
  by_cases hy : y ∈ A
  · have he : (Subtype.val : Fiber p y → X) ⁻¹' (p ⁻¹' A) = univ := by
      ext z
      simp [hAt z, hy]
    rw [he]
    exact iff_of_true (not_isMeagre_of_isOpen isOpen_univ univ_nonempty) hy
  · have he : (Subtype.val : Fiber p y → X) ⁻¹' (p ⁻¹' A) = ∅ := by
      ext z
      simp [hAt z, hy]
    rw [he]
    exact iff_of_false (not_not_intro IsMeagre.empty) hy

/-- A continuous open surjection between Polish spaces reflects the additive
pointclass of a saturated inverse image. -/
theorem isSigma_of_continuous_open_surjective_preimage (hp : Continuous p) (hOpen : IsOpenMap p)
    (hSurj : Function.Surjective p) {α : Ordinal.{0}} {A : Set Y}
    (hA : IsSigma X α (p ⁻¹' A)) : IsSigma Y α A := by
  have h := fiberDelta_isSigma p hp hOpen hA univ isOpen_univ
  simpa only [fiberDelta_saturated p hp hSurj] using h

/-- A continuous open surjection between Polish spaces reflects the
multiplicative pointclass of a saturated inverse image. -/
theorem isPi_of_continuous_open_surjective_preimage (hp : Continuous p) (hOpen : IsOpenMap p)
    (hSurj : Function.Surjective p) {α : Ordinal.{0}} {A : Set Y}
    (hA : IsPi X α (p ⁻¹' A)) : IsPi Y α A := by
  change IsSigma Y α Aᶜ
  change IsSigma X α (p ⁻¹' A)ᶜ at hA
  exact isSigma_of_continuous_open_surjective_preimage p hp hOpen hSurj
    (by simpa only [preimage_compl] using hA)

end Papers.ComplexityPolishSubgroups20261115
