module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.ClosedCoverScheme
public import Papers.ComplexityPolishSubgroups20261115.Foundations.MeasurableSchemeSelection
public import Papers.ComplexityPolishSubgroups20261115.Foundations.OrbitFiberTests
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRefinement
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set MeasureTheory

variable {H X Y : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [PolishSpace H] [MulAction H X]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
  [ContinuousSMul H X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [PolishSpace Y]

/-- For a Borel reduction of a continuous Polish group action to a Borel
equivalence relation, the saturation of the image is Borel and has a Borel
selection of source representatives. This is the orbit-action case of the
classwise embedding used in the manuscript. -/
theorem measurable_saturation_and_select_orbit (F : Setoid Y)
    (hF : MeasurableSet {p : Y × Y | F.r p.1 p.2})
    (f : X → Y) (hf : Measurable f)
    (hfRed : ∀ x x', (∃ g : H, g • x = x') ↔ F.r (f x) (f x')) :
    let C : Set Y := {y | ∃ x, F.r (f x) y}
    MeasurableSet C ∧ ∃ g : C → X, Measurable g ∧ ∀ y, F.r (f (g y)) y.val := by
  classical
  let C : Set Y := {y | ∃ x, F.r (f x) y}
  let P : Set (Y × X) := {p | F.r (f p.2) p.1}
  change MeasurableSet C ∧ ∃ g : C → X, Measurable g ∧ ∀ y, F.r (f (g y)) y.val
  have hP : MeasurableSet P := hF.preimage ((hf.comp measurable_snd).prodMk measurable_fst)
  let π : P → Y := fun p ↦ p.val.1
  have hπ : Measurable π := measurable_fst.comp measurable_subtype_coe
  let _ : StandardBorelSpace P := hP.standardBorel
  let x₀ : X := Classical.choice inferInstance
  let _ : Nonempty P := ⟨⟨(f x₀, x₀), F.iseqv.refl _⟩⟩
  obtain ⟨t₀, hBorel₀, hPolish₀⟩ := (hP.standardBorel : StandardBorelSpace P).polish
  obtain ⟨t, _, hPolish, hBorel, hπCont⟩ :=
    @PotentialComplexity.exists_polish_refinement_making_measurable_continuous P Y
      t₀ hPolish₀ inferInstance hBorel₀ inferInstance inferInstance inferInstance inferInstance π hπ
  have hMeasEq : inferInstanceAs (MeasurableSpace P) = @borel P t :=
    (@BorelSpace.measurable_eq P t₀ _ hBorel₀).trans hBorel.symm
  let _ : TopologicalSpace P := t
  let _ : PolishSpace P := hPolish
  let _ : BorelSpace P := ⟨hMeasEq⟩
  let := TopologicalSpace.upgradeIsCompletelyMetrizable P
  obtain ⟨center, hDense⟩ := TopologicalSpace.exists_dense_seq P
  let S := closedCoverScheme center
  let R : List ℕ → Set (Y × X) := fun s ↦ Subtype.val '' S s
  have hR (s : List ℕ) : MeasurableSet (R s) :=
    (MeasurableEmbedding.subtype_coe hP).measurableSet_image' (isClosed_closedCoverScheme center s).measurableSet
  choose test hTestMeas hTest using fun s ↦
    exists_measurableSet_orbitFiberTest F hF f hf hfRed (hR s)
  let Q : List ℕ → Set C := fun s ↦ Subtype.val ⁻¹' (test s)ᶜ
  have hQ (s : List ℕ) : MeasurableSet (Q s) := (hTestMeas s).compl.preimage measurable_subtype_coe
  have hRoot (y : C) : y ∈ Q [] := by
    obtain ⟨x, hx⟩ := y.property
    change y.val ∉ test []
    intro hy
    have hMeagre := (hTest [] hx).mp hy
    apply not_isMeagre_of_isOpen (s := (univ : Set H)) isOpen_univ ⟨1, mem_univ _⟩
    apply hMeagre.mono
    intro a _
    have hag : F.r (f x) (f (a • x)) := (hfRed x (a • x)).mp ⟨a, rfl⟩
    have hP' : (y.val, a • x) ∈ P := F.iseqv.trans (F.iseqv.symm hag) hx
    exact ⟨⟨(y.val, a • x), hP'⟩, mem_univ _, rfl⟩
  have hExtend (y : C) (s : List ℕ) (hy : y ∈ Q s) : ∃ k, y ∈ Q (k :: s) := by
    obtain ⟨x, hx⟩ := y.property
    have hLarge : ¬ IsMeagre {a : H | (y.val, a • x) ∈ R s} := by
      exact fun hm ↦ hy ((hTest s hx).mpr hm)
    by_contra h
    apply hLarge
    have hUnion : R s = ⋃ k, R (k :: s) := by
      change Subtype.val '' S s = ⋃ k, Subtype.val '' S (k :: s)
      rw [← image_iUnion, closedCoverScheme_cover center hDense s]
    rw [hUnion]
    have hEq : {a : H | (y.val, a • x) ∈ ⋃ k, R (k :: s)} =
        ⋃ k, {a : H | (y.val, a • x) ∈ R (k :: s)} := by
      ext a
      simp only [mem_ofPred_eq, mem_iUnion]
    rw [hEq]
    exact isMeagre_iUnion fun k ↦ (hTest (k :: s) hx).mp (not_not.mp (not_exists.mp h k))
  have hWitness (y : C) (s : List ℕ) (hy : y ∈ Q s) : ∃ z ∈ S s, π z = y.val := by
    obtain ⟨x, hx⟩ := y.property
    have hLarge : ¬ IsMeagre {a : H | (y.val, a • x) ∈ R s} :=
      fun hm ↦ hy ((hTest s hx).mpr hm)
    have hne : {a : H | (y.val, a • x) ∈ R s}.Nonempty := by
      by_contra h
      exact hLarge (Set.not_nonempty_iff_eq_empty.mp h ▸ IsMeagre.empty)
    obtain ⟨_, ⟨z, hz, hEq⟩⟩ := hne
    exact ⟨z, hz, congrArg Prod.fst hEq⟩
  obtain ⟨chooseRepresentative, hChoose, hChooseπ⟩ :=
    BorelBranchChoice.exists_measurable_fiber_selector_of_scheme hπCont C S
      (isClosed_closedCoverScheme center) (closedCoverScheme_antitone center)
      (closedCoverScheme_vanishingDiam center) Q hQ hRoot hExtend hWitness
  let πC : P → C := fun p ↦ ⟨π p, ⟨p.val.2, p.property⟩⟩
  have hπC : Measurable πC := hπ.subtype_mk
  let graph : Set P := {p | chooseRepresentative (πC p) = p}
  have hGraph : MeasurableSet graph := measurableSet_eq_fun (hChoose.comp hπC) measurable_id
  have hInj : InjOn π graph := by
    intro p hp q hq he
    change chooseRepresentative (πC p) = p at hp
    change chooseRepresentative (πC q) = q at hq
    exact hp.symm.trans ((congrArg chooseRepresentative (Subtype.ext he)).trans hq)
  have hC : π '' graph = C := by
    ext y
    constructor
    · rintro ⟨p, _, rfl⟩
      exact (πC p).property
    · intro hy
      let y' : C := ⟨y, hy⟩
      have hChoice := hChooseπ y'
      exact ⟨chooseRepresentative y', congrArg chooseRepresentative (Subtype.ext hChoice), hChoice⟩
  refine ⟨hC ▸ hGraph.image_of_measurable_injOn hπ hInj, fun y ↦ (chooseRepresentative y).val.2,
    (measurable_snd.comp measurable_subtype_coe).comp hChoose, ?_⟩
  intro y
  rw [← hChooseπ y]
  exact (chooseRepresentative y).property

end Papers.ComplexityPolishSubgroups20261115
