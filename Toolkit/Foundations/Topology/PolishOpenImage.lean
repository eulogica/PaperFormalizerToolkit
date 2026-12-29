module

public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Gδ subspaces and open continuous images of Polish spaces

A Gδ subset of a Polish space is Polish, and a second-countable metrizable space that is the image
of a Polish space under a continuous open map is Polish (A. S. Kechris, *Classical Descriptive Set
Theory*, Springer 1995, Theorems 3.11 and 8.19). For the second statement, embed the image densely
in its completion. The proof writes the image as a Gδ subset: every point of this subset determines
a decreasing sequence of basic open sets of the Polish space whose diameters tend to zero.
-/

@[expose] public section

namespace Toolkit.Foundations.Topology

open Filter Function Set TopologicalSpace _root_.Topology

/-- A Gδ subset of a Polish space is Polish in its inherited subtype topology.
Embed the subtype diagonally as a closed set in the product of the ambient space
and the open subspaces in a countable intersection representation. -/
theorem polishSpace_of_isGDelta {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {A : Set X} (hA : IsGδ A) : PolishSpace A := by
  obtain ⟨U, hU, rfl⟩ := hA.eq_iInter_nat
  have : ∀ n, IsCompletelyMetrizableSpace (U n) :=
    fun n ↦ (hU n).polishSpace.toIsCompletelyMetrizableSpace
  let f : (⋂ n, U n : Set X) → X × (∀ n, U n) :=
    fun x ↦ (x.val, fun n ↦ ⟨x.val, mem_iInter.mp x.property n⟩)
  have hf : Continuous f := continuous_subtype_val.prodMk <| continuous_pi fun n ↦
    continuous_subtype_val.subtype_mk (fun x ↦ mem_iInter.mp x.property n)
  have hproj : IsEmbedding (Prod.fst ∘ f) := IsEmbedding.subtypeVal
  have hEmbedding := IsEmbedding.of_comp hf continuous_fst hproj
  have hRange : range f = ⋂ n, {y : X × (∀ i, U i) | (y.2 n : X) = y.1} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_iInter.mpr fun _ ↦ rfl
    · intro hy
      have hEq (n : ℕ) : (y.2 n : X) = y.1 := mem_iInter.mp hy n
      have hy' : y.1 ∈ ⋂ n, U n := mem_iInter.mpr fun n ↦ hEq n ▸ (y.2 n).property
      refine ⟨⟨y.1, hy'⟩, Prod.ext rfl ?_⟩
      funext n
      exact Subtype.ext (hEq n).symm
  have hClosed : IsClosed (range f) := by
    rw [hRange]
    exact isClosed_iInter fun n ↦
      isClosed_eq (continuous_subtype_val.comp ((continuous_apply n).comp continuous_snd))
        continuous_fst
  exact (⟨hEmbedding, hClosed⟩ : IsClosedEmbedding f).polishSpace

private theorem exists_basis_shrink {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) {r : ℝ} (hr : 0 < r) :
    ∃ V : countableBasis X, x ∈ (V : Set X) ∧ (V : Set X) ⊆ U ∧
      ∀ a ∈ (V : Set X), ∀ b ∈ (V : Set X), dist a b < r := by
  have hhalf : 0 < r / 2 := by positivity
  obtain ⟨V, hV, hxV, hVU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
    (show x ∈ U ∩ Metric.ball x (r / 2) from ⟨hx, Metric.mem_ball_self hhalf⟩)
    (hU.inter Metric.isOpen_ball)
  refine ⟨⟨V, hV⟩, hxV, hVU.trans inter_subset_left, ?_⟩
  intro a ha b hb
  have ha' := Metric.mem_ball.mp (hVU ha).2
  have hb' := Metric.mem_ball.mp (hVU hb).2
  have htri := dist_triangle a x b
  rw [dist_comm x b] at htri
  linarith

/-- A continuous open image of a complete separable metric space is Gδ in
any metric space in which the image is embedded densely. -/
theorem isGDelta_range_of_continuous_open_surjection
    {X Y Z : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [MetricSpace Z] {f : X → Y} (hf : Continuous f)
    (hof : IsOpenMap f) (hs : Surjective f) {g : Y → Z} (hg : IsInducing g)
    (hd : DenseRange g) : IsGδ (range g) := by
  classical
  let B := countableBasis X
  let d (n : ℕ) := (1 : ℝ) / (n + 1)
  have hdpos (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hdlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hopen (i : B) : IsOpen (f '' (i : Set X)) := hof _ (isOpen_of_mem_countableBasis i.2)
  choose W hW hpre using fun i : B ↦ hg.isOpen_iff.mp (hopen i)
  let shrink (i j : B) (n : ℕ) := (j : Set X) ⊆ i ∧
    ∀ a ∈ (j : Set X), ∀ b ∈ (j : Set X), dist a b < d n
  let test (i : B) (n : ℕ) : Set Z := (W i)ᶜ ∪ ⋃ (j : B) (_ : shrink i j n), W j
  let T : Set Z := (⋃ i, W i) ∩ ⋂ (i : B) (n : ℕ), test i n
  have hT : IsGδ T := by
    refine (isOpen_iUnion hW).isGδ.inter (IsGδ.iInter fun i ↦ IsGδ.iInter fun n ↦ ?_)
    exact (hW i).isClosed_compl.isGδ.union
      (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ : shrink i j n ↦ hW j).isGδ
  suffices range g = T by rwa [this]
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    constructor
    · obtain ⟨x, rfl⟩ := hs y
      obtain ⟨i, hxi, _, _⟩ := exists_basis_shrink isOpen_univ (mem_univ x) (hdpos 0)
      refine mem_iUnion.mpr ⟨i, ?_⟩
      change f x ∈ g ⁻¹' W i
      rw [hpre i]
      exact mem_image_of_mem f hxi
    · refine mem_iInter.mpr fun i ↦ mem_iInter.mpr fun n ↦ ?_
      by_cases hy : g y ∈ W i
      · have hy' : y ∈ f '' (i : Set X) := by
          rw [← hpre i]
          exact hy
        obtain ⟨x, hxi, rfl⟩ := hy'
        obtain ⟨j, hxj, hji, hdj⟩ :=
          exists_basis_shrink (isOpen_of_mem_countableBasis i.2) hxi (hdpos n)
        refine Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨⟨hji, hdj⟩, ?_⟩⟩)
        change f x ∈ g ⁻¹' W j
        rw [hpre j]
        exact mem_image_of_mem f hxj
      · exact Or.inl hy
  · rintro ⟨hz₀, hz⟩
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hz₀
    have hstep (i : B) (n : ℕ) (hi : z ∈ W i) : ∃ j : B, shrink i j n ∧ z ∈ W j := by
      have hh := mem_iInter.mp (mem_iInter.mp hz i) n
      rcases hh with hleft | hright
      · exact (hleft hi).elim
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hright
        obtain ⟨hsj, hwj⟩ := mem_iUnion.mp hj
        exact ⟨j, hsj, hwj⟩
    choose next hn hw using hstep
    let stream : ℕ → {i : B // z ∈ W i} := Nat.rec ⟨i₀, hi₀⟩ fun n i ↦
      ⟨next i.1 n i.2, hw i.1 n i.2⟩
    let a (n : ℕ) : B := (stream n).1
    have hza (n : ℕ) : z ∈ W (a n) := (stream n).2
    have hsuc (n : ℕ) : shrink (a n) (a (n + 1)) n := hn (a n) n (hza n)
    have hanti : Antitone (fun n ↦ (a n : Set X)) :=
      antitone_nat_of_succ_le fun n ↦ (hsuc n).1
    have happrox (n : ℕ) : ∃ x ∈ (a (n + 1) : Set X), dist (g (f x)) z < d n := by
      obtain ⟨w, hwi, hwg⟩ := hd.inter_open_nonempty
        (W (a (n + 1)) ∩ Metric.ball z (d n)) ((hW _).inter Metric.isOpen_ball)
        ⟨z, hza (n + 1), Metric.mem_ball_self (hdpos n)⟩
      obtain ⟨y, rfl⟩ := hwg
      have hy : y ∈ f '' (a (n + 1) : Set X) := by
        rw [← hpre]
        exact hwi.1
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, Metric.mem_ball.mp hwi.2⟩
    choose x hx hdist using happrox
    have hCauchy : CauchySeq x := cauchySeq_iff_le_tendsto_0.mpr
      ⟨d, fun n ↦ (hdpos n).le, fun n m N hn hm ↦ ((hsuc N).2
        (x n) (hanti (Nat.succ_le_succ hn) (hx n))
        (x m) (hanti (Nat.succ_le_succ hm) (hx m))).le, hdlim⟩
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hlim := ((hg.continuous.comp hf).tendsto x₀).comp hx₀
    have hlim' : Tendsto (fun n ↦ g (f (x n))) atTop (𝓝 z) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le) hdlim
    exact ⟨f x₀, tendsto_nhds_unique hlim hlim'⟩

/-- A continuous open surjection from a Polish space onto a second-countable
metrizable space endows the latter's given topology with a complete metric. -/
theorem polishSpace_of_continuous_open_surjection {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [MetrizableSpace Y]
    [SecondCountableTopology Y] {f : X → Y} (hf : Continuous f) (hof : IsOpenMap f)
    (hs : Surjective f) : PolishSpace Y := by
  let := upgradeIsCompletelyMetrizable X
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let g : Y → UniformSpace.Completion Y := fun y ↦ y
  have hg : IsEmbedding g := UniformSpace.Completion.coe_isometry.isEmbedding
  have : PolishSpace (UniformSpace.Completion Y) := inferInstance
  have : PolishSpace (range g) := polishSpace_of_isGDelta
    (isGDelta_range_of_continuous_open_surjection hf hof hs hg.isInducing
      UniformSpace.Completion.denseRange_coe)
  exact hg.toHomeomorph.isClosedEmbedding.polishSpace

end Toolkit.Foundations.Topology
