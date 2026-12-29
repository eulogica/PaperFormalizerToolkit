module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Urysohn
public import Mathlib.Order.Ideal
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.SpecificLimits.Basic

/-! One-point extensions of finite metric spaces and the metric back-and-forth method. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open TopologicalSpace Filter
open scoped ENNReal Topology

/-- For [points of a metric space](hyp:a) and [real numbers](hyp:f), [the numbers are possible
distances of a new point to the given points](goal): this is Katetov's condition. -/
def IsKatetov {ι : Type u} {Y : Type u} [MetricSpace Y] (a : ι → Y) (f : ι → ℝ) : Prop :=
  ∀ i j, f i ≤ f j + dist (a i) (a j) ∧ dist (a i) (a j) ≤ f i + f j

/-- A metric space has [the one-point extension property](goal) if every family of possible
distances to finitely many points, bounded by one if the diameter parameter is one, is attained at
a point of the space. -/
def HasPointExtension (r : ℝ≥0∞) (Y : Type u) [MetricSpace Y] : Prop :=
  ∀ (ι : Type u) [Finite ι] (a : ι → Y) (f : ι → ℝ), IsKatetov a f → (r = 1 → ∀ i, f i ≤ 1) →
    ∃ y, ∀ i, dist y (a i) = f i

/-- [Possible distances](hyp:h) [are nonnegative](goal). -/
lemma IsKatetov.nonneg {ι Y : Type u} [MetricSpace Y] {a : ι → Y} {f : ι → ℝ} (h : IsKatetov a f)
    (i : ι) : 0 ≤ f i := by
  have h1 := (h i i).2
  rw [dist_self] at h1
  linarith

/-- The metric space obtained from [a metric space](hyp:A) by adding [a point with given positive
distances](hyp:hf,hpos), as [a metric on the type with one more element](goal). -/
@[instance_reducible]
noncomputable def pointExtensionMetric {A : Type u} [MetricSpace A] (f : A → ℝ)
    (hf : IsKatetov (fun a : A ↦ a) f) (hpos : ∀ a, 0 < f a) : MetricSpace (Option A) where
  dist x y := match x, y with
    | none, none => 0
    | none, some b => f b
    | some a, none => f a
    | some a, some b => dist a b
  dist_self x := by cases x <;> simp
  dist_comm x y := by cases x <;> cases y <;> simp [dist_comm]
  dist_triangle x y z := by
    rcases x with _ | a <;> rcases y with _ | b <;> rcases z with _ | c
    · simp
    · simp
    · change 0 ≤ f b + f b
      linarith [hpos b]
    · change f c ≤ f b + dist b c
      rw [dist_comm]
      exact (hf c b).1
    · simp
    · exact (hf a c).2
    · exact (add_comm _ _).trans_ge (hf a b).1
    · exact dist_triangle a b c
  eq_of_dist_eq_zero {x y} h := by
    rcases x with _ | a <;> rcases y with _ | b
    · rfl
    · exact absurd h (hpos b).ne'
    · exact absurd h (hpos a).ne'
    · exact congrArg some (dist_eq_zero.mp h)

/-- [A space with the specification of the Urysohn space](hyp:h) [has the one-point extension
property](goal). -/
theorem UrysohnSpecification.hasPointExtension (U : ℝ≥0∞ → Type u) [∀ r, MetricSpace (U r)]
    {r : ℝ≥0∞} (h : UrysohnSpecification U r) : HasPointExtension r (U r) := by
  classical
  obtain ⟨hne, -, -, hb, huniv, hhom⟩ := h
  intro ι _ a f hf hf1
  by_cases hz : ∃ i, f i = 0
  · obtain ⟨i, hi⟩ := hz
    refine ⟨a i, fun j ↦ le_antisymm ?_ ?_⟩
    · simpa [hi] using (hf i j).2
    · simpa [hi, dist_comm] using (hf j i).1
  have hpos (i : ι) : 0 < f i := lt_of_le_of_ne (hf.nonneg i) fun h ↦ hz ⟨i, h.symm⟩
  let A : Finset (U r) := (Set.finite_range a).toFinset
  have hA (x : A) : ∃ i, a i = x := (Set.finite_range a).mem_toFinset.mp x.property
  choose s hs using hA
  have hfs (i : ι) (hi : a i ∈ A) : f (s ⟨a i, hi⟩) = f i := by
    have h1 := hs ⟨a i, hi⟩
    refine le_antisymm ?_ ?_
    · simpa [h1] using (hf (s ⟨a i, hi⟩) i).1
    · simpa [h1] using (hf i (s ⟨a i, hi⟩)).1
  have hfA : IsKatetov (fun x : A ↦ x) fun x ↦ f (s x) := by
    intro x y
    have h1 := hf (s x) (s y)
    rwa [hs, hs] at h1
  let _ : MetricSpace (Option A) := pointExtensionMetric (fun x : A ↦ f (s x)) hfA fun x ↦ hpos _
  have hdist (x y : A) : dist (some x) (some y) = dist x y := rfl
  have hdist' (x : A) : dist (none : Option A) (some x) = f (s x) := rfl
  obtain ⟨g, hg⟩ := huniv (Option A) fun hr x y ↦ by
    rcases x with _ | x <;> rcases y with _ | y
    · exact (dist_self (none : Option A)).trans_le zero_le_one
    · exact hf1 hr _
    · exact hf1 hr _
    · exact (hb hr).1 _ _
  let g' (x : A) : U r := g (some x)
  have hg' : Isometry g' := fun x y ↦ (hg (some x) (some y)).trans (by
    rw [edist_dist, edist_dist, hdist])
  let B : Finset (U r) := Finset.univ.image g'
  have hB (y : B) : ∃ x, g' x = y := by simpa [B] using y.property
  let e : A ≃ᵢ B :=
    { toFun := fun x ↦ ⟨g' x, by simp [B]⟩
      invFun := fun y ↦ (hB y).choose
      left_inv := fun x ↦ hg'.injective (hB ⟨g' x, by simp [B]⟩).choose_spec
      right_inv := fun y ↦ Subtype.ext (hB y).choose_spec
      isometry_toFun := fun x y ↦ hg' x y }
  obtain ⟨E, hE⟩ := hhom A B e
  refine ⟨E.symm (g none), fun i ↦ ?_⟩
  have hi : a i ∈ A := (Set.finite_range a).mem_toFinset.mpr ⟨i, rfl⟩
  have h1 : E (a i) = g (some ⟨a i, hi⟩) := hE ⟨a i, hi⟩
  rw [← E.dist_eq, E.apply_symm_apply, h1, hg.dist_eq, hdist', hfs]

section BackAndForth

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

/-- A set of pairs of points of two metric spaces is [the graph of an isometry](goal) if the
distances of the first and second coordinates of any two pairs are equal. -/
def MetricGraph (S : Set (X × Y)) : Prop := ∀ z ∈ S, ∀ w ∈ S, dist z.1 w.1 = dist z.2 w.2

/-- [The graph of an isometry with a dense first projection](hyp:hS,hd) into a complete space
[is contained in the graph of an isometry on the whole space](goal). -/
lemma MetricGraph.exists_isometry [CompleteSpace Y] {S : Set (X × Y)} (hS : MetricGraph S)
    (hd : Dense (Prod.fst '' S)) : ∃ Φ : X → Y, Isometry Φ ∧ ∀ z ∈ S, Φ z.1 = z.2 := by
  have hex (x : X) : ∃ (z : ℕ → X × Y) (y : Y), (∀ n, z n ∈ S) ∧
      Tendsto (fun n ↦ (z n).1) atTop (𝓝 x) ∧ Tendsto (fun n ↦ (z n).2) atTop (𝓝 y) := by
    obtain ⟨s, hs, hsx⟩ := mem_closure_iff_seq_limit.mp (hd x)
    choose z hz hzs using hs
    have hsx' : Tendsto (fun n ↦ (z n).1) atTop (𝓝 x) := by simpa only [hzs] using hsx
    have hc : CauchySeq fun n ↦ (z n).2 := by
      have h1 := hsx'.cauchySeq
      rw [Metric.cauchySeq_iff] at h1 ⊢
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := h1 ε hε
      exact ⟨n₀, fun m hm n hn ↦ (hS _ (hz m) _ (hz n)).symm.trans_lt (hn₀ m hm n hn)⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨z, y, hz, hsx', hy⟩
  choose z Φ hz hzx hzy using hex
  refine ⟨Φ, Isometry.of_dist_eq fun x x' ↦ ?_, fun w hw ↦ ?_⟩
  · refine tendsto_nhds_unique ((hzy x).dist (hzy x')) (((hzx x).dist (hzx x')).congr fun n ↦ ?_)
    exact hS _ (hz x n) _ (hz x' n)
  · refine tendsto_nhds_unique (hzy w.1) (tendsto_iff_dist_tendsto_zero.mpr ?_)
    refine (tendsto_iff_dist_tendsto_zero.mp (hzx w.1)).congr fun n ↦ ?_
    exact hS _ (hz w.1 n) _ hw

/-- [A finite graph of an isometry](hyp:hS) [can be enlarged so that a given point belongs to its
first projection](goal) if the second space has [the one-point extension property](hyp:hY) and
the first one [has the diameter bound](hyp:hX). -/
lemma MetricGraph.exists_forth {r : ℝ≥0∞} (hX : r = 1 → ∀ x x' : X, dist x x' ≤ 1)
    (hY : HasPointExtension r Y) {S : Set (X × Y)} (hS : MetricGraph S) (hfin : S.Finite) (x : X) :
    ∃ S' : Set (X × Y), (MetricGraph S' ∧ S'.Finite) ∧ S ⊆ S' ∧ ∃ z ∈ S', z.1 = x := by
  have : Finite S := hfin
  obtain ⟨y, hy⟩ := hY S (fun z ↦ z.val.2) (fun z ↦ dist x z.val.1) (fun z w ↦ by
      rw [← hS _ z.property _ w.property]
      refine ⟨?_, ?_⟩
      · rw [dist_comm z.val.1]
        exact dist_triangle _ _ _
      · change dist z.val.1 w.val.1 ≤ dist x z.val.1 + dist x w.val.1
        rw [dist_comm x z.val.1]
        exact dist_triangle _ _ _) fun hr z ↦ hX hr _ _
  refine ⟨insert (x, y) S, ⟨?_, hfin.insert _⟩, Set.subset_insert _ _, (x, y),
    Set.mem_insert _ _, rfl⟩
  rintro z (rfl | hz) w (rfl | hw)
  · rw [dist_self, dist_self]
  · exact (hy ⟨w, hw⟩).symm
  · rw [dist_comm, dist_comm z.2]
    exact (hy ⟨z, hz⟩).symm
  · exact hS z hz w hw

/-- [A metric space with the one-point extension property](hyp:hZ) [is nonempty](goal). -/
lemma HasPointExtension.nonempty {r : ℝ≥0∞} {Z : Type u} [MetricSpace Z]
    (hZ : HasPointExtension r Z) : Nonempty Z := by
  obtain ⟨z, -⟩ := hZ PEmpty PEmpty.elim PEmpty.elim (fun i ↦ i.elim) fun _ i ↦ i.elim
  exact ⟨z⟩

/-- Let two complete separable metric spaces [have the one-point extension property](hyp:hX,hY) and
[diameter at most one if the diameter parameter is one](hyp:hX1,hY1). [A finite graph of an
isometry](hyp:hS,hfin) [is contained in the graph of an isometry of the first space onto the
second](goal). -/
theorem exists_isometryEquiv_extending {r : ℝ≥0∞} [CompleteSpace X] [CompleteSpace Y]
    [SeparableSpace X] [SeparableSpace Y] (hX1 : r = 1 → ∀ x x' : X, dist x x' ≤ 1)
    (hY1 : r = 1 → ∀ y y' : Y, dist y y' ≤ 1) (hX : HasPointExtension r X)
    (hY : HasPointExtension r Y) {S : Set (X × Y)} (hS : MetricGraph S) (hfin : S.Finite) :
    ∃ E : X ≃ᵢ Y, ∀ z ∈ S, E z.1 = z.2 := by
  have := hX.nonempty
  have := hY.nonempty
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_dense_seq Y
  let P := {S : Set (X × Y) // MetricGraph S ∧ S.Finite}
  have hback (S : P) (y : Y) : ∃ S' : P, S ≤ S' ∧ ∃ z ∈ S'.val, z.2 = y := by
    have hsw : MetricGraph (Prod.swap '' S.val) := by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
      exact (S.property.1 z hz w hw).symm
    obtain ⟨T, ⟨hT, hTf⟩, hST, z, hz, hzy⟩ :=
      hsw.exists_forth hY1 hX (S.property.2.image _) y
    refine ⟨⟨Prod.swap '' T, ?_, hTf.image _⟩, fun w hw ↦ ⟨w.swap, hST ⟨w, hw, rfl⟩, w.swap_swap⟩,
      z.swap, ⟨z, hz, rfl⟩, hzy⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    exact (hT z hz w hw).symm
  let 𝒟 : ℕ ⊕ ℕ → Order.Cofinal P := Sum.elim
    (fun n ↦ ⟨{S | ∃ z ∈ S.val, z.1 = a n}, fun S ↦ by
      obtain ⟨S', h1, h2, h3⟩ := S.property.1.exists_forth hX1 hY S.property.2 (a n)
      exact ⟨⟨S', h1⟩, h3, h2⟩⟩)
    fun n ↦ ⟨{S | ∃ z ∈ S.val, z.2 = b n}, fun S ↦ by
      obtain ⟨S', h1, h2⟩ := hback S (b n)
      exact ⟨S', h2, h1⟩⟩
  let S₀ : P := ⟨S, hS, hfin⟩
  let s := Order.sequenceOfCofinals S₀ 𝒟
  have hs : Monotone s := Order.sequenceOfCofinals.monotone _ 𝒟
  let T : Set (X × Y) := ⋃ n, (s n).val
  have hT : MetricGraph T := by
    intro z hz w hw
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hw
    exact (s (max m n)).property.1 z (hs (le_max_left m n) hm) w (hs (le_max_right m n) hn)
  have hTa (n : ℕ) : ∃ z ∈ T, z.1 = a n := by
    obtain ⟨z, hz, h⟩ := Order.sequenceOfCofinals.encode_mem S₀ 𝒟 (.inl n)
    exact ⟨z, Set.mem_iUnion.mpr ⟨_, hz⟩, h⟩
  have hTb (n : ℕ) : ∃ z ∈ T, z.2 = b n := by
    obtain ⟨z, hz, h⟩ := Order.sequenceOfCofinals.encode_mem S₀ 𝒟 (.inr n)
    exact ⟨z, Set.mem_iUnion.mpr ⟨_, hz⟩, h⟩
  obtain ⟨Φ, hΦ, hΦT⟩ := hT.exists_isometry (ha.mono (by
    rintro _ ⟨n, rfl⟩
    obtain ⟨z, hz, h⟩ := hTa n
    exact ⟨z, hz, h⟩))
  have hsurj : Function.Surjective Φ := by
    have hr : IsClosed (Set.range Φ) := hΦ.isClosedEmbedding.isClosed_range
    have hdr : Dense (Set.range Φ) := hb.mono (by
      rintro _ ⟨n, rfl⟩
      obtain ⟨z, hz, h⟩ := hTb n
      exact ⟨z.1, (hΦT z hz).trans h⟩)
    exact Set.range_eq_univ.mp (hr.closure_eq ▸ hdr.closure_eq)
  refine ⟨⟨Equiv.ofBijective Φ ⟨hΦ.injective, hsurj⟩, hΦ⟩, fun z hz ↦ ?_⟩
  exact hΦT z (Set.mem_iUnion.mpr ⟨0, hz⟩)

/-- [Two complete separable metric spaces with the one-point extension property](hyp:hX,hY), of
[diameter at most one if the diameter parameter is one](hyp:hX1,hY1), [are isometric](goal). -/
theorem exists_isometryEquiv {r : ℝ≥0∞} [CompleteSpace X] [CompleteSpace Y] [SeparableSpace X]
    [SeparableSpace Y] (hX1 : r = 1 → ∀ x x' : X, dist x x' ≤ 1)
    (hY1 : r = 1 → ∀ y y' : Y, dist y y' ≤ 1) (hX : HasPointExtension r X)
    (hY : HasPointExtension r Y) : Nonempty (X ≃ᵢ Y) :=
  (exists_isometryEquiv_extending hX1 hY1 hX hY (S := ∅) (fun _ hz ↦ hz.elim)
    Set.finite_empty).nonempty

/-- [A separable metric space of diameter at most one if the diameter parameter is one](hyp:hX1)
[embeds isometrically into every complete metric space with the one-point extension
property](goal). -/
theorem exists_isometry_of_hasPointExtension {r : ℝ≥0∞} [CompleteSpace Y] [SeparableSpace X]
    (hX1 : r = 1 → ∀ x x' : X, dist x x' ≤ 1) (hY : HasPointExtension r Y) :
    ∃ f : X → Y, Isometry f := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq X
  let P := {S : Set (X × Y) // MetricGraph S ∧ S.Finite}
  let 𝒟 : ℕ → Order.Cofinal P := fun n ↦ ⟨{S | ∃ z ∈ S.val, z.1 = a n}, fun S ↦ by
    obtain ⟨S', h1, h2, h3⟩ := S.property.1.exists_forth hX1 hY S.property.2 (a n)
    exact ⟨⟨S', h1⟩, h3, h2⟩⟩
  let S₀ : P := ⟨∅, fun z hz ↦ hz.elim, Set.finite_empty⟩
  let s := Order.sequenceOfCofinals S₀ 𝒟
  have hs : Monotone s := Order.sequenceOfCofinals.monotone _ 𝒟
  let T : Set (X × Y) := ⋃ n, (s n).val
  have hT : MetricGraph T := by
    intro z hz w hw
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hw
    exact (s (max m n)).property.1 z (hs (le_max_left m n) hm) w (hs (le_max_right m n) hn)
  obtain ⟨Φ, hΦ, -⟩ := hT.exists_isometry (ha.mono (by
    rintro _ ⟨n, rfl⟩
    obtain ⟨z, hz, h⟩ := Order.sequenceOfCofinals.encode_mem S₀ 𝒟 n
    exact ⟨z, Set.mem_iUnion.mpr ⟨_, hz⟩, h⟩))
  exact ⟨Φ, hΦ⟩

end BackAndForth

section Approximate

variable {X : Type u} [MetricSpace X]

/-- [Possible positive distances to finitely many points](hyp:hf,hpos), [bounded by one if the
diameter parameter is one](hyp:hf1), [extend to possible positive distances to all points with the
same bound](goal). -/
lemma IsKatetov.exists_extension {r : ℝ≥0∞} (hX1 : r = 1 → ∀ x x' : X, dist x x' ≤ 1) {ι : Type u}
    [Finite ι] [Nonempty ι] {a : ι → X} {f : ι → ℝ} (hf : IsKatetov a f) (hpos : ∀ i, 0 < f i)
    (hf1 : r = 1 → ∀ i, f i ≤ 1) :
    ∃ F : X → ℝ, IsKatetov (fun x : X ↦ x) F ∧ (∀ i, F (a i) = f i) ∧ (∀ x, 0 < F x) ∧
      (r = 1 → ∀ x, F x ≤ 1) := by
  have hmin (x : X) : ∃ i, ∀ j, f i + dist x (a i) ≤ f j + dist x (a j) :=
    Finite.exists_min fun i ↦ f i + dist x (a i)
  choose i hi using hmin
  let F₀ (x : X) : ℝ := f (i x) + dist x (a (i x))
  have hF₀ : IsKatetov (fun x : X ↦ x) F₀ := by
    intro x y
    constructor
    · refine (hi x (i y)).trans ?_
      change _ ≤ (f (i y) + dist y (a (i y))) + dist x y
      linarith [dist_triangle x y (a (i y))]
    · change dist x y ≤ (f (i x) + dist x (a (i x))) + (f (i y) + dist y (a (i y)))
      have h1 := (hf (i x) (i y)).2
      have h2 := dist_triangle4 x (a (i x)) (a (i y)) y
      rw [dist_comm (a (i y)) y] at h2
      linarith
  have hF₀pos (x : X) : 0 < F₀ x := add_pos_of_pos_of_nonneg (hpos _) dist_nonneg
  have hF₀a (j : ι) : F₀ (a j) = f j := by
    refine le_antisymm ((hi (a j) j).trans_eq (by rw [dist_self, add_zero])) ?_
    exact (hf j (i (a j))).1
  by_cases hr : r = 1
  · refine ⟨fun x ↦ min 1 (F₀ x), fun x y ↦ ⟨?_, ?_⟩, fun j ↦ ?_, fun x ↦ lt_min one_pos (hF₀pos x),
      fun _ x ↦ min_le_left _ _⟩
    · have h1 := (hF₀ x y).1
      have h2 : 0 ≤ dist x y := dist_nonneg
      change min 1 (F₀ x) ≤ min 1 (F₀ y) + dist x y
      rcases min_choice 1 (F₀ y) with h | h <;> rw [h]
      · linarith [min_le_left 1 (F₀ x)]
      · linarith [min_le_right 1 (F₀ x)]
    · have h1 := (hF₀ x y).2
      have h2 := hX1 hr x y
      change dist x y ≤ min 1 (F₀ x) + min 1 (F₀ y)
      rcases min_choice 1 (F₀ x) with h | h <;> rcases min_choice 1 (F₀ y) with h' | h' <;>
        rw [h, h'] <;> linarith [hF₀pos x, hF₀pos y]
    · change min 1 (F₀ (a j)) = f j
      rw [hF₀a, min_eq_right (hf1 hr j)]
  · exact ⟨F₀, hF₀, hF₀a, hF₀pos, fun h ↦ absurd h hr⟩

/-- If in [a complete metric space](hyp:hX1) [possible positive distances to finitely many points
are attained approximately](hyp:happ), then [the space has the one-point extension
property](goal). -/
theorem hasPointExtension_of_approximate {r : ℝ≥0∞} [CompleteSpace X] [Nonempty X]
    (happ : ∀ (ι : Type u) [Finite ι] [Nonempty ι] (a : ι → X) (f : ι → ℝ), IsKatetov a f →
      (∀ i, 0 < f i) → (r = 1 → ∀ i, f i ≤ 1) → ∀ ε > 0, ∃ x, ∀ i, |dist x (a i) - f i| ≤ ε) :
    HasPointExtension r X := by
  intro ι _ a f hf hf1
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨Classical.arbitrary X, fun i ↦ isEmptyElim i⟩
  by_cases hz : ∃ i, f i = 0
  · obtain ⟨i, hi⟩ := hz
    refine ⟨a i, fun j ↦ le_antisymm ?_ ?_⟩
    · simpa [hi] using (hf i j).2
    · simpa [hi, dist_comm] using (hf j i).1
  have hpos (i : ι) : 0 < f i := lt_of_le_of_ne (hf.nonneg i) fun h ↦ hz ⟨i, h.symm⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
  let c := min (f i₀) 1
  have hc : 0 < c := lt_min (hpos i₀) one_pos
  let e (n : ℕ) : ℝ := c * (1 / 2) ^ n
  have he (n : ℕ) : 0 < e n := by positivity
  have hec (n : ℕ) : e n ≤ c :=
    mul_le_of_le_one_right hc.le (pow_le_one₀ (by norm_num) (by norm_num))
  let S (n : ℕ) : Type u := {x : X // ∀ i, |dist x (a i) - f i| ≤ e n}
  have h0 : Nonempty (S 0) := by
    obtain ⟨x, hx⟩ := happ ι a f hf hpos hf1 (e 0) (he 0)
    exact ⟨⟨x, hx⟩⟩
  have hstep (n : ℕ) (x : S n) : ∃ x' : S (n + 1), dist x.val x'.val ≤ 2 * c * (1 / 2) ^ n := by
    have hx (i : ι) := abs_le.mp (x.property i)
    have hei (i : ι) : e n ≤ f i := (hec n).trans ((min_le_left _ _).trans (hi₀ i))
    obtain ⟨x', hx'⟩ := happ (Option ι) (fun o ↦ o.elim x.val a) (fun o ↦ o.elim (e n) f)
      (by
        rintro (_ | i) (_ | j)
        · change e n ≤ e n + dist x.val x.val ∧ dist x.val x.val ≤ e n + e n
          rw [dist_self]
          constructor <;> linarith [he n]
        · change e n ≤ f j + dist x.val (a j) ∧ dist x.val (a j) ≤ e n + f j
          constructor <;> linarith [hx j, hei j, dist_nonneg (x := x.val) (y := a j)]
        · change f i ≤ e n + dist (a i) x.val ∧ dist (a i) x.val ≤ f i + e n
          rw [dist_comm]
          constructor <;> linarith [hx i]
        · exact hf i j)
      (by
        rintro (_ | i)
        · exact he n
        · exact hpos i)
      (by
        rintro hr (_ | i)
        · exact (hec n).trans (min_le_right _ _)
        · exact hf1 hr i) (e (n + 1)) (he _)
    refine ⟨⟨x', fun i ↦ hx' (some i)⟩, ?_⟩
    have h1 : |dist x' x.val - e n| ≤ e (n + 1) := hx' none
    have h2 : e (n + 1) = e n * (1 / 2) := by
      simp only [e]
      ring
    have h3 : 2 * c * (1 / 2) ^ n = 2 * e n := by
      simp only [e]
      ring
    rw [h3, dist_comm]
    linarith [(abs_le.mp h1).2, he n]
  choose next hnext using hstep
  let s : ∀ n, S n := fun n ↦ Nat.rec h0.some (fun n ψ ↦ next n ψ) n
  have hs (n : ℕ) : dist (s n).val (s (n + 1)).val ≤ 2 * c * (1 / 2) ^ n := hnext n (s n)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) (2 * c) (by norm_num) hs)
  refine ⟨x, fun i ↦ ?_⟩
  have hesmall : Tendsto e atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul c
    rwa [mul_zero] at h
  have h1 : Tendsto (fun n ↦ |dist (s n).val (a i) - f i|) atTop (𝓝 |dist x (a i) - f i|) :=
    ((hx.dist tendsto_const_nhds).sub_const _).abs
  have h2 := le_of_tendsto_of_tendsto' h1 hesmall fun n ↦ (s n).property i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h2)

end Approximate

end Papers.NiemiecUniversalGroups260925151v1
