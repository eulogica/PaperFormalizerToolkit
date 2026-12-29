module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Toolkit.Foundations.Topology.LusinNovikov

/-!
# Uniformization of Borel sets whose sections are large

Let P be a Borel subset of the product of two standard Borel spaces Y and X. Suppose that σ-ideals
Iₓ of subsets of X are given such that a nonempty section of P at y does not belong to Iₓ when
x lies in this section, that Iₓ is the same for all x in the section, and that the pairs (y, x) with
S_y ∈ Iₓ form a Borel set for every Borel set S in Y × X. Then the projection of P is Borel, and P
contains the graph of a Borel function on the projection. (A. S. Kechris, *Classical Descriptive Set
Theory*, Springer 1995, Theorem 18.6 and Exercise 18.9, for ideals indexed by y; N. de Rancourt and
B. D. Miller, *A dichotomy for countable unions of smooth Borel equivalence relations*,
Proposition 2.8, for the present form.)

The proof gives P a Polish topology in which the first projection is continuous, and covers P for
every n by a sequence of closed balls with radius 2⁻ⁿ. For (y, x) in P one chooses recursively the
first ball of the n-th sequence that leaves the section at y large. The centres of these balls
converge to a point of P above y that does not depend on x. The points of P that are equal to their
own limit form a Borel set with exactly one point above every element of the projection.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped _root_.Topology

namespace Toolkit.Foundations.Topology

universe u v

variable {Y : Type u} {X : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]
  [MeasurableSpace X] [StandardBorelSpace X]

/-- The set of the points of a space that lie in the ball with index sᵢ of the i-th cover, for all
entries of a finite sequence. The last entry of the sequence is the head of the list. -/
def ballBranch {P : Type*} (D : ℕ → ℕ → Set P) : List ℕ → Set P
  | [] => univ
  | k :: s => ballBranch D s ∩ D s.length k

/-- A form of the uniformization theorem for [the range of an injective Borel map on a Polish
space](hyp:he,hinj) [whose first coordinate is continuous](hyp:hcont). -/
theorem exists_uniformization_of_ideals_range {T : Type*} [TopologicalSpace T] [PolishSpace T]
    [MeasurableSpace T] [BorelSpace T] [Nonempty T] [TopologicalSpace Y] [T2Space Y]
    {e : T → Y × X} (he : Measurable e) (hinj : Function.Injective e)
    (hcont : Continuous fun t ↦ (e t).1) (small : X → Set X → Prop)
    (hempty : ∀ x, small x ∅) (hmono : ∀ x A B, A ⊆ B → small x B → small x A)
    (hunion : ∀ x (A : ℕ → Set X), (∀ n, small x (A n)) → small x (⋃ n, A n))
    (hlarge : ∀ y x, (y, x) ∈ range e → ¬ small x {z | (y, z) ∈ range e})
    (hinv : ∀ y x z, (y, x) ∈ range e → (y, z) ∈ range e → ∀ A, small x A ↔ small z A)
    (hBorel : ∀ S : Set (Y × X), MeasurableSet S →
      MeasurableSet {p : Y × X | small p.2 {z | (p.1, z) ∈ S}}) :
    MeasurableSet {y | ∃ x, (y, x) ∈ range e} ∧
      ∃ f : {y | ∃ x, (y, x) ∈ range e} → X, Measurable f ∧ ∀ y, (y.1, f y) ∈ range e := by
  classical
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable T
  let d : ℕ → T := TopologicalSpace.denseSeq T
  let D (n k : ℕ) : Set T := Metric.closedBall (d k) ((1 / 2) ^ n)
  have hcover (n : ℕ) (t : T) : ∃ k, t ∈ D n k := by
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq T).exists_dist_lt t
      (show (0 : ℝ) < (1 / 2) ^ n by positivity)
    exact ⟨k, Metric.mem_closedBall.mpr hk.le⟩
  have hDm (s : List ℕ) : MeasurableSet (ballBranch D s) := by
    induction s with
    | nil => exact MeasurableSet.univ
    | cons k s ih => exact ih.inter Metric.isClosed_closedBall.measurableSet
  have hemb : MeasurableEmbedding e := he.measurableEmbedding hinj
  -- The section at `y` of the part of the set given by a finite sequence of balls.
  let sec (s : List ℕ) (y : Y) : Set X := {z | (y, z) ∈ e '' ballBranch D s}
  have hsecm (s : List ℕ) : MeasurableSet {t | small (e t).2 (sec s (e t).1)} :=
    he (hBorel _ (hemb.measurableSet_image.mpr (hDm s)))
  let good (s : List ℕ) (k : ℕ) (t : T) : Prop :=
    ¬ small (e t).2 (sec (k :: s) (e t).1) ∨ ∀ j, small (e t).2 (sec (j :: s) (e t).1)
  have hgood (s : List ℕ) (t : T) : ∃ k, good s k t := by
    by_cases h : ∀ j, small (e t).2 (sec (j :: s) (e t).1)
    · exact ⟨0, Or.inr h⟩
    · obtain ⟨k, hk⟩ := not_forall.mp h
      exact ⟨k, Or.inl hk⟩
  let c (s : List ℕ) (t : T) : ℕ := Nat.find (hgood s t)
  have hc (s : List ℕ) : Measurable (c s) := measurable_find (hgood s) fun k ↦ by
    have h1 : {t | good s k t} = {t | small (e t).2 (sec (k :: s) (e t).1)}ᶜ ∪
        ⋂ j, {t | small (e t).2 (sec (j :: s) (e t).1)} := by
      ext t
      simp only [mem_union, mem_compl_iff, mem_iInter, mem_ofPred_eq, good]
    rw [h1]
    exact (hsecm (k :: s)).compl.union (MeasurableSet.iInter fun j ↦ hsecm (j :: s))
  -- The sequence of the first `n` choices.
  let state (n : ℕ) (t : T) : List ℕ := n.rec [] fun _ s ↦ c s t :: s
  let m (n : ℕ) (t : T) : ℕ := c (state n t) t
  have hstate (n : ℕ) (t : T) : state (n + 1) t = m n t :: state n t := rfl
  have hlen (n : ℕ) (t : T) : (state n t).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hstate, List.length_cons, ih]
  have hstatem (n : ℕ) : ∀ s, MeasurableSet {t | state n t = s} := by
    induction n with
    | zero => exact fun s ↦ MeasurableSet.const ([] = s)
    | succ n ih =>
      intro s
      cases s with
      | nil =>
        have h1 : {t | state (n + 1) t = []} = ∅ :=
          eq_empty_of_forall_notMem fun t h ↦ by simp [hstate] at h
        rw [h1]
        exact MeasurableSet.empty
      | cons k s =>
        have h1 : {t | state (n + 1) t = k :: s} = {t | state n t = s} ∩ c s ⁻¹' {k} := by
          ext t
          change state (n + 1) t = k :: s ↔ state n t = s ∧ c s t = k
          rw [hstate, List.cons.injEq]
          constructor
          · rintro ⟨h2, h3⟩
            exact ⟨h3, by rw [← h3]; exact h2⟩
          · rintro ⟨h2, h3⟩
            exact ⟨by rw [← h3, ← h2], h2⟩
        rw [h1]
        exact (ih s).inter (hc s (measurableSet_singleton k))
  have hm (n : ℕ) : Measurable (m n) := by
    refine measurable_to_countable' fun k ↦ ?_
    have h1 : m n ⁻¹' {k} = ⋃ s : List ℕ, {t | state n t = s} ∩ c s ⁻¹' {k} := by
      ext t
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_eq_left']
      rfl
    rw [h1]
    exact MeasurableSet.iUnion fun s ↦ (hstatem n s).inter (hc s (measurableSet_singleton k))
  -- All sections that are met in this way are large.
  have hbig (n : ℕ) (t : T) : ¬ small (e t).2 (sec (state n t) (e t).1) := by
    induction n with
    | zero =>
      have h1 : sec (state 0 t) (e t).1 = {z | ((e t).1, z) ∈ range e} := by
        change {z | ((e t).1, z) ∈ e '' univ} = _
        rw [image_univ]
      rw [h1]
      exact hlarge _ _ ⟨t, rfl⟩
    | succ n ih =>
      rcases Nat.find_spec (hgood (state n t) t) with h | h
      · exact h
      · refine (ih ?_).elim
        refine hmono _ _ _ ?_ (hunion _ _ h)
        rintro z ⟨u, hu, hz⟩
        obtain ⟨k, hk⟩ := hcover (state n t).length u
        exact mem_iUnion.mpr ⟨k, u, ⟨hu, hk⟩, hz⟩
  have hpoint (n : ℕ) (t : T) : ∃ u, u ∈ ballBranch D (state n t) ∧ (e u).1 = (e t).1 := by
    by_contra h
    refine hbig n t ?_
    have h1 : sec (state n t) (e t).1 = ∅ := eq_empty_of_forall_notMem fun z hz ↦ by
      obtain ⟨u, hu, hz⟩ := hz
      exact h ⟨u, hu, by rw [hz]⟩
    rw [h1]
    exact hempty _
  choose q hq hq1 using hpoint
  have hball (n : ℕ) (t u : T) (hu : u ∈ ballBranch D (state n t)) :
      ∀ i < n, dist u (d (m i t)) ≤ (1 / 2) ^ i := by
    induction n with
    | zero => exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
      intro i hi
      have h1 : u ∈ ballBranch D (state n t) ∩ D (state n t).length (m n t) := hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact ih h1.1 i h
      · have h2 := Metric.mem_closedBall.mp h1.2
        rwa [hlen] at h2
  have hcauchy (t : T) : CauchySeq fun n ↦ d (m n t) := by
    refine cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num) fun n ↦ ?_
    have h1 := hball (n + 2) t _ (hq (n + 2) t) n (by omega)
    have h2 := hball (n + 2) t _ (hq (n + 2) t) (n + 1) (by omega)
    have h3 : ((1 : ℝ) / 2) ^ (n + 1) ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    calc dist (d (m n t)) (d (m (n + 1) t))
        ≤ dist (q (n + 2) t) (d (m n t)) + dist (q (n + 2) t) (d (m (n + 1) t)) :=
          dist_triangle_left _ _ _
      _ ≤ 2 * (1 / 2) ^ n := by linarith
  choose r hr using fun t ↦ cauchySeq_tendsto_of_complete (hcauchy t)
  have hrm : Measurable r := measurable_of_tendsto_metrizable
    (fun n ↦ (measurable_of_countable d).comp (hm n)) (tendsto_pi_nhds.mpr hr)
  -- The limit lies above the same point of `Y`.
  have hr1 (t : T) : (e (r t)).1 = (e t).1 := by
    have h1 : Tendsto (fun n ↦ q (n + 1) t) atTop (𝓝 (r t)) := by
      refine (tendsto_iff_of_dist ?_).mpr (hr t)
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ hball (n + 1) t _ (hq (n + 1) t) n (Nat.lt_succ_self n))
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have h2 := (hcont.tendsto (r t)).comp h1
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n ↦ ?_)
    exact (hq1 (n + 1) t).symm
  -- The limit depends only on the point of `Y`.
  have hstate_eq (t u : T) (h : (e t).1 = (e u).1) (n : ℕ) : state n t = state n u := by
    have h1 (s : List ℕ) : c s t = c s u := by
      have h2 (A : Set X) : small (e t).2 A ↔ small (e u).2 A :=
        hinv (e t).1 (e t).2 (e u).2 ⟨t, rfl⟩ ⟨u, Prod.ext h.symm rfl⟩ A
      refine Nat.find_congr' fun {k} ↦ ?_
      simp only [good, h, h2]
    induction n with
    | zero => rfl
    | succ n ih => rw [hstate, hstate, ih, show m n t = m n u by simp only [m, ih, h1]]
  have hr_eq (t u : T) (h : (e t).1 = (e u).1) : r t = r u := by
    refine tendsto_nhds_unique (hr t) ((hr u).congr fun n ↦ ?_)
    have h1 := hstate_eq t u h (n + 1)
    rw [hstate, hstate, List.cons.injEq] at h1
    rw [h1.1]
  obtain ⟨h1, ⟨f, hf, hfG⟩, -⟩ := lusin_novikov (A := e '' {t | r t = t})
    (hemb.measurableSet_image.mpr (measurableSet_eq_fun hrm measurable_id)) fun y ↦ by
      refine Set.Subsingleton.countable ?_
      rintro x ⟨t, ht, htx⟩ z ⟨u, hu, huz⟩
      have h2 : t = u := by
        rw [← show r t = t from ht, ← show r u = u from hu]
        exact hr_eq t u (by rw [htx, huz])
      have h3 : (y, x) = (y, z) := by rw [← htx, ← huz, h2]
      exact congrArg Prod.snd h3
  have h2 : {y | ∃ x, (y, x) ∈ range e} = {y | ∃ x, (y, x) ∈ e '' {t | r t = t}} := by
    ext y
    constructor
    · rintro ⟨x, t, ht⟩
      refine ⟨(e (r t)).2, r t, hr_eq _ _ (hr1 t), Prod.ext ?_ rfl⟩
      rw [hr1, ht]
    · rintro ⟨x, t, -, ht⟩
      exact ⟨x, t, ht⟩
  refine ⟨h2 ▸ h1, fun y ↦ f ⟨y.1, h2 ▸ y.2⟩, hf.comp measurable_subtype_coe.subtype_mk,
    fun y ↦ ?_⟩
  exact image_subset_range _ _ (hfG ⟨y.1, h2 ▸ y.2⟩)

/-- **Uniformization of a Borel set with large sections**: let [P be a Borel set in Y × X](hyp:hP)
and let σ-ideals Iₓ, described by the relation `small`, [contain the empty set](hyp:hempty) and be
closed under [subsets](hyp:hmono) and [countable unions](hyp:hunion). Suppose that [a section of P
that contains x does not belong to Iₓ](hyp:hlarge), that [Iₓ does not depend on the point x of a
section](hyp:hinv), and that [the pairs (y, x) for which the section of a Borel set at y belongs to
Iₓ form a Borel set](hyp:hBorel). Then [the projection of P is Borel](goal:1), and [P contains the
graph of a Borel function on the projection](goal:2). -/
theorem exists_uniformization_of_ideals {P : Set (Y × X)} (hP : MeasurableSet P)
    (small : X → Set X → Prop) (hempty : ∀ x, small x ∅)
    (hmono : ∀ x A B, A ⊆ B → small x B → small x A)
    (hunion : ∀ x (A : ℕ → Set X), (∀ n, small x (A n)) → small x (⋃ n, A n))
    (hlarge : ∀ y x, (y, x) ∈ P → ¬ small x {z | (y, z) ∈ P})
    (hinv : ∀ y x z, (y, x) ∈ P → (y, z) ∈ P → ∀ A, small x A ↔ small z A)
    (hBorel : ∀ S : Set (Y × X), MeasurableSet S →
      MeasurableSet {p : Y × X | small p.2 {z | (p.1, z) ∈ S}}) :
    MeasurableSet {y | ∃ x, (y, x) ∈ P} ∧
      ∃ f : {y | ∃ x, (y, x) ∈ P} → X, Measurable f ∧ ∀ y, (y.1, f y) ∈ P := by
  classical
  rcases isEmpty_or_nonempty P with h | hne
  · have h1 (y : Y) : ¬ ∃ x, (y, x) ∈ P := fun ⟨x, hx⟩ ↦ h.false ⟨(y, x), hx⟩
    have h2 : {y | ∃ x, (y, x) ∈ P} = ∅ := eq_empty_of_forall_notMem h1
    have h3 : IsEmpty {y | ∃ x, (y, x) ∈ P} := ⟨fun y ↦ h1 y.1 y.2⟩
    exact ⟨h2 ▸ MeasurableSet.empty, h3.elim, measurable_of_empty _, h3.elim⟩
  have hStd : StandardBorelSpace P := hP.standardBorel
  -- A Polish topology on `P` with a continuous first projection.
  let iP := upgradeStandardBorel P
  let _ := upgradeStandardBorel Y
  have hfst : Measurable fun p : P ↦ p.1.1 := measurable_fst.comp measurable_subtype_coe
  obtain ⟨τ, hτ, hcont, hpol⟩ := hfst.exists_continuous
  have hBorelτ : @BorelSpace P τ _ :=
    @BorelSpace.mk P τ _ ((@BorelSpace.measurable_eq P iP.toTopologicalSpace _ _).trans
      (borel_eq_borel_of_le hpol iP.toPolishSpace hτ).symm)
  have hrange : range (Subtype.val : P → Y × X) = P := Subtype.range_coe
  have h := @exists_uniformization_of_ideals_range Y X _ _ _ _ P τ hpol _ hBorelτ hne _ _
    Subtype.val measurable_subtype_coe Subtype.val_injective hcont small hempty hmono hunion
    (by rw [hrange]; exact hlarge) (by rw [hrange]; exact hinv) hBorel
  rw [hrange] at h
  exact h

end Toolkit.Foundations.Topology
