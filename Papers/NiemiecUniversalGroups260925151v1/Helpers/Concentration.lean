module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Valued
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-! Open metric neighborhoods, concentration, and Levy sequences and groups. -/

@[expose] public section

set_option linter.unusedVariables false

set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open Filter MeasureTheory TopologicalSpace
open scoped Topology NNReal ENNReal

-- @env: S3
variable {X : Type u} [MetricSpace X] -- @realizes X(metric carrier)
variable [MeasurableSpace X]

/-- In [a metric space](hyp:X), for [a subset](hyp:A) and [a real radius](hyp:ε), the
[open neighborhood](goal) consists of points whose distance from some point of the set
is strictly less than the radius.
@realizes B_d(open metric neighborhood)
-/
def openNeighborhood (A : Set X) (ε : ℝ) : Set X :=
  {x | ∃ a ∈ A, dist x a < ε}

-- @node: def:concentration-function
/-- On [a metric space with its Borel measurable sets](hyp:X), for
[a probability measure](hyp:μ) and
[a nonnegative radius](hyp:ε), the [concentration function](goal) is
[one half when the radius is zero](step:1), and otherwise
[one minus the infimum of the probabilities of open neighborhoods of measurable sets
having probability at least one half](step:2).
@realizes \alpha_{(X,d,\mu)}(one half at zero; one minus the infimum otherwise)
-/
noncomputable def concentrationFunction (μ : Measure X) -- @realizes \mu(Borel measure)
    [IsProbabilityMeasure μ] -- @realizes \mu(probability law)
    [BorelSpace X] -- @realizes the Borel probability-measure setting
    (ε : ℝ≥0) : ℝ := -- @realizes \varepsilon(nonnegative concentration argument)
  if ε = 0 then 1 / 2 else
    1 - sInf {t : ℝ | ∃ A : Set X, MeasurableSet A ∧ (1 / 2 : ℝ) ≤ μ.real A ∧
      t = μ.real (openNeighborhood A ε)}

variable [BorelSpace X]

-- @node: concentrationFunction_range
/-- For a Borel probability measure on a metric space and [any nonnegative radius](hyp:ε),
[the concentration function lies between zero and one half, inclusive](goal). -/
lemma concentrationFunction_range (μ : Measure X) [IsProbabilityMeasure μ] (ε : ℝ≥0) :
    concentrationFunction μ ε ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  by_cases hε : ε = 0
  · simp [concentrationFunction, hε]
  have hεpos : (0 : ℝ) < ε := by exact_mod_cast (pos_iff_ne_zero.mpr hε)
  let S : Set ℝ := {t | ∃ A : Set X, MeasurableSet A ∧ (1 / 2 : ℝ) ≤ μ.real A ∧
    t = μ.real (openNeighborhood A ε)}
  have hne : S.Nonempty := by
    refine ⟨μ.real (openNeighborhood Set.univ ε), Set.univ, MeasurableSet.univ, ?_, rfl⟩
    norm_num
  have hlower : ∀ t ∈ S, (1 / 2 : ℝ) ≤ t := by
    rintro t ⟨A, _, hA, rfl⟩
    apply hA.trans (measureReal_mono ?_)
    intro a ha
    exact ⟨a, ha, by simpa using hεpos⟩
  have hbelow : BddBelow S := ⟨1 / 2, hlower⟩
  have hhalf : (1 / 2 : ℝ) ≤ sInf S := le_csInf hne hlower
  have hone : sInf S ≤ 1 := by
    obtain ⟨t, ht⟩ := hne
    exact (csInf_le hbelow ht).trans (by
      obtain ⟨A, _, _, rfl⟩ := ht
      exact measureReal_le_one)
  change 0 ≤ concentrationFunction μ ε ∧ concentrationFunction μ ε ≤ 1 / 2
  rw [concentrationFunction, if_neg hε]
  change 0 ≤ 1 - sInf S ∧ 1 - sInf S ≤ 1 / 2
  constructor <;> linarith

-- @node: def:levy-sequence
/-- [A sequence of metric spaces with Borel measurable sets](hyp:X), equipped with
[Borel probability measures](hyp:μ), is a [Lévy sequence](goal) if
[for every sequence of measurable sets of probability at least one half, the probabilities
of their open neighborhoods of any fixed positive radius tend to one](step:1). -/
structure LevySequence (X : ℕ → Type u) [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (μ : ∀ i, Measure (X i)) -- @realizes \mu_i(Borel measures on the dependent spaces)
    [∀ i, IsProbabilityMeasure (μ i)] : Prop where -- @realizes \mu_i(probability laws)
  neighborhood_limit : ∀ (A : ∀ i, Set (X i)),
    (∀ i, MeasurableSet (A i)) → (∀ i, (1 / 2 : ℝ) ≤ (μ i).real (A i)) →
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ (μ i).real (openNeighborhood (A i) ε)) atTop (𝓝 1)

-- @node: def:levy-group
/-- [A group with a metric](hyp:G) is a [Lévy group](goal) when
[its metric topology is separable and admits a compatible complete metric](step:1),
[addition and negation are continuous](step:2),
[translation preserves its given metric](step:3), and
[it has increasing compact subgroups with dense union whose Haar probability measures
form a Lévy sequence](step:4). -/
structure LevyGroup (G : Type u) [AddGroup G] [MetricSpace G] : Prop where
  polish : PolishSpace G
  topological_group : IsTopologicalAddGroup G
  invariant : ∀ a x y : G, -- @realizes d(the original compatible metric is invariant)
    dist (a + x) (a + y) = dist x y
  compact_approximation : ∃ K : ℕ → AddSubgroup G, -- @realizes K_i(subgroup sequence)
    (∀ i, IsCompact (K i : Set G)) ∧ -- @realizes K_i(compact subgroups)
    Monotone K ∧ -- @realizes K_i(increasing sequence)
      Dense (⋃ i, (K i : Set G)) ∧ -- @realizes K_i(dense union)
      ∃ μ : ∀ i, @Measure (K i) (borel (K i)), -- @realizes \mu_i(Borel laws on K_i)
        (∀ i, @IsProbabilityMeasure (K i) (borel (K i)) (μ i)) ∧
        (∀ i, @Measure.IsAddHaarMeasure (K i) _ _ (borel (K i)) (μ i)) ∧
        (letI : ∀ i, MeasurableSpace (K i) := fun i ↦ borel (K i)
         ∀ A : ∀ i, Set (K i), (∀ i, MeasurableSet (A i)) →
           (∀ i, (1 / 2 : ℝ) ≤ (μ i).real (A i)) → ∀ ε : ℝ, 0 < ε →
             Tendsto (fun i ↦ (μ i).real (openNeighborhood (A i) ε)) atTop (𝓝 1))

/-- For [a space of possible coordinate values](hyp:X) and [a positive integer](hyp:n),
the [Hamming power](goal) is the space of tuples with that many coordinates. -/
def HammingPower (X : Type u) (n : ℕ+) := Fin (n : ℕ) → X

/-- For [a space of coordinate values](hyp:X), [a positive number of coordinates](hyp:n),
and [two tuples of that length](hyp:x,y), the [normalized Hamming distance](goal)
is the number of coordinates at which the tuples differ divided by their length. -/
noncomputable def normalizedHammingDist (X : Type u) (n : ℕ+)
    (x y : HammingPower X n) : ℝ := (hammingDist x y : ℝ) / (n : ℕ)

-- @node: normalizedHamming_axioms
/-- For any space of coordinate values and any positive tuple length,
[normalized Hamming distance is zero from a tuple to itself, is symmetric, satisfies the
triangle inequality, and can be zero only between equal tuples](goal). -/
lemma normalizedHamming_axioms (X : Type u) (n : ℕ+) :
    (∀ x : HammingPower X n, normalizedHammingDist X n x x = 0) ∧
    (∀ x y, normalizedHammingDist X n x y = normalizedHammingDist X n y x) ∧
    (∀ x y z, normalizedHammingDist X n x z ≤
      normalizedHammingDist X n x y + normalizedHammingDist X n y z) ∧
    (∀ x y, normalizedHammingDist X n x y = 0 → x = y) := by
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact (congrArg (fun k : ℕ ↦ (k : ℝ) / (n : ℕ)) (hammingDist_self x)).trans
      (by simp)
  · intro x y
    exact congrArg (fun k : ℕ ↦ (k : ℝ) / (n : ℕ)) (hammingDist_comm x y)
  · intro x y z
    unfold normalizedHammingDist
    rw [← add_div]
    apply (div_le_div_iff_of_pos_right hn).2
    exact_mod_cast hammingDist_triangle x y z
  · intro x y hxy
    apply eq_of_hammingDist_eq_zero
    have hnum : (hammingDist x y : ℝ) = 0 :=
      (div_eq_zero_iff).mp hxy |>.resolve_right (ne_of_gt hn)
    exact_mod_cast hnum

/-- For [a space of coordinate values](hyp:X) and [a positive tuple length](hyp:n),
the [metric on the Hamming power](goal) uses the fraction of differing coordinates
as its distance. -/
noncomputable instance (X : Type u) (n : ℕ+) : MetricSpace (HammingPower X n) where
  dist := normalizedHammingDist X n
  dist_self := (normalizedHamming_axioms X n).1
  dist_comm := (normalizedHamming_axioms X n).2.1
  dist_triangle := (normalizedHamming_axioms X n).2.2.1
  eq_of_dist_eq_zero := (normalizedHamming_axioms X n).2.2.2 _ _

/-- For a countable space in which every set is measurable and any positive tuple length,
[the finite Hamming power equipped with its Borel measurable sets is a Borel space](goal). -/
lemma hammingPower_borelSpace (X : Type u) [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (n : ℕ+) :
    @BorelSpace (HammingPower X n) _ (borel (HammingPower X n)) := by
  letI : MeasurableSpace (HammingPower X n) := borel (HammingPower X n)
  letI : DiscreteTopology (HammingPower X n) :=
    DiscreteTopology.of_forall_le_dist
      (show (0 : ℝ) < 1 / (n : ℝ) by positivity)
      (by
        intro x y hxy
        change (1 : ℝ) / (n : ℕ) ≤ (hammingDist x y : ℝ) / (n : ℕ)
        apply (div_le_div_iff_of_pos_right
          (show (0 : ℝ) < (n : ℕ) by exact_mod_cast n.pos)).2
        have hh : 0 < hammingDist x y := by
          by_contra h
          have hz : hammingDist x y = 0 := Nat.eq_zero_of_not_pos h
          exact hxy (eq_of_hammingDist_eq_zero hz)
        exact_mod_cast (Nat.succ_le_iff.mpr hh))
  letI : DiscreteMeasurableSpace (HammingPower X n) :=
    ⟨fun s => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)⟩
  exact DiscreteMeasurableSpace.toBorelSpace

/-- For [a measurable space](hyp:X), [a measure on that space](hyp:μ),
[a positive tuple length](hyp:n), and [a Borel measure on the corresponding Hamming
power](hyp:ν), the [product-law condition](goal) requires the measure of every rectangle
with measurable coordinate sets to equal the product of their individual measures. -/
def HammingProductLaw (X : Type u) [MeasurableSpace X] (μ : Measure X)
    (n : ℕ+) (ν : @Measure (HammingPower X n) (borel (HammingPower X n))) : Prop :=
  ∀ A : Fin (n : ℕ) → Set X, (∀ i, MeasurableSet (A i)) →
    ν (Set.pi Set.univ A) = ∏ i, μ (A i)

-- @node: ass:discrete-product-concentration
/-- The [discrete product concentration property](goal) asserts that, for every countable
space with all sets measurable, every probability measure, and every family of Borel
probability product laws on its positive Hamming powers,
[the concentration function at a positive radius is at most twice the exponential of
minus the squared radius times the tuple length](step:1), and
[the probabilities of neighborhoods of any fixed positive radius around measurable sets
of probability at least one half tend to one as the length tends to infinity](step:2). -/
def DiscreteProductConcentration : Prop :=
  ∀ (X : Type u) [Countable X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : ∀ n : ℕ+, @Measure (HammingPower X n) (borel (HammingPower X n)))
    [∀ n, @IsProbabilityMeasure (HammingPower X n) (borel (HammingPower X n)) (ν n)],
    (∀ n, HammingProductLaw X μ n (ν n)) →
    (∀ (n : ℕ+) (ε : ℝ≥0), 0 < ε →
      letI : MeasurableSpace (HammingPower X n) := borel (HammingPower X n)
      letI : BorelSpace (HammingPower X n) := hammingPower_borelSpace X n
      concentrationFunction (ν n) ε ≤
        2 * Real.exp (-(ε : ℝ) ^ 2 * (n : ℕ))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ A : ∀ n : ℕ+, Set (HammingPower X n),
      (∀ n, @MeasurableSet (HammingPower X n) (borel (HammingPower X n)) (A n)) →
      (∀ n, (1 / 2 : ℝ) ≤ (ν n).real (A n)) →
        Tendsto (fun n ↦ (ν n).real (openNeighborhood (A n) ε)) atTop (𝓝 1))

end Papers.NiemiecUniversalGroups260925151v1
