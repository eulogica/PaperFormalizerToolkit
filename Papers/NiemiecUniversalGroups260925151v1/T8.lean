module

public import Papers.NiemiecUniversalGroups260925151v1.T1
public import Papers.NiemiecUniversalGroups260925151v1.T2
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Concentration
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.LevyPowers
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.LevyLimits
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.LevyConstruction
public import Papers.NiemiecUniversalGroups260925151v1.T11
public import Mathlib.Probability.UniformOn

/-! Levy concentration for the designated universal groups. -/

public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

variable (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)]
  (v : ∀ r N, AddGroupNorm (U r N))

open MeasureTheory ProbabilityTheory

-- @node: finiteUniform_map_equiv
/-- For finite measurable spaces with measurable singletons, [a bijection between the
spaces](hyp:e) that [is measurable](hyp:he) [transports the uniform measure on the first
space to the uniform measure on the second](goal). -/
lemma finiteUniform_map_equiv {X Y : Type*} [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (e : X ≃ Y) (he : Measurable e) :
    Measure.map e (uniformOn (Set.univ : Set X)) = uniformOn (Set.univ : Set Y) := by
  ext s hs
  rw [Measure.map_apply he hs, uniformOn, uniformOn,
    cond_apply MeasurableSet.univ, cond_apply MeasurableSet.univ]
  simp only [Set.univ_inter]
  rw [Measure.count_apply (hs.preimage he), Measure.count_apply hs,
    Set.encard_preimage_of_bijective e.bijective]
  congr 1
  rw [Measure.count_apply MeasurableSet.univ, Measure.count_apply MeasurableSet.univ]
  simpa only [Set.preimage_univ] using congrArg (fun t : ℕ∞ ↦ (t : ℝ≥0∞)⁻¹)
    (Set.encard_preimage_of_bijective e.bijective Set.univ)

-- @node: finiteUniform_isAddHaarMeasure
/-- On [a finite discrete topological group with its Borel measurable sets](hyp:G),
[the uniform probability measure is a Haar measure for addition](goal). -/
lemma finiteUniform_isAddHaarMeasure (G : Type*) [AddGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalAddGroup G] :
    Measure.IsAddHaarMeasure (uniformOn (Set.univ : Set G)) := by
  have : Measure.IsAddLeftInvariant (uniformOn (Set.univ : Set G)) := by
    constructor
    intro g
    exact finiteUniform_map_equiv (Equiv.addLeft g) (by fun_prop)
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ Set.univ
    isCompact_univ (by simp) (by simp) (by simp)

-- @node: hamming_uniform_productLaw
/-- For [a nonempty finite alphabet with every subset measurable](hyp:A) and
[a positive tuple length](hyp:m), [the uniform measure on tuples assigns each rectangle
the product of the uniform probabilities of its coordinate sets](goal). -/
lemma hamming_uniform_productLaw (A : Type u) [Finite A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (m : ℕ+) :
    HammingProductLaw A (uniformOn Set.univ) m
      (@uniformOn (HammingPower A m) (borel (HammingPower A m)) Set.univ) := by
  have : Finite (HammingPower A m) := inferInstanceAs (Finite (Fin (m : ℕ) → A))
  let : MeasurableSpace (HammingPower A m) := borel (HammingPower A m)
  have hm : borel (HammingPower A m) =
      (inferInstance : MeasurableSpace (Fin (m : ℕ) → A)) := by
    rw [borel_eq_top_of_countable]
    exact (top_unique (fun _ _ ↦ MeasurableSet.of_discrete)).symm
  unfold HammingProductLaw
  rw [hm]
  unfold HammingPower at *
  intro S hS
  have hp := uniformOn_pi (f := fun _ : Fin (m : ℕ) ↦ (Set.univ : Set A))
  simp only [Set.pi_univ] at hp
  rw [hp, Measure.pi_pi]

-- @node: finiteUniform_hamming_gaussian
/-- Assume [the discrete product concentration bounds](hyp:hc), and take
[a nonempty finite alphabet](hyp:A), [a positive tuple length](hyp:m),
[a nonnegative integer concentration parameter n](hyp:n), and
[a bijection from these tuples to a nonempty finite metric space](hyp:e).
If [a real distance scale D](hyp:D) [is positive](hyp:hD),
[the distance between any two images is at most D times their normalized Hamming
distance](hyp:hdist), and [n is at most the tuple length divided by D squared](hyp:hdim),
then at [a nonnegative radius epsilon](hyp:ε) that [is positive](hyp:hε),
[the concentration function of the uniform Borel probability measure on the metric space
is at most twice the exponential of minus epsilon squared times n](goal). -/
lemma finiteUniform_hamming_gaussian
    (hc : DiscreteProductConcentration.{u}) (A : Type u) [Finite A] [Nonempty A]
    {Y : Type u} [MetricSpace Y] [Finite Y] [Nonempty Y]
    (m : ℕ+) (n : ℕ) (e : (Fin (m : ℕ) → A) ≃ Y)
    (D : ℝ) (hD : 0 < D)
    (hdist : ∀ x y, dist (e x) (e y) ≤ D * normalizedHammingDist A m x y)
    (hdim : (n : ℝ) ≤ (m : ℕ) / D ^ 2) (ε : ℝ≥0) (hε : 0 < ε) :
    letI := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    concentrationFunction (uniformOn (Set.univ : Set Y)) ε ≤
      2 * Real.exp (-(ε : ℝ) ^ 2 * (n : ℝ)) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : Finite (HammingPower A m) := inferInstanceAs (Finite (Fin (m : ℕ) → A))
  have : Nonempty (HammingPower A m) := inferInstanceAs (Nonempty (Fin (m : ℕ) → A))
  let ν (k : ℕ+) : @Measure (HammingPower A k) (borel (HammingPower A k)) :=
    @uniformOn (HammingPower A k) (borel (HammingPower A k)) Set.univ
  have hν (k : ℕ+) : @IsProbabilityMeasure (HammingPower A k)
      (borel (HammingPower A k)) (ν k) := by
    have : Finite (HammingPower A k) := inferInstanceAs (Finite (Fin (k : ℕ) → A))
    have : Nonempty (HammingPower A k) := inferInstanceAs (Nonempty (Fin (k : ℕ) → A))
    let : MeasurableSpace (HammingPower A k) := borel (HammingPower A k)
    have : BorelSpace (HammingPower A k) := ⟨rfl⟩
    exact instIsProbabilityMeasure_uniformOn_univ
  let : MeasurableSpace (HammingPower A m) := borel (HammingPower A m)
  have : BorelSpace (HammingPower A m) := ⟨rfl⟩
  let f : HammingPower A m → Y := e
  have hf : Measurable f := by fun_prop
  have hmap : Measure.map f (ν m) = uniformOn (Set.univ : Set Y) :=
    finiteUniform_map_equiv (show HammingPower A m ≃ Y from e) hf
  exact hamming_pushforward_gaussian_bound hc A (uniformOn Set.univ) ν
    (hamming_uniform_productLaw A) (uniformOn Set.univ) m n f hf hmap D hD hdist hdim ε hε

-- @node: thm:niemiec-groups-are-levy
/-- For a family of abelian groups with group norms, assume
[Niemiec's existence and uniqueness characterization](hyp:niemiecCharacterization_of_gate),
[his extension property for homomorphisms](hyp:niemiecExtensionProperty_of_gate), and
[the discrete product concentration bounds](hyp:hconcentration). For
[a diameter parameter](hyp:r) [equal to one or infinity](hyp:hr) and
[an exponent parameter](hyp:N) [equal to zero or at least two](hyp:hN),
[the corresponding normed group is a Polish topological group with an invariant metric
and an increasing sequence of compact subgroups with dense union whose normalized Haar
measures concentrate: neighborhoods of any fixed positive radius around measurable sets
of probability at least one half have probabilities tending to one](goal). -/
theorem niemiecLevy
    (niemiecCharacterization_of_gate : niemiecCharacterization U v)
    (niemiecExtensionProperty_of_gate :
      niemiecExtensionProperty U v niemiecCharacterization_of_gate)
    (hconcentration : DiscreteProductConcentration.{u})
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r) (N : ℕ) (hN : ValidExponentParameter N) :
    LevyGroup (WithValue (U r N) (v r N)) := by
  classical
  let G := WithValue (U r N) (v r N)
  obtain ⟨A₀, _, p₀, hs, ⟨e₀, he₀⟩, _⟩ :=
    niemiecCharacterization_of_gate r hr N hN
  have hz : ValuedGroupClassZero A₀ p₀ r := by
    have hc := hs.1.2
    unfold InValuedClass at hc
    split_ifs at hc
    · exact hc.zero_class
    · exact hc
  have : SeparableSpace (WithValue A₀ p₀) := hz.separable.separable
  have : CompleteSpace (WithValue A₀ p₀) := hs.1.1
  let ei : WithValue A₀ p₀ ≃ᵢ G := ⟨e₀.toEquiv, he₀⟩
  have : CompleteSpace G := ei.symm.completeSpace
  have : SeparableSpace G := e₀.surjective.denseRange.separableSpace he₀.continuous
  have hb : r = 1 → ∀ x : G, v r N x ≤ 1 := by
    intro hr₁ x
    obtain ⟨a, rfl⟩ := e₀.surjective x
    have hval : v r N (e₀ a) = p₀ a := by
      simpa only [map_zero, valueMetric_dist, sub_zero] using he₀.dist_eq a 0
    rw [hval]
    exact hz.bounded hr₁ a
  have hann : 2 ≤ N → ∀ x : G, N • x = 0 :=
    fun hNN x ↦ universalFamily_annihilates U v niemiecCharacterization_of_gate r hr N hNN x
  have hd : Dense {x : G | IsOfFinAddOrder x} :=
    universalFamily_denseFiniteOrder U v niemiecCharacterization_of_gate r hr N hN
  let T := {x : G // IsOfFinAddOrder x}
  have : Nonempty T := ⟨⟨0, by simp⟩⟩
  obtain ⟨a₀, ha₀⟩ := TopologicalSpace.exists_dense_seq T
  let a : ℕ → G := fun n ↦ (a₀ n).val
  have ha : ∀ n, IsOfFinAddOrder (a n) := fun n ↦ (a₀ n).property
  have hda : DenseRange a := hd.denseRange_val.comp ha₀ continuous_subtype_val
  obtain ⟨K, hK₀, hKfin, hKmono, hKdense, hstep⟩ := exists_finite_levy_chain U v
    niemiecCharacterization_of_gate
    niemiecExtensionProperty_of_gate r hr N hN hann hb a ha hda
  have hfin (n : ℕ) : Finite (K n) := hKfin n
  let μ (n : ℕ) : @Measure (K n) (borel (K n)) :=
    @uniformOn (K n) (borel (K n)) Set.univ
  let : ∀ n, MeasurableSpace (K n) := fun n ↦ borel (K n)
  have hbor (n : ℕ) : BorelSpace (K n) := ⟨rfl⟩
  have hprob (n : ℕ) : IsProbabilityMeasure (μ n) :=
    instIsProbabilityMeasure_uniformOn_univ
  have hhaar (n : ℕ) : Measure.IsAddHaarMeasure (μ n) :=
    finiteUniform_isAddHaarMeasure (K n)
  have hgauss : ∀ ε : ℝ≥0, 0 < ε → ∀ n : ℕ,
      concentrationFunction (μ (n + 1)) ε ≤
        2 * Real.exp (-(ε : ℝ) ^ 2 * (n : ℝ)) := by
    intro ε hε n
    obtain ⟨_, m, D, hD, hdim, e, _, hdist⟩ := hstep n
    let A := K n ⊔ AddSubgroup.zmultiples (a n)
    have : Finite A := finite_adjoin_finiteOrder (K n) (a n) (ha n)
    exact finiteUniform_hamming_gaussian hconcentration A m n e.toEquiv D hD
      hdist hdim ε hε
  have hseq := levySequence_of_gaussian_bound (fun n ↦ K (n + 1))
    (fun n ↦ μ (n + 1)) hgauss
  refine ⟨inferInstance, SeminormedAddCommGroup.toIsTopologicalAddGroup, ?_,
    K, ?_, hKmono, hKdense, μ,
    hprob, hhaar, ?_⟩
  · intro b x y
    simp only [valueMetric_dist, add_sub_add_left_eq_sub]
  · intro n
    exact (Set.toFinite _).isCompact
  · intro E hE hhalf ε hε
    exact (tendsto_add_atTop_iff_nat 1).mp
      (hseq.neighborhood_limit (fun n ↦ E (n + 1))
        (fun n ↦ hE (n + 1)) (fun n ↦ hhalf (n + 1)) ε hε)

end Papers.NiemiecUniversalGroups260925151v1
