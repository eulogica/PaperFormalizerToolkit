module

public import Papers.DixmierSpectra260926319v2.Certificate.CARProductStates
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseAFTraceAveraging
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicCollapse
public import Toolkit.Foundations.Topology.SmallTranslations
public import Mathlib.Analysis.PSeries

/-!
# The relation of ℓ² and the spectra of C*-algebras

Two sequences in the Hilbert cube are equivalent if their difference is square summable. This
relation is Borel reducible to the unitary equivalence of the irreducible representations of every
separable C*-algebra that is not of type I. Therefore:

* a Borel map from an ergodic probability-preserving action of a group with property (T) to the
  Hilbert cube that sends orbits to classes of ℓ² is essentially constant;
* the relation of ℓ² isn't Borel reducible to an equivalence relation with countable classes, and
  hence the same is true for the spectrum of a separable C*-algebra that is not of type I;
* the spectrum of the CAR algebra is Borel incomparable with the universal countable Borel
  equivalence relation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set Filter _root_.Topology
open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Topology PositiveRestrictions

universe u v w

local notation "Pure[" A "]" => {f : WeakDual ℂ A // IsPureState f}
local notation "Cube" => (ℕ → unitInterval)

/-! ### Reductions of the relation of ℓ² -/

/-- [The relation of ℓ² is Borel reducible to the equivalence of the pure states of the CAR
algebra](goal). -/
theorem borelReduces_ellTwoRelation_car [MeasurableSpace (WeakDual ℂ CARAlgebra)]
    [BorelSpace (WeakDual ℂ CARAlgebra)] :
    BorelReduces ellTwoRelation (pureStateGNSEquivalent (A := CARAlgebra)) := by
  obtain ⟨F, hF, h⟩ := exists_continuous_reduction_ellTwoRelation_car
  exact ⟨F, hF.measurable, h⟩

/-- [The relation of ℓ² is Borel reducible to the equivalence of the pure states](goal) of every
separable C*-algebra that is [not of type I](hyp:hA). -/
theorem borelReduces_ellTwoRelation_of_not_isTypeI {A : Type u} [NonUnitalCStarAlgebra A]
    [SeparableSpace A] [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]
    (hA : ¬ IsTypeI A) : BorelReduces ellTwoRelation (pureStateGNSEquivalent (A := A)) := by
  let _ : MeasurableSpace (WeakDual ℂ CARAlgebra) := borel _
  have : BorelSpace (WeakDual ℂ CARAlgebra) := ⟨rfl⟩
  exact borelReduces_ellTwoRelation_car.trans (borelReduces_car_of_not_isTypeI hA)

/-! ### Countable equivalence relations -/

/-- [The sequence of the values cut off at zero and one](goal). -/
noncomputable def cutOff (z : ℕ → ℝ) : Cube := fun n ↦ projIcc 0 1 zero_le_one (z n)

theorem continuous_cutOff : Continuous cutOff :=
  continuous_pi fun n ↦ continuous_projIcc.comp (continuous_apply n)

/-- Small translations of a sequence stay in one class of ℓ². -/
theorem ellTwoRelation_cutOff_smallTranslation {ε : ℕ → ℝ} (hε : Summable fun n ↦ ε n ^ 2)
    (x : ℕ → ℝ) (t : ℕ → Icc (-1 : ℝ) 1) :
    ellTwoRelation (cutOff x) (cutOff (smallTranslation ε x t)) := by
  refine hε.of_nonneg_of_le (fun n ↦ sq_nonneg _) fun n ↦ ?_
  have h1 : |((cutOff x n : ℝ) - cutOff (smallTranslation ε x t) n)| ≤ |ε n| := by
    have h2 := abs_projIcc_sub_projIcc (zero_le_one (α := ℝ)) (c := x n)
      (d := smallTranslation ε x t n)
    refine h2.trans ?_
    rw [smallTranslation, sub_add_cancel_left, abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (t n).2)
  exact sq_le_sq.mpr h1

/-- Almost no sequence is in the class of a given sequence. -/
theorem eventually_not_ellTwoRelation_cutOff (a : Cube) :
    ∀ᶠ z in residual (ℕ → ℝ), ¬ ellTwoRelation (cutOff z) a := by
  let G (N : ℕ) : Set (ℕ → ℝ) := {z | ∃ n, N ≤ n ∧ 1 / 3 < |(cutOff z n : ℝ) - a n|}
  have hopen (N : ℕ) : IsOpen (G N) := by
    have h1 : G N = ⋃ n, ⋃ (_ : N ≤ n), {z | 1 / 3 < |(cutOff z n : ℝ) - a n|} := by
      ext z
      simp only [G, mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [h1]
    refine isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ isOpen_lt continuous_const ?_
    exact ((continuous_subtype_val.comp ((continuous_apply n).comp continuous_cutOff)).sub
      continuous_const).abs
  -- One of the numbers zero and one is far from a given number of the unit interval.
  have hfar (n : ℕ) : ∃ b : ℝ, 1 / 3 < |(projIcc 0 1 zero_le_one b : ℝ) - a n| := by
    have h0 := (a n).2.1
    have h1 := (a n).2.2
    rcases le_total (a n : ℝ) (1 / 2) with h | h
    · refine ⟨1, ?_⟩
      rw [projIcc_right, abs_of_nonneg (by linarith)]
      change (1 : ℝ) / 3 < 1 - a n
      linarith
    · refine ⟨0, ?_⟩
      rw [projIcc_left, abs_sub_comm]
      change (1 : ℝ) / 3 < |(a n : ℝ) - 0|
      rw [sub_zero, abs_of_nonneg h0]
      linarith
  choose b hb using hfar
  have hdense (N : ℕ) : Dense (G N) := by
    refine dense_iff_inter_open.mpr fun O hO ⟨z, hz⟩ ↦ ?_
    let y (L : ℕ) : ℕ → ℝ := fun n ↦ if n < L then z n else b n
    have hy : Tendsto y atTop (𝓝 z) := tendsto_pi_nhds.mpr fun n ↦
      tendsto_const_nhds.congr' ((eventually_gt_atTop n).mono fun L hL ↦ (if_pos hL).symm)
    obtain ⟨L, hL, hNL⟩ := ((hy.eventually (hO.mem_nhds hz)).and (eventually_ge_atTop N)).exists
    refine ⟨y L, hL, L, hNL, ?_⟩
    change 1 / 3 < |(projIcc 0 1 zero_le_one (y L L) : ℝ) - a L|
    rw [show y L L = b L from if_neg (lt_irrefl L)]
    exact hb L
  filter_upwards [eventually_countable_forall.mpr fun N ↦
    (residual_of_dense_open (hopen N) (hdense N) : ∀ᶠ z in residual _, z ∈ G N)] with z hz hsum
  have h1 : ∀ᶠ n in atTop, ((cutOff z n : ℝ) - a n) ^ 2 < 1 / 9 :=
    (show Tendsto _ _ _ from hsum.tendsto_atTop_zero).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp h1
  obtain ⟨n, hn, h2⟩ := hz N
  have h3 := hN n hn
  rw [← sq_abs] at h3
  nlinarith [abs_nonneg ((cutOff z n : ℝ) - a n)]

/-- **The relation of ℓ² is not essentially countable**: [it is not Borel reducible](goal) to an
equivalence relation [with countable classes](hyp:hF). -/
theorem not_borelReduces_ellTwoRelation_of_countable {Y : Type*} [MeasurableSpace Y]
    [MeasurableSpace.CountablySeparated Y] {F : Y → Y → Prop} (hrefl : ∀ y, F y y)
    (hF : ∀ y, {z | F y z}.Countable) : ¬ BorelReduces ellTwoRelation F := by
  rintro ⟨g, hg, h⟩
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε : Summable fun n ↦ ε n ^ 2 := by
    have h1 := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine h1.congr fun n ↦ ?_
    simp only [ε, one_div, inv_pow, Nat.cast_add, Nat.cast_one]
  obtain ⟨W, hW, hWne, y, hy⟩ := exists_open_eventually_eq_of_countable_smallTranslations
    (ε := ε) (fun n ↦ by positivity) (hg.comp continuous_cutOff.measurable) fun x ↦
      (hF (g (cutOff x))).mono (range_subset_iff.mpr fun t ↦
        (h _ _).mp (ellTwoRelation_cutOff_smallTranslation hε x t))
  obtain ⟨z₀, hz₀, hy₀⟩ := exists_mem_of_eventually hW hWne hy
  obtain ⟨z, hz, h1, h2⟩ := exists_mem_of_eventually hW hWne
    (hy.and (eventually_not_ellTwoRelation_cutOff (cutOff z₀)))
  refine h2 ((h _ _).mpr ?_)
  have h3 : g (cutOff z) = g (cutOff z₀) := (h1 hz).trans (hy₀ hz₀).symm
  rw [h3]
  exact hrefl _

/-- **The spectrum of a C*-algebra that is not of type I is not essentially countable**: [the
equivalence of the pure states of A is not Borel reducible](goal) to an equivalence relation [with
countable classes](hyp:hF) if A is separable and [not of type I](hyp:hA). -/
theorem not_borelReduces_pureState_of_countable {A : Type u} [NonUnitalCStarAlgebra A]
    [SeparableSpace A] [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]
    (hA : ¬ IsTypeI A) {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    {F : Y → Y → Prop} (hrefl : ∀ y, F y y) (hF : ∀ y, {z | F y z}.Countable) :
    ¬ BorelReduces (pureStateGNSEquivalent (A := A)) F := fun h ↦
  not_borelReduces_ellTwoRelation_of_countable hrefl hF
    ((borelReduces_ellTwoRelation_of_not_isTypeI hA).trans h)

/-! ### Rigidity -/

/-- [The CAR algebra has an averaging by finite families of its elements](goal). -/
theorem hasTraceAveraging_car : HasTraceAveraging CARAlgebra := by
  have hfin (n : ℕ) : FiniteDimensional ℂ (carInclusion n).range :=
    inferInstanceAs (FiniteDimensional ℂ (LinearMap.range (carInclusion n).toAlgHom.toLinearMap))
  refine hasTraceAveraging_of_iUnion_finiteDimensional (fun n ↦ (carInclusion n).range) ?_ ?_
  · intro n m hnm
    rintro _ ⟨M, rfl⟩
    exact ⟨carStageMap n m hnm M, DFunLike.congr_fun (carInclusion_comp hnm) M⟩
  · exact dense_iUnion_carInclusion

section Rigidity

variable {Γ : Type v} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [StandardBorelSpace Γ]
variable {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul Γ X μ]

/-- Let [D have an averaging](hyp:hD). [The probability of an ergodic
probability-preserving](hyp:hPreserving) action of [a group with property (T)](hyp:hT) without atoms
[collapses the orbit relation to the equivalence of the pure states of D](goal). -/
theorem collapsingMeasure_pureState {D : Type u} [CStarAlgebra D] [SeparableSpace D]
    (hD : HasTraceAveraging D) [MeasurableSpace Pure[D]] [BorelSpace Pure[D]]
    (hT : DiscretePropertyT.{v, max u w} Γ) (hAction : Measurable (fun z : Γ × X => z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ) [NullSingletonClass μ] :
    CollapsingMeasure μ (fun x y ↦ y ∈ MulAction.orbit Γ x) (pureStateGNSEquivalent (A := D)) where
  null_class y := by
    have h1 : (MulAction.orbit Γ y).Countable := countable_range _
    exact (h1.mono fun z (hz : y ∈ MulAction.orbit Γ z) ↦
      MulAction.mem_orbit_symm.mp hz).measure_zero _
  collapse S hS hpos f hf hom := by
    refine ae_orbitHom_of_positive_restriction (G := Γ) pureStateGNSEquivalent
      pureStateGNSEquivalent_equivalence (fun g ↦ (hPreserving g).measurable)
      (fun F hF hOrbit ↦ ?_) hS hpos f hf fun x y h ↦ hom x y (MulAction.mem_orbit_iff.mpr h)
    obtain ⟨x₀, hx₀⟩ := ae_pureStateGNSEquivalent_of_averaging_orbit_hom hD F hF hT hAction
      hPreserving hOrbit
    exact ⟨F x₀, hx₀⟩

/-- **Rigidity for the relation of ℓ².** Let a [group with property (T)](hyp:hT) act ergodically on
a standard probability space without atoms and [preserve the probability](hyp:hPreserving). Then
[Borel maps on sets of positive measure to the Hilbert cube that send orbits to classes of ℓ² take
almost all their values in one class](goal). -/
theorem collapsingMeasure_ellTwoRelation (hT : DiscretePropertyT.{v, w} Γ)
    (hAction : Measurable (fun z : Γ × X => z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ) [NullSingletonClass μ] :
    CollapsingMeasure μ (fun x y ↦ y ∈ MulAction.orbit Γ x) ellTwoRelation := by
  let _ : MeasurableSpace (WeakDual ℂ CARAlgebra) := borel _
  have : BorelSpace (WeakDual ℂ CARAlgebra) := ⟨rfl⟩
  exact (collapsingMeasure_pureState hasTraceAveraging_car hT hAction hPreserving).of_borelReduces
    borelReduces_ellTwoRelation_car pureStateGNSEquivalent_equivalence

/-- **Incomparability with orbit relations of groups with property (T)**: for a separable
unital C*-algebra D [with an averaging](hyp:hD) that is [not of type I](hyp:hI), [neither of the
equivalence of the pure states of D and the orbit relation of an ergodic
probability-preserving](hyp:hPreserving) action of [a group with property (T)](hyp:hT) without atoms
[is Borel reducible to the other](goal). -/
theorem pureState_incomparable_orbit {D : Type u} [CStarAlgebra D] [SeparableSpace D]
    [NullSingletonClass μ] (hD : HasTraceAveraging D) (hI : ¬ IsTypeI D)
    [MeasurableSpace (WeakDual ℂ D)] [BorelSpace (WeakDual ℂ D)]
    (hT : DiscretePropertyT.{v, max u w} Γ) (hAction : Measurable (fun z : Γ × X => z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ) :
    ¬ BorelReduces (fun x y : X ↦ y ∈ MulAction.orbit Γ x) (pureStateGNSEquivalent (A := D)) ∧
      ¬ BorelReduces (pureStateGNSEquivalent (A := D)) (fun x y : X ↦ y ∈ MulAction.orbit Γ x) :=
  ⟨(collapsingMeasure_pureState hD hT hAction hPreserving).not_borelReduces
    pureStateGNSEquivalent_equivalence,
    not_borelReduces_pureState_of_countable hI (fun x ↦ MulAction.mem_orbit_self x)
      fun x ↦ countable_range fun g : Γ ↦ g • x⟩

end Rigidity

/-! ### The universal countable Borel equivalence relation -/

local notation "K" => SL3DyadicCompletion
local notation "Γ" => SL3Integer

local instance ellTwoCompletionMeasurableSpace : MeasurableSpace K := borel K
local instance ellTwoCompletionBorelSpace : BorelSpace K := ⟨rfl⟩

noncomputable local instance ellTwoCompletionAction : MulAction Γ K :=
  compactDenseTranslationAction sl3DyadicCompletionMap

local instance ellTwoCompletionContinuousAction : ContinuousConstSMul Γ K where
  continuous_const_smul g := by
    change Continuous (fun x : K ↦ sl3DyadicCompletionMap g * x)
    exact continuous_const.mul continuous_id

/-- [The orbit relation of the special linear group of degree three over the integers on its dyadic
completion is Borel reducible to the universal countable Borel equivalence relation](goal). -/
theorem borelReduces_sl3Dyadic_paperEInfinity :
    BorelReduces (fun x y : K ↦ y ∈ MulAction.orbit Γ x) paperEInfinity := by
  let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric _
  have : PolishSpace K := inferInstance
  have hcount : Countable Γ := by
    change Countable {M : Matrix (Fin 3) (Fin 3) ℤ // M.det = 1}
    let _ : Countable (Matrix (Fin 3) (Fin 3) ℤ) :=
      inferInstanceAs (Countable (Fin 3 → Fin 3 → ℤ))
    infer_instance
  let P : BorelQuotientPresentation K :=
    { relation :=
        { r := fun x y ↦ y ∈ MulAction.orbit Γ x
          iseqv := ⟨fun x ↦ MulAction.mem_orbit_self x, fun h ↦ MulAction.mem_orbit_symm.mp h,
            fun {x y z} h1 h2 ↦ by
              rw [← MulAction.orbit_eq_iff] at h1 h2 ⊢
              exact h2.trans h1⟩ }
      relation_measurable := by
        have h1 : {p : K × K | p.2 ∈ MulAction.orbit Γ p.1} = ⋃ g : Γ, {p | g • p.1 = p.2} := by
          ext p
          simp only [mem_ofPred_eq, mem_iUnion, MulAction.mem_orbit_iff]
        change MeasurableSet {p : K × K | p.2 ∈ MulAction.orbit Γ p.1}
        rw [h1]
        exact MeasurableSet.iUnion fun g ↦ (isClosed_eq
          ((continuous_const_smul g).comp continuous_fst) continuous_snd).measurableSet }
  obtain ⟨f, hf, -, h⟩ := doughertyJacksonKechris1994_proposition_1_8 P
    fun x ↦ countable_range fun g : Γ ↦ g • x
  exact ⟨f, hf, h⟩

/-- [The universal countable Borel equivalence relation is not Borel reducible to the equivalence of
the pure states](goal) of a separable unital C*-algebra [with an averaging](hyp:hD). -/
theorem not_borelReduces_paperEInfinity_pureState {D : Type u} [CStarAlgebra D] [SeparableSpace D]
    (hD : HasTraceAveraging D) [MeasurableSpace Pure[D]] [BorelSpace Pure[D]] :
    ¬ BorelReduces paperEInfinity (pureStateGNSEquivalent (A := D)) := fun h ↦ by
  obtain ⟨_, _, hProb, _⟩ := sl3DyadicCompactAction
  let _ : IsProbabilityMeasure (compactNormalizedHaar K) := hProb
  exact (sl3Dyadic_collapsingMeasure hD).not_borelReduces pureStateGNSEquivalent_equivalence
    (borelReduces_sl3Dyadic_paperEInfinity.trans h)

/-- [The universal countable Borel equivalence relation is not Borel reducible to the relation of
ℓ²](goal). -/
theorem not_borelReduces_paperEInfinity_ellTwoRelation :
    ¬ BorelReduces paperEInfinity ellTwoRelation := fun h ↦ by
  let _ : MeasurableSpace (WeakDual ℂ CARAlgebra) := borel _
  have : BorelSpace (WeakDual ℂ CARAlgebra) := ⟨rfl⟩
  exact not_borelReduces_paperEInfinity_pureState hasTraceAveraging_car
    (h.trans borelReduces_ellTwoRelation_car)

/-- **Incomparability with the universal countable relation**: for a separable unital C*-algebra D
[with an averaging](hyp:hD) that is [not of type I](hyp:hI), such as the CAR algebra, [neither of
the equivalence of the pure states of D and the universal countable Borel equivalence relation is
Borel reducible to the other](goal). -/
theorem pureState_incomparable_paperEInfinity {D : Type u} [CStarAlgebra D] [SeparableSpace D]
    (hD : HasTraceAveraging D) (hI : ¬ IsTypeI D) [MeasurableSpace (WeakDual ℂ D)]
    [BorelSpace (WeakDual ℂ D)] :
    ¬ BorelReduces paperEInfinity (pureStateGNSEquivalent (A := D)) ∧
      ¬ BorelReduces (pureStateGNSEquivalent (A := D)) paperEInfinity :=
  ⟨not_borelReduces_paperEInfinity_pureState hD,
    not_borelReduces_pureState_of_countable hI
      (fun p ↦ (paperEInfinityPresentation_rel_iff p p).mp
        (paperEInfinityPresentation.relation.iseqv.refl p))
      fun p ↦ (countable_paperEInfinity_class p).mono
        fun q hq ↦ (paperEInfinityPresentation_rel_iff p q).mpr hq⟩

end Papers.DixmierSpectra260926319v2.Certificate
