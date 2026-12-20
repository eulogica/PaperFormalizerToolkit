module

public import Papers.DixmierSpectra260926319v2.Certificate.EventualEqualityQuotient
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.ZeroOne

/-!
# The fair Bernoulli laws on Cantor fibers

Prefix replacement makes an eventual-equality-invariant Borel event measurable
with respect to every tail sigma-algebra. The product measure therefore takes
only the values zero and one on these events.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

noncomputable def fairBitProbability : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private instance : IsProbabilityMeasure fairBitProbability where
  measure_univ := by
    simpa [fairBitProbability, Measure.add_apply, Measure.smul_apply, smul_eq_mul] using
      ENNReal.add_halves (1 : ℝ≥0∞)

private theorem fairBitProbability_singleton (b : Bool) :
    fairBitProbability {b} = 1 / 2 := by
  cases b <;> simp [fairBitProbability, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply]

/-- The countable product of fair independent two-point measures. -/
noncomputable def fairCantorProbability : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairBitProbability)

instance : IsProbabilityMeasure fairCantorProbability := by
  unfold fairCantorProbability
  infer_instance

private def coordinateSigma (n : ℕ) : MeasurableSpace (ℕ → Bool) :=
  MeasurableSpace.comap (fun a : ℕ → Bool ↦ a n) inferInstance

private def resetPrefix (N : ℕ) (a : ℕ → Bool) (n : ℕ) : Bool :=
  if N ≤ n then a n else false

private theorem measurable_resetPrefix_tail (N : ℕ) :
    @Measurable (ℕ → Bool) (ℕ → Bool)
      (⨆ n ≥ N, coordinateSigma n) inferInstance (resetPrefix N) := by
  apply measurable_iff_comap_le.mpr
  change (MeasurableSpace.pi (X := fun _ : ℕ => Bool)).comap (resetPrefix N) ≤ _
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  apply iSup_le
  intro n
  apply measurable_iff_comap_le.mp
  change @Measurable (ℕ → Bool) Bool (⨆ i ≥ N, coordinateSigma i) inferInstance
    (fun a => resetPrefix N a n)
  by_cases hn : N ≤ n
  · have hLe : coordinateSigma n ≤ ⨆ i ≥ N, coordinateSigma i :=
      le_iSup_of_le n (le_iSup (fun _ : N ≤ n ↦ coordinateSigma n) hn)
    simpa only [resetPrefix, if_pos hn] using
      (Measurable.of_comap_le hLe :
        @Measurable (ℕ → Bool) Bool (⨆ i ≥ N, coordinateSigma i) inferInstance (fun a ↦ a n))
  · simpa only [resetPrefix, if_neg hn] using
      (measurable_const :
        @Measurable (ℕ → Bool) Bool (⨆ i ≥ N, coordinateSigma i) inferInstance (fun _ ↦ false))

/-- Borel sets invariant under eventual equality have fair Bernoulli measure
zero or one. -/
theorem fairCantorProbability_zero_or_one {A : Set (ℕ → Bool)} (hA : MeasurableSet A)
    (hInvariant : ∀ a b, beckerKechrisE0 a b → (a ∈ A ↔ b ∈ A)) :
    fairCantorProbability A = 0 ∨ fairCantorProbability A = 1 := by
  have hIndep : iIndep coordinateSigma fairCantorProbability :=
    (iIndepFun_iff_iIndep (fun _ : ℕ ↦ (inferInstance : MeasurableSpace Bool))
      (fun n (a : ℕ → Bool) ↦ a n) fairCantorProbability).1
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ fairBitProbability)
        (X := fun _ b ↦ b) fun _ ↦ measurable_id)
  apply measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun n ↦ (measurable_pi_apply n).comap_le) hIndep
  rw [Filter.limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro N
  have hPreimage : resetPrefix N ⁻¹' A = A := by
    ext a
    exact hInvariant (resetPrefix N a) a ⟨N, fun n hn ↦ by simp only [resetPrefix, if_pos hn]⟩
  exact hPreimage ▸ measurable_resetPrefix_tail N hA

theorem fairCantorProbability_singleton (a : ℕ → Bool) :
    fairCantorProbability {a} = 0 := by
  have hBound (n : ℕ) : fairCantorProbability {a} ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    let V := Set.pi (↑(Finset.range n) : Set ℕ) (fun i : ℕ ↦ {a i})
    have hSub : {a} ⊆ V := by
      intro b hb
      exact (mem_singleton_iff.1 hb).symm ▸ (show a ∈ V from fun _ _ ↦ rfl)
    have hValue : fairCantorProbability V = (1 / 2 : ℝ≥0∞) ^ n := by
      unfold fairCantorProbability
      dsimp only [V]
      rw [Measure.infinitePi_pi (fun _ : ℕ ↦ fairBitProbability)
          (fun i _ ↦ measurableSet_singleton (a i))]
      simp [fairBitProbability_singleton]
    exact (measure_mono hSub).trans_eq hValue
  have hHalf : (1 / 2 : ℝ≥0∞) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  exact le_antisymm
    (isClosed_Ici.mem_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hHalf)
      (Eventually.of_forall hBound)) bot_le

theorem fairCantorProbability_eventualEquality_class (a : ℕ → Bool) :
    fairCantorProbability {b | beckerKechrisE0 a b} = 0 :=
  (measure_null_iff_singleton (countable_beckerKechrisE0_class a)).2
    (fun b _ ↦ fairCantorProbability_singleton b)

section Fiber

variable {D H : Type*} [MeasurableSpace D] [MeasurableSpace H]

/-- The pushforward probabilities obtained by sampling the Cantor coordinate
at a fixed parameter. -/
noncomputable def cantorFiberLaw (f : D × (ℕ → Bool) → H) (d : D) : Measure H :=
  fairCantorProbability.map (fun a ↦ f (d, a))

private theorem measurable_cantorFiber_section {f : D × (ℕ → Bool) → H}
    (hf : Measurable f) (d : D) : Measurable (fun a ↦ f (d, a)) :=
  hf.comp (measurable_const.prodMk measurable_id)

theorem cantorFiberLaw_isProbability {f : D × (ℕ → Bool) → H} (hf : Measurable f) (d : D) :
    IsProbabilityMeasure (cantorFiberLaw f d) :=
  Measure.isProbabilityMeasure_map (measurable_cantorFiber_section hf d).aemeasurable

theorem cantorFiberLaw_isZeroOne {f : D × (ℕ → Bool) → H} (hf : Measurable f)
    (hConstant : ∀ d a b, beckerKechrisE0 a b → f (d, a) = f (d, b)) (d : D) :
    IsZeroOneMeasure (cantorFiberLaw f d) where
  zero_one₀ {B} hB := by
    rw [cantorFiberLaw, Measure.map_apply (measurable_cantorFiber_section hf d) hB]
    apply fairCantorProbability_zero_or_one (measurable_cantorFiber_section hf d hB)
    intro a b hab
    change f (d, a) ∈ B ↔ f (d, b) ∈ B
    rw [hConstant d a b hab]

theorem cantorFiberLaw_singleton [MeasurableSingletonClass H]
    {f : D × (ℕ → Bool) → H} (hf : Measurable f)
    (hReflects : ∀ d a b, f (d, a) = f (d, b) → beckerKechrisE0 a b) (d : D) (x : H) :
    cantorFiberLaw f d {x} = 0 := by
  rw [cantorFiberLaw, Measure.map_apply (measurable_cantorFiber_section hf d)
    (measurableSet_singleton x)]
  let V := (fun a ↦ f (d, a)) ⁻¹' {x}
  change fairCantorProbability V = 0
  by_cases h : V.Nonempty
  · obtain ⟨a, ha⟩ := h
    have hSub : V ⊆ {b | beckerKechrisE0 a b} := by
      intro b hb
      exact hReflects d a b ((mem_singleton_iff.1 ha).trans (mem_singleton_iff.1 hb).symm)
    exact le_antisymm ((measure_mono hSub).trans_eq
      (fairCantorProbability_eventualEquality_class a)) bot_le
  · rw [not_nonempty_iff_eq_empty.1 h, measure_empty]

theorem measurable_cantorFiberLaw_apply {f : D × (ℕ → Bool) → H} (hf : Measurable f)
    {B : Set H} (hB : MeasurableSet B) : Measurable (fun d ↦ cantorFiberLaw f d B) := by
  have hEq (d : D) : cantorFiberLaw f d B = fairCantorProbability (Prod.mk d ⁻¹' (f ⁻¹' B)) :=
    Measure.map_apply (measurable_cantorFiber_section hf d) hB
  simp only [hEq]
  exact measurable_measure_prodMk_left (hf hB)

theorem cantorFiberLaw_eq_one_iff {f : D × (ℕ → Bool) → H} (hf : Measurable f)
    {B : Set H} (hB : MeasurableSet B) (d : D) {p : Prop}
    (hAgree : ∀ a, (f (d, a) ∈ B ↔ p)) :
    cantorFiberLaw f d B = 1 ↔ p := by
  rw [cantorFiberLaw, Measure.map_apply (measurable_cantorFiber_section hf d) hB]
  by_cases hp : p
  · have hAll : (fun a ↦ f (d, a)) ⁻¹' B = univ :=
      eq_univ_of_forall fun a ↦ (hAgree a).2 hp
    simp [hAll, hp]
  · have hNone : (fun a ↦ f (d, a)) ⁻¹' B = ∅ :=
      eq_empty_iff_forall_notMem.2 fun a ha ↦ hp ((hAgree a).1 ha)
    simp [hNone, hp]

end Fiber

/-- A singleton of the quotient sigma-algebra is measurable, since its
preimage is a section of the Borel presenting relation. -/
theorem measurableSingletonClass_quotient {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (P : BorelQuotientPresentation X) : MeasurableSingletonClass (Quotient P.relation) := by
  constructor
  intro q
  refine Quotient.inductionOn q (fun x ↦ ?_)
  apply P.measurableSet_quotient_iff.2
  have hEq : P.quotientMap ⁻¹' {P.quotientMap x} =
      (fun y : X ↦ (y, x)) ⁻¹' {p : X × X | P.relation.r p.1 p.2} := by
    ext y
    change P.quotientMap y = P.quotientMap x ↔ P.relation.r y x
    exact ⟨Quotient.exact, Quotient.sound⟩
  change MeasurableSet (P.quotientMap ⁻¹' {P.quotientMap x})
  rw [hEq]
  exact (measurable_id.prodMk measurable_const) P.relation_measurable

end Papers.DixmierSpectra260926319v2.Certificate

end
