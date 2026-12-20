module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorGaugeClosure
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetIntrinsicLinearRanges
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiTopology
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiStageOneIdentification

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Set Topology TopologicalSpace
open scoped Pointwise

variable {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [SeparableSpace A] [AddCommGroup H] [Module ℝ H] [UniformSpace H] [IsUniformAddGroup H]
  [T1Space H] [ContinuousSMul ℝ H] [IsTopologicalGroup (Multiplicative H)]
  [PolishSpace (Multiplicative H)] (R : A →L[ℝ] H) (hi : Function.Injective R)

theorem mem_firstCarrier_iff_closedBall_translates (z : H) :
    Multiplicative.ofAdd z ∈ Solecki.firstCarrier
      (PolishSubgroup.ofContinuousInjectiveLinearMap R.toLinearMap R.continuous hi) ↔
      ∀ r : ℝ, 0 < r → ∃ a : A, z - R a ∈ closure (R '' Metric.closedBall 0 r) := by
  let K := PolishSubgroup.ofContinuousInjectiveLinearMap R.toLinearMap R.continuous hi
  let : TopologicalSpace K.subgroup := K.topology
  let : PolishSpace (Multiplicative A) := inferInstanceAs (PolishSpace A)
  let fm : Multiplicative A →* Multiplicative H := R.toLinearMap.toAddMonoidHom.toMultiplicative
  let e : Multiplicative A ≃ₜ K.subgroup :=
    PolishSubgroup.rangeHomeomorph fm R.continuous hi
  have hEval (a : A) : Multiplicative.toAdd (e (Multiplicative.ofAdd a)).val = R a :=
    PolishSubgroup.coe_rangeHomeomorph_apply fm R.continuous hi (Multiplicative.ofAdd a)
  have hOne : e (Multiplicative.ofAdd (0 : A)) = 1 := by
    apply Subtype.ext
    exact (hEval 0).trans R.map_zero
  change Multiplicative.ofAdd z ∈ Solecki.firstCarrier K ↔ _
  constructor
  · intro hz r hr
    let U : Set K.subgroup := e '' Metric.ball (0 : A) r
    have hOpen : @IsOpen _ K.topology U := e.isOpenMap _ Metric.isOpen_ball
    have hOneU : (1 : K.subgroup) ∈ U :=
      ⟨Multiplicative.ofAdd 0, Metric.mem_ball_self hr, hOne⟩
    obtain ⟨a, _, ha, _⟩ := hz U hOpen hOneU
    obtain ⟨a₀, rfl⟩ := e.surjective a
    refine ⟨Multiplicative.toAdd a₀, ?_⟩
    have hImage : ((fun y : K.subgroup ↦ Multiplicative.toAdd y.val) '' U) ⊆
        R '' Metric.closedBall 0 r := by
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨Multiplicative.toAdd v, Metric.ball_subset_closedBall hv, hEval _ |>.symm⟩
    apply closure_mono hImage
    change -Multiplicative.toAdd (e a₀).val + z ∈
      closure ((fun y : K.subgroup ↦ Multiplicative.toAdd y.val) '' U) at ha
    have he : Multiplicative.toAdd (e a₀).val = R (Multiplicative.toAdd a₀) :=
      hEval (Multiplicative.toAdd a₀)
    rw [he] at ha
    simpa only [sub_eq_add_neg, add_comm z] using ha
  · intro hz U hOpen hOneU
    have hPullback : IsOpen (e ⁻¹' U : Set A) := e.continuous.isOpen_preimage _ hOpen
    have hZero : (0 : A) ∈ e ⁻¹' U := by
      change e (Multiplicative.ofAdd (0 : A)) ∈ U
      rwa [hOne]
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hPullback 0 hZero
    let s := r / 2
    have hs : 0 < s := by dsimp [s]; positivity
    have hs_lt : s < r := by dsimp [s]; linarith
    obtain ⟨a, ha⟩ := hz s hs
    have hImage : R '' Metric.closedBall 0 s ⊆
        (fun y : K.subgroup ↦ Multiplicative.toAdd y.val) '' U := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨e (Multiplicative.ofAdd v), hBall (Metric.closedBall_subset_ball hs_lt hv), hEval v⟩
    have hMem := closure_mono hImage ha
    refine ⟨e (Multiplicative.ofAdd a), e (Multiplicative.ofAdd a), ?_, ?_⟩
    · change -Multiplicative.toAdd (e (Multiplicative.ofAdd a)).val + z ∈
        closure ((fun y : K.subgroup ↦ Multiplicative.toAdd y.val) '' U)
      rw [hEval, add_comm, ← sub_eq_add_neg]
      exact hMem
    · change z + -Multiplicative.toAdd (e (Multiplicative.ofAdd a)).val ∈
        closure ((fun y : K.subgroup ↦ Multiplicative.toAdd y.val) '' U)
      rwa [hEval, ← sub_eq_add_neg]

theorem linearFirstStage_eq_soleckiFirst :
    (linearFirstStage (H := H) R : Set (Multiplicative H)) = Solecki.firstCarrier
      (PolishSubgroup.ofContinuousInjectiveLinearMap R.toLinearMap R.continuous hi) := by
  ext z
  exact (mem_linearFirstStage_iff R z).trans
    (mem_firstCarrier_iff_closedBall_translates R hi z).symm

/-- The closure in the exact gauge norm, viewed as a compatible Polish subgroup
of the original ambient space. -/
noncomputable def operatorGaugeClosurePolishSubgroup [CompleteSpace H] :
    PolishSubgroup (Multiplicative H) := by
  letI := operatorGaugeNormedAddCommGroup R
  letI := operatorGaugeUniformSpace R
  letI := operatorGaugeTopology R
  letI := operatorGaugeClosure_completeSpace R
  letI := operatorGaugeClosure_separableSpace R
  exact PolishSubgroup.ofContinuousInjectiveLinearMap (operatorGaugeClosureInclusion R).toLinearMap
    (operatorGaugeClosureInclusion R).continuous (operatorGaugeClosureInclusion_injective R)

variable [CompleteSpace H]

/-- The first Solecki subgroup is the closure of the given range in the
complete norm on the finite-dilate submodule, with its canonical topology. -/
-- @node: lem:lim-lem-gauge
lemma lim_lem_gauge :
    (operatorGaugeSubmodule R : Set H) = (⋃ n : ℕ, ((n : ℝ) + 1) • operatorGaugeDisk R) ∧
    (letI := operatorGaugeNormedAddCommGroup R
     letI := operatorGaugeUniformSpace R
     letI := operatorGaugeTopology R
     (∀ x : operatorGaugeSubmodule R, ‖x‖ = gauge (operatorGaugeDisk R) x.val) ∧
     Nonempty (NormedSpace ℝ (operatorGaugeSubmodule R)) ∧
     CompleteSpace (operatorGaugeSubmodule R) ∧
     Continuous (fun x : operatorGaugeSubmodule R ↦ x.val) ∧
     CompleteSpace (operatorGaugeClosure R) ∧ SeparableSpace (operatorGaugeClosure R)) ∧
    (soleckiFirstPolishSubgroup (PolishSubgroup.ofContinuousInjectiveLinearMap
      R.toLinearMap R.continuous hi) = operatorGaugeClosurePolishSubgroup R) ∧
    (linearFirstStage (H := H) R : Set (Multiplicative H)) = Solecki.firstCarrier
      (PolishSubgroup.ofContinuousInjectiveLinearMap R.toLinearMap R.continuous hi) := by
  let := operatorGaugeNormedAddCommGroup R
  let := operatorGaugeUniformSpace R
  let := operatorGaugeTopology R
  refine ⟨operatorGaugeSubmodule_eq_union R, ⟨operatorGauge_norm_eq_gauge R,
    ⟨operatorGaugeNormedSpace R⟩, operatorGauge_completeSpace R,
    (operatorGaugeInclusion R).continuous, operatorGaugeClosure_completeSpace R,
    operatorGaugeClosure_separableSpace R⟩, ?_,
    linearFirstStage_eq_soleckiFirst R hi⟩
  apply PolishSubgroup.eq_of_subgroup_eq
  ext z
  change z ∈ ((soleckiFirstPolishSubgroup (PolishSubgroup.ofContinuousInjectiveLinearMap
    R.toLinearMap R.continuous hi)).subgroup : Set (Multiplicative H)) ↔ _
  rw [soleckiFirstPolishSubgroup_carrier]
  exact (mem_firstCarrier_iff_closedBall_translates R hi (Multiplicative.toAdd z)).trans
    (mem_operatorGaugeClosureInclusion_iff R (Multiplicative.toAdd z)).symm

theorem soleckiStage_one_eq_operatorGaugeClosure :
    soleckiStage (PolishSubgroup.ofContinuousInjectiveLinearMap R.toLinearMap R.continuous hi)
      CountableOrdinal.one = operatorGaugeClosurePolishSubgroup R := by
  rw [soleckiStage_one_eq_first]
  exact (lim_lem_gauge R hi).2.2.1

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
