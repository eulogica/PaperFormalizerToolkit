module

public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.UniformSpace.Basic
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforeTopology
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforeInvariantMetric
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootCLI
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceStageTopology
public import Papers.ComplexityPolishSubgroups20261115.Foundations.Nonarchimedean
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRange

@[expose] public section

open Filter Set Topology
open scoped Ordinal

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

/-! ### The exact sigma(H) carrier and its Polish topology -/

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- Finitely supported first columns, with the wrappers recording multiplicative
group laws on both the values and the Finsupp carrier. -/
abbrev NonarchFirstColumn := Multiplicative (Nat →₀ Additive G)

/-- All non-first inner columns, with the literal product index from the manuscript. -/
abbrev NonarchOtherColumns := Nat → ({k : PNat // k ≠ 1} → G)

/-- The source topology is discrete on the first column and product topology on the
remaining coordinates. The first-column topology is installed in the section below. -/
abbrev NonarchSigma := NonarchFirstColumn G × NonarchOtherColumns G

section SigmaTopology

local instance firstColumnTopology : TopologicalSpace (NonarchFirstColumn G) := ⊥
local instance firstColumnDiscrete : DiscreteTopology (NonarchFirstColumn G) :=
  discreteTopology_bot _

/-- The bounded left-invariant discrete metric on any group. -/
noncomputable def nonarchDiscreteGroupMetric {A : Type*} [Group A] : MetricSpace A := by
  classical
  exact
    { dist x y := if x = y then 0 else 1
      dist_self x := by simp
      dist_comm x y := by
        obtain h | h := eq_or_ne x y
        · simp [h]
        · have h' : y ≠ x := fun hyx => h hyx.symm
          simp [h, h']
      dist_triangle x y z := by
        by_cases hxy : x = y <;> by_cases hxz : x = z <;>
          by_cases hyz : y = z <;> simp_all
      eq_of_dist_eq_zero := by simp }
theorem nonarchDiscreteGroupMetric_uniformSpace {A : Type*} [Group A] :
    (nonarchDiscreteGroupMetric (A := A)).toUniformSpace = ⊥ := by
  classical
  letI : MetricSpace A := nonarchDiscreteGroupMetric (A := A)
  apply Metric.uniformSpace_eq_bot.mpr
  refine ⟨1, by norm_num, ?_⟩
  intro x y hxy
  by_cases h : x = y
  · exact False.elim (hxy h)
  · change (1 : ℝ) ≤ (if x = y then (0 : ℝ) else 1)
    simp [h]
theorem nonarchDiscreteGroupMetric_topology {A : Type*} [Group A]
    (t : TopologicalSpace A) [@DiscreteTopology A t] :
    (nonarchDiscreteGroupMetric (A := A)).toUniformSpace.toTopologicalSpace = t := by
  rw [nonarchDiscreteGroupMetric_uniformSpace]
  calc
    (⊥ : TopologicalSpace A) = ⊥ := rfl
    _ = t := (DiscreteTopology.eq_bot (t := t)).symm

theorem nonarchDiscreteGroupMetric_complete {A : Type*} [Group A] :
    @CompleteSpace A (nonarchDiscreteGroupMetric (A := A)).toUniformSpace := by
  rw [nonarchDiscreteGroupMetric_uniformSpace]
  infer_instance

theorem nonarchDiscreteGroupMetric_mul_left_isometry {A : Type*} [Group A] (c : A) :
    letI : MetricSpace A := nonarchDiscreteGroupMetric (A := A)
    Isometry (fun x : A ↦ c * x) := by
  classical
  letI : MetricSpace A := nonarchDiscreteGroupMetric (A := A)
  apply isometry_iff_dist_eq.2
  intro x y
  by_cases hxy : x = y
  · subst y
    simp
  · have hmul : c * x ≠ c * y := by
      intro h
      exact hxy (mul_left_cancel h)
    change (if c * x = c * y then (0 : ℝ) else 1) = (if x = y then 0 else 1)
    simp [hxy, hmul]
theorem nonarchimedean_of_discrete {A : Type*} [Group A] [TopologicalSpace A]
    [DiscreteTopology A] : NonarchimedeanGroup A := by
  refine { toIsTopologicalGroup := inferInstance, is_nonarchimedean := ?_ }
  intro U hU
  refine ⟨{ (⊥ : Subgroup A) with isOpen' := isOpen_discrete _ }, ?_⟩
  intro x hx
  change x ∈ (⊥ : Subgroup A) at hx
  have hx1 : x = 1 := by simpa using hx
  simpa [hx1] using mem_of_mem_nhds hU

/-- At each outer row, read the finite-support column at inner coordinate 1 and the
free product coordinates everywhere else. -/
noncomputable def nonarchSigmaRow (z : NonarchSigma G) : Nat → PNat → G :=
  fun n k ↦ if hk : k = 1 then
    (Multiplicative.toAdd z.1 n).toMul
  else z.2 n ⟨k, hk⟩

/-- The algebraic homomorphism into the ambient row group H^Nat. -/
noncomputable def nonarchSigmaRowHom : NonarchSigma G →* (Nat → PNat → G) where
  toFun := nonarchSigmaRow G
  map_one' := by
    funext n k
    by_cases hk : k = 1 <;> simp [nonarchSigmaRow, hk]
  map_mul' x y := by
    funext n k
    by_cases hk : k = 1 <;> simp [nonarchSigmaRow, hk]

/-- Its range is exactly the manuscript's eventual-identity-first-column sigma(H).
The eventual identity condition is not a finite-support condition on whole rows. -/
def nonarchSigmaCondition (z : Nat → PNat → G) : Prop :=
  ∀ᶠ n : Nat in atTop, z n 1 = 1

theorem nonarchSigmaRowHom_injective :
    Function.Injective (nonarchSigmaRowHom G) := by
  intro x y h
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    apply Finsupp.ext
    intro n
    apply Additive.toMul.injective
    exact congrFun (congrFun h n) 1
  · funext n k
    have hnk := congrFun (congrFun h n) k.val
    change nonarchSigmaRow G x n k.val = nonarchSigmaRow G y n k.val at hnk
    simpa [nonarchSigmaRow, k.property] using hnk

theorem nonarchSigmaRowHom_continuous :
    Continuous (nonarchSigmaRowHom G) := by
  change Continuous (fun z : NonarchSigma G => fun n k => nonarchSigmaRow G z n k)
  apply continuous_pi
  intro n
  apply continuous_pi
  intro k
  by_cases hk : k = 1
  · subst k
    change Continuous (fun z : NonarchSigma G =>
      (Multiplicative.toAdd z.1 n).toMul)
    exact (continuous_of_discreteTopology (f := fun x : NonarchFirstColumn G =>
      (Multiplicative.toAdd x n).toMul)).comp continuous_fst
  · simp only [nonarchSigmaRow, dif_neg hk]
    have hrow : Continuous (fun q : NonarchOtherColumns G => q n) :=
      continuous_apply n
    have hcol : Continuous (fun q : {k : PNat // k ≠ 1} → G => q ⟨k, hk⟩) :=
      continuous_apply (⟨k, hk⟩ : {k : PNat // k ≠ 1})
    exact (hcol.comp hrow).comp continuous_snd

theorem range_nonarchSigmaRowHom :
    Set.range (nonarchSigmaRowHom G) = {z | nonarchSigmaCondition G z} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    change ∀ᶠ n : Nat in atTop, nonarchSigmaRow G x n 1 = 1
    have hzero : ∀ᶠ n : Nat in atTop, x.1.toAdd n = 0 := by
      filter_upwards [Filter.Eventually.filter_mono atTop_le_cofinite
        x.1.toAdd.support.eventually_cofinite_notMem] with n hn
      exact Finsupp.notMem_support_iff.mp hn
    filter_upwards [hzero] with n hn
    change (Multiplicative.toAdd x.1 n).toMul = 1
    rw [hn]
    simp
  · intro hz
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hz
    let f : Nat → Additive G := fun n ↦ Additive.ofMul (z n 1)
    have hfinite : (Function.support f).Finite := by
      apply Set.Finite.subset (Set.finite_Iio N)
      intro n hn
      by_contra hnN
      have htail : N ≤ n := le_of_not_gt hnN
      have hzn := hN n htail
      apply hn
      simp [Function.mem_support, f, hzn]
    let u : Nat →₀ Additive G := Finsupp.ofSupportFinite f hfinite
    let x : NonarchSigma G := (Multiplicative.ofAdd u, fun n k ↦ z n k.val)
    refine ⟨x, ?_⟩
    funext n k
    by_cases hk : k = 1
    · subst k
      simp [nonarchSigmaRowHom, nonarchSigmaRow, x, u, f,
        Finsupp.ofSupportFinite_coe]
    · simp [nonarchSigmaRowHom, nonarchSigmaRow, x, hk]

variable {H : Type*} [Group H] [TopologicalSpace H]

/-- The group identification also identifies the stated product topologies; both
continuity directions are recorded because Sigma's topology is deliberately finer
than the subspace topology inherited from H^Nat. -/
def nonarchSigmaAmbientCoordinates (eH : H ≃* (PNat → G))
    (heH : Continuous eH) (heHsymm : Continuous eH.symm) :
    H ≃ₜ (PNat → G) where
  toEquiv := eH.toEquiv
  continuous_toFun := heH
  continuous_invFun := heHsymm

/-- Send the literal Sigma row into the manuscript's ambient H using the chosen
topological-group coordinate identification H ≃* G^PNat. -/
noncomputable def nonarchSigmaRowHomInto (eH : H ≃* (PNat → G)) :
    NonarchSigma G →* (Nat → H) where
  toFun z n := eH.symm (nonarchSigmaRowHom G z n)
  map_one' := by
    funext n
    simp
  map_mul' x y := by
    funext n
    simp [map_mul]

theorem nonarchSigmaRowHomInto_continuous (eH : H ≃* (PNat → G))
    (heHsymm : Continuous eH.symm) :
    Continuous (nonarchSigmaRowHomInto G eH) := by
  apply continuous_pi
  intro n
  exact heHsymm.comp
    ((continuous_apply n).comp (nonarchSigmaRowHom_continuous G))

theorem nonarchSigmaRowHomInto_injective (eH : H ≃* (PNat → G))
    (hinj : Function.Injective (nonarchSigmaRowHom G)) :
    Function.Injective (nonarchSigmaRowHomInto G eH) := by
  intro x y hxy
  apply hinj
  funext n
  exact eH.symm.injective (congrFun hxy n)

theorem range_nonarchSigmaRowHomInto (eH : H ≃* (PNat → G)) :
    Set.range (nonarchSigmaRowHomInto G eH) =
      {r : Nat → H | ∀ᶠ n : Nat in atTop, eH (r n) 1 = 1} := by
  ext r
  constructor
  · rintro ⟨z, rfl⟩
    have hmem : nonarchSigmaRowHom G z ∈ Set.range (nonarchSigmaRowHom G) := ⟨z, rfl⟩
    rw [range_nonarchSigmaRowHom G] at hmem
    filter_upwards [hmem] with n hn
    simpa [nonarchSigmaRowHomInto] using hn
  · intro hr
    let r' : Nat → PNat → G := fun n ↦ eH (r n)
    have hr' : nonarchSigmaCondition G r' := by
      simpa [nonarchSigmaCondition, r'] using hr
    have hmem : r' ∈ Set.range (nonarchSigmaRowHom G) := by
      rw [range_nonarchSigmaRowHom G]
      exact hr'
    obtain ⟨z, hz⟩ := hmem
    refine ⟨z, ?_⟩
    funext n
    change eH.symm (nonarchSigmaRowHom G z n) = r n
    rw [hz]
    exact eH.symm_apply_apply (r n)
theorem nonarchSigma_polish [Countable G] : PolishSpace (NonarchSigma G) := by
  classical
  letI : Encodable G := Encodable.ofCountable G
  letI : Encodable (Additive G) := Encodable.ofEquiv G Additive.toMul
  letI : Encodable (Nat →₀ Additive G) := inferInstance
  letI : Encodable (NonarchFirstColumn G) :=
    Encodable.ofEquiv (Nat →₀ Additive G) Multiplicative.toAdd
  letI : Countable (NonarchFirstColumn G) := inferInstance
  letI : PolishSpace G := inferInstance
  letI : PolishSpace (NonarchFirstColumn G) := inferInstance
  letI : PolishSpace ({k : PNat // k ≠ 1} → G) := inferInstance
  letI : PolishSpace (NonarchOtherColumns G) := inferInstance
  exact inferInstance

theorem nonarchSigma_cli [Countable G] :
    HasCompatibleCompleteLeftInvariantMetric (NonarchSigma G) := by
  classical
  let K := {k : PNat // k ≠ 1}
  let tG : TopologicalSpace G := inferInstance
  let tFirst : TopologicalSpace (NonarchFirstColumn G) := inferInstance
  let tRow : TopologicalSpace (K → G) := inferInstance
  let tOther : TopologicalSpace (NonarchOtherColumns G) := inferInstance
  let tSigma : TopologicalSpace (NonarchSigma G) := inferInstance
  letI : Encodable K := Encodable.ofCountable K
  letI : @DiscreteTopology G tG := inferInstance
  let mG : MetricSpace G := nonarchDiscreteGroupMetric (A := G)
  letI : MetricSpace G := mG
  letI : TopologicalSpace G := tG
  letI : CompleteSpace G := nonarchDiscreteGroupMetric_complete (A := G)
  letI : IsIsometricSMul G G :=
    ⟨fun c ↦ nonarchDiscreteGroupMetric_mul_left_isometry (A := G) c⟩
  letI : (k : K) → MetricSpace G := fun _ ↦ inferInstance
  letI : (k : K) → CompleteSpace G := fun _ ↦ inferInstance
  letI : (k : K) → IsIsometricSMul G G := fun _ ↦ inferInstance
  let mRow : MetricSpace (K → G) := invariantPiMetric (fun _ : K ↦ G)
  letI : MetricSpace (K → G) := mRow
  letI : TopologicalSpace (K → G) := tRow
  have hGTop : mG.toUniformSpace.toTopologicalSpace = tG :=
    nonarchDiscreteGroupMetric_topology (A := G) tG
  have hRowTop : mRow.toUniformSpace.toTopologicalSpace = tRow := by
    calc
      mRow.toUniformSpace.toTopologicalSpace =
          Pi.topologicalSpace (t₂ := fun _ : K ↦ mG.toUniformSpace.toTopologicalSpace) := by
        change (invariantPiMetric (fun _ : K ↦ G)).toUniformSpace.toTopologicalSpace = _
        rw [invariantPiMetric_uniformity]
        rfl
      _ = Pi.topologicalSpace (t₂ := fun _ : K ↦ tG) :=
        congrArg (fun t : TopologicalSpace G => Pi.topologicalSpace (t₂ := fun _ : K ↦ t)) hGTop
      _ = tRow := rfl
  have hRowComplete : @CompleteSpace (K → G) mRow.toUniformSpace :=
    invariantPiMetric_complete (fun _ : K ↦ G)
  letI : CompleteSpace (K → G) := hRowComplete
  have hRowLeft : IsIsometricSMul (K → G) (K → G) := by
    refine ⟨fun c ↦ ?_⟩
    exact invariantPiMetric_mul_left_isometry (fun _ : K ↦ G) c
  letI : IsIsometricSMul (K → G) (K → G) := hRowLeft
  let mOther : MetricSpace (Nat → K → G) :=
    invariantPiMetric (fun _ : Nat ↦ K → G)
  letI : MetricSpace (NonarchOtherColumns G) := mOther
  letI : TopologicalSpace (NonarchOtherColumns G) := tOther
  have hOtherTop : mOther.toUniformSpace.toTopologicalSpace = tOther := by
    calc
      mOther.toUniformSpace.toTopologicalSpace =
          Pi.topologicalSpace (t₂ := fun _ : Nat ↦ mRow.toUniformSpace.toTopologicalSpace) := by
        change (invariantPiMetric (fun _ : Nat ↦ K → G)).toUniformSpace.toTopologicalSpace = _
        rw [invariantPiMetric_uniformity]
        rfl
      _ = Pi.topologicalSpace (t₂ := fun _ : Nat ↦ tRow) :=
        congrArg (fun t : TopologicalSpace (K → G) => Pi.topologicalSpace (t₂ := fun _ : Nat ↦ t)) hRowTop
      _ = tOther := rfl
  have hOtherComplete : @CompleteSpace (Nat → K → G) mOther.toUniformSpace :=
    invariantPiMetric_complete (fun _ : Nat ↦ K → G)
  letI : CompleteSpace (NonarchOtherColumns G) := hOtherComplete
  have hOtherLeft : IsIsometricSMul (NonarchOtherColumns G) (NonarchOtherColumns G) := by
    refine ⟨fun c ↦ ?_⟩
    exact invariantPiMetric_mul_left_isometry (fun _ : Nat ↦ K → G) c
  letI : IsIsometricSMul (NonarchOtherColumns G) (NonarchOtherColumns G) := hOtherLeft
  let mFirst : MetricSpace (NonarchFirstColumn G) :=
    nonarchDiscreteGroupMetric (A := NonarchFirstColumn G)
  letI : MetricSpace (NonarchFirstColumn G) := mFirst
  letI : TopologicalSpace (NonarchFirstColumn G) := tFirst
  have hFirstTop : mFirst.toUniformSpace.toTopologicalSpace = tFirst :=
    nonarchDiscreteGroupMetric_topology (A := NonarchFirstColumn G) tFirst
  letI : CompleteSpace (NonarchFirstColumn G) :=
    nonarchDiscreteGroupMetric_complete (A := NonarchFirstColumn G)
  letI : IsIsometricSMul (NonarchFirstColumn G) (NonarchFirstColumn G) :=
    ⟨fun c ↦ nonarchDiscreteGroupMetric_mul_left_isometry
      (A := NonarchFirstColumn G) c⟩
  let mSigma : MetricSpace (NonarchSigma G) := inferInstance
  letI : TopologicalSpace (NonarchSigma G) := tSigma
  refine ⟨mSigma, ?_, ?_, ?_⟩
  · change mSigma.toUniformSpace.toTopologicalSpace = tSigma
    rw [toTopologicalSpace_prod, hFirstTop, hOtherTop]
  · change @CompleteSpace (NonarchSigma G) mSigma.toUniformSpace
    infer_instance
  · intro c
    letI : MetricSpace (NonarchSigma G) := mSigma
    have hfirst : IsIsometricSMul (NonarchFirstColumn G) (NonarchFirstColumn G) :=
      ⟨fun d ↦ nonarchDiscreteGroupMetric_mul_left_isometry
        (A := NonarchFirstColumn G) d⟩
    letI : IsIsometricSMul (NonarchFirstColumn G) (NonarchFirstColumn G) := hfirst
    exact isometry_smul (NonarchSigma G) c

theorem nonarchSigma_nonarch [Countable G] : NonarchimedeanGroup (NonarchSigma G) := by
  classical
  let K := {k : PNat // k ≠ 1}
  letI : NonarchimedeanGroup G := nonarchimedean_of_discrete
  letI : NonarchimedeanGroup (NonarchFirstColumn G) := nonarchimedean_of_discrete
  letI : NonarchimedeanGroup (K → G) := nonarchimedean_pi
  letI : NonarchimedeanGroup (Nat → K → G) := nonarchimedean_pi
  exact inferInstance

end SigmaTopology

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups

/-! ### A root-row homomorphism on the literal projective-before group -/

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

variable (s : CofinalSystem) {H : Type*} [NormedCommGroup H]
  {α : CountableOrdinal} (hα : α.val ≠ 0)

abbrev NonarchBefore (H : Type*) [NormedCommGroup H] (α : CountableOrdinal) :=
  s.beforeProjectiveGroup (G := H) (α := α) (γ := α)

/-- The n-th child node of the distinguished root, at a strictly lower rank. -/
def nonarchRootChild (n : Nat) : s.Node α :=
  s.child (s.root α) hα n

theorem nonarchRootChild_level (n : Nat) :
    s.level (nonarchRootChild s hα n) = s.childLevel α n := by
  exact s.level_child (s.root α) hα n

theorem nonarchBefore_memStage (hα : α.val ≠ 0) (x : NonarchBefore s H α) (n : Nat) :
    s.beforeProjection x ∈ s.stageCarrier (s.childLevel α n).val := by
  let δ : LowerRank α := ⟨(s.childLevel α n).val, s.childLevel_lt α hα n⟩
  have hx := s.leafProjection_mem_stage (x.val.2 δ)
  rw [x.property δ] at hx
  exact hx

theorem nonarchRootRow_eq_modelValue (x : NonarchBefore s H α) (n : Nat) :
    s.rootRow (s.beforeProjection x) hα n =
      s.modelValue (x.val.2 ⟨(s.childLevel α n).val,
        s.childLevel_lt α hα n⟩).val (nonarchRootChild s hα n)
    (le_of_eq (congrArg (fun o : CountableOrdinal => o.val)
      (nonarchRootChild_level s hα n))) := by
  let δ : LowerRank α := ⟨(s.childLevel α n).val, s.childLevel_lt α hα n⟩
  have heq := s.modelValue_eq_nodeValue (x.val.2 δ).val (x.val.2 δ).property
    (nonarchRootChild s hα n)
    (le_of_eq (congrArg (fun o : CountableOrdinal => o.val)
      (nonarchRootChild_level s hα n)))
  calc
    s.rootRow (s.beforeProjection x) hα n =
        s.nodeValue (s.beforeProjection x) (nonarchRootChild s hα n) := rfl
    _ = s.nodeValue (s.leafProjection (x.val.2 δ))
        (nonarchRootChild s hα n) := by
      change s.nodeValue x.val.1 (nonarchRootChild s hα n) = _
      rw [← x.property δ]
    _ = s.modelValue (x.val.2 δ).val (nonarchRootChild s hα n)
        (le_of_eq (congrArg (fun o : CountableOrdinal => o.val)
          (nonarchRootChild_level s hα n))) :=
      heq.symm

/-- The root sequence is evaluated on the common leaf assignment in F_<alpha; there
is no assumption that it converges or belongs to c(H). -/
noncomputable def nonarchRootRowHom : NonarchBefore s H α →* (Nat → H) where
  toFun x := s.rootRow (s.beforeProjection x) hα
  map_one' := by
    funext n
    change s.nodeValue (1 : s.Ambient α H) (s.nonarchRootChild hα n) = 1
    exact s.nodeValue_one (s.nonarchRootChild hα n)
  map_mul' x y := by
    funext n
    change s.nodeValue (s.beforeProjection (x * y)) (s.nonarchRootChild hα n) =
      s.nodeValue (s.beforeProjection x) (s.nonarchRootChild hα n) *
        s.nodeValue (s.beforeProjection y) (s.nonarchRootChild hα n)
    rw [map_mul]
    exact s.nodeValue_mul_of_mem_stage (s.beforeProjection x) (s.beforeProjection y)
      (s.nonarchBefore_memStage hα x n) (s.nonarchBefore_memStage hα y n)
      (s.nonarchRootChild hα n)
      (le_of_eq (congrArg (fun o : CountableOrdinal => o.val)
        (s.nonarchRootChild_level hα n)))

/-- Continuity is obtained coordinatewise from the stored strict-stage row model at
the child level, using continuous_modelValue and BeforeCompatible. -/
theorem nonarchRootRowHom_continuous :
    Continuous (nonarchRootRowHom (H := H) s hα) := by
  apply continuous_pi
  intro n
  let δ : LowerRank α := ⟨(s.childLevel α n).val, s.childLevel_lt α hα n⟩
  have hu : (s.level (s.nonarchRootChild hα n)).val ≤ δ.val :=
    le_of_eq (congrArg (fun o : CountableOrdinal => o.val)
      (s.nonarchRootChild_level hα n))
  letI : TopologicalSpace
      (s.compatibleSubgroup (G := H) (α := α) (γ := δ.val)) := inferInstance
  have hcoord : Continuous
      (fun x : NonarchBefore s H α ↦ (x.val.2 δ).val) :=
    continuous_subtype_val.comp
      ((continuous_apply δ).comp (continuous_snd.comp continuous_subtype_val))
  have hc := (s.continuous_modelValue (s.nonarchRootChild hα n) hu).comp hcoord
  convert hc using 1
  funext x
  exact s.nonarchRootRow_eq_modelValue hα x n

theorem nonarchBefore_polish [CompleteSpace H] [SecondCountableTopology H] :
    PolishSpace (NonarchBefore s H α) := by
  infer_instance

theorem nonarchBefore_cli [CompleteSpace H] :
    HasCompatibleCompleteLeftInvariantMetric (NonarchBefore s H α) := by
  refine ⟨s.beforeCompatibleInvariantMetric (G := H) (α := α) (γ := α), ?_, ?_, ?_⟩
  · rw [s.beforeCompatibleInvariantMetric_uniformity]
    rfl
  · exact s.beforeCompatibleInvariantMetric_complete
  · exact s.beforeCompatibleInvariantMetric_mul_left_isometry

theorem nonarchBefore_nonarch
    (hH : NonarchimedeanGroup H)
    (hStages : ∀ δ : LowerRank α,
      NonarchimedeanGroup
        (s.compatibleSubgroup (G := H) (α := α) (γ := δ.val))) :
    NonarchimedeanGroup (NonarchBefore s H α) := by
  letI : NonarchimedeanGroup H := hH
  letI : NonarchimedeanGroup (s.Ambient α H) :=
    Papers.ComplexityPolishSubgroups20261115.nonarchimedean_pi
  letI : (δ : LowerRank α) →
      NonarchimedeanGroup (s.compatibleSubgroup (G := H) (α := α) (γ := δ.val)) := hStages
  letI : NonarchimedeanGroup
      ((δ : LowerRank α) →
        s.compatibleSubgroup (G := H) (α := α) (γ := δ.val)) :=
    Papers.ComplexityPolishSubgroups20261115.nonarchimedean_pi
  letI : NonarchimedeanGroup (s.BeforeModel (G := H) α α) := inferInstance
  exact Papers.ComplexityPolishSubgroups20261115.nonarchimedean_subgroup
    (s.beforeProjectiveGroup (G := H) (α := α) (γ := α))

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

/-! ### Closed graph, range, and transported intrinsic subgroup -/

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Papers.ComplexityPolishSubgroups20261115
open Papers.ComplexityPolishSubgroups20261115.SequenceGroups
open Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [Countable G]
variable {H : Type*} [NormedCommGroup H] [CompleteSpace H] [SecondCountableTopology H]
variable (s : Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem)
  {α : CountableOrdinal} (hα : α.val ≠ 0)
variable (eH : H ≃* (PNat → G)) (heH : Continuous eH)
  (heHsymm : Continuous eH.symm)

local instance firstColumnTopology : TopologicalSpace (NonarchFirstColumn G) := ⊥
local instance firstColumnDiscrete : DiscreteTopology (NonarchFirstColumn G) :=
  discreteTopology_bot _

abbrev Before (H : Type*) [NormedCommGroup H] (α : CountableOrdinal) :=
  s.beforeProjectiveGroup (G := H) (α := α) (γ := α)
/-- Closed equalizer in F_<alpha x sigma(H). -/
def graphSubgroup : Subgroup (Before s H α × NonarchSigma G) where
  carrier := {p | nonarchRootRowHom (H := H) s hα p.1 =
    nonarchSigmaRowHomInto G eH p.2}
  one_mem' := by
    change nonarchRootRowHom (H := H) s hα 1 = nonarchSigmaRowHomInto G eH 1
    simp only [map_one]
  mul_mem' := by
    intro x y hx hy
    change nonarchRootRowHom (H := H) s hα (x.1 * y.1) =
      nonarchSigmaRowHomInto G eH (x.2 * y.2)
    rw [map_mul, map_mul, hx, hy]
  inv_mem' := by
    intro x hx
    change nonarchRootRowHom (H := H) s hα x.1⁻¹ =
      nonarchSigmaRowHomInto G eH x.2⁻¹
    rw [map_inv, map_inv, hx]

theorem graph_isClosed
    (hSigmaContinuous : Continuous (nonarchSigmaRowHomInto G eH)) :
    IsClosed (graphSubgroup s hα eH : Set (Before s H α × NonarchSigma G)) := by
  change IsClosed {p : Before s H α × NonarchSigma G |
    nonarchRootRowHom (H := H) s hα p.1 = nonarchSigmaRowHomInto G eH p.2}
  have hleft : Continuous
      (fun p : Before s H α × NonarchSigma G ↦
        nonarchRootRowHom (H := H) s hα p.1) := by
    exact (@nonarchRootRowHom_continuous s H inferInstance α hα).comp continuous_fst
  have hright : Continuous
      (fun p : Before s H α × NonarchSigma G ↦ nonarchSigmaRowHomInto G eH p.2) :=
    hSigmaContinuous.comp continuous_snd
  exact isClosed_eq hleft hright

theorem graph_polish
    (hSigmaContinuous : Continuous (nonarchSigmaRowHomInto G eH)) :
    PolishSpace (graphSubgroup s hα eH) := by
  letI : PolishSpace (NonarchSigma G) := nonarchSigma_polish G
  exact (graph_isClosed s hα eH hSigmaContinuous).polishSpace

theorem graph_cli
    (hSigmaContinuous : Continuous (nonarchSigmaRowHomInto G eH))
    (hBeforeCLI : HasCompatibleCompleteLeftInvariantMetric (Before s H α))
    (hSigmaCLI : HasCompatibleCompleteLeftInvariantMetric (NonarchSigma G)) :
    HasCompatibleCompleteLeftInvariantMetric (graphSubgroup s hα eH) := by
  let A := Before s H α
  let B := NonarchSigma G
  let tA : TopologicalSpace A := inferInstance
  let tB : TopologicalSpace B := inferInstance
  let tProd : TopologicalSpace (A × B) := inferInstance
  let tGraph : TopologicalSpace (graphSubgroup s hα eH) := inferInstance
  rcases hBeforeCLI with ⟨mA, hATop, hAComplete, hALeft⟩
  rcases hSigmaCLI with ⟨mB, hBTop, hBComplete, hBLeft⟩
  letI : MetricSpace A := mA
  letI : UniformSpace A := mA.toUniformSpace
  letI : TopologicalSpace A := tA
  letI : MetricSpace B := mB
  letI : UniformSpace B := mB.toUniformSpace
  letI : TopologicalSpace B := tB
  letI : CompleteSpace A := hAComplete
  letI : CompleteSpace B := hBComplete
  have hAIsometry : ∀ c : A, Isometry (fun x : A ↦ c * x) := hALeft
  have hBIsometry : ∀ c : B, Isometry (fun x : B ↦ c * x) := hBLeft
  let mProd : MetricSpace (A × B) := inferInstance
  letI : MetricSpace (A × B) := mProd
  letI : TopologicalSpace (A × B) := tProd
  have hProdTop : mProd.toUniformSpace.toTopologicalSpace = tProd := by
    rw [toTopologicalSpace_prod, hATop, hBTop]
  have hProdIsometry : ∀ c : A × B, Isometry (fun x : A × B ↦ c * x) := by
    intro c
    change Isometry (fun x : A × B ↦ (c.1 * x.1, c.2 * x.2))
    exact (hAIsometry c.1).prodMap (hBIsometry c.2)
  let mGraph : MetricSpace (graphSubgroup s hα eH) :=
    MetricSpace.induced Subtype.val Subtype.val_injective mProd
  letI : MetricSpace (graphSubgroup s hα eH) := mGraph
  letI : TopologicalSpace (graphSubgroup s hα eH) := tGraph
  have hGraphTop : mGraph.toUniformSpace.toTopologicalSpace = tGraph := by
    calc
      mGraph.toUniformSpace.toTopologicalSpace =
          TopologicalSpace.induced Subtype.val mProd.toUniformSpace.toTopologicalSpace := by
        change (UniformSpace.comap Subtype.val mProd.toUniformSpace).toTopologicalSpace = _
        rw [UniformSpace.toTopologicalSpace_comap]
      _ = TopologicalSpace.induced Subtype.val tProd := congrArg _ hProdTop
      _ = tGraph := rfl
  have hGraphComplete :
      @CompleteSpace (graphSubgroup s hα eH) mGraph.toUniformSpace := by
    change @CompleteSpace (graphSubgroup s hα eH)
      (UniformSpace.comap Subtype.val mProd.toUniformSpace)
    have hGraphClosedMetric :
        @IsClosed (A × B) mProd.toUniformSpace.toTopologicalSpace
          (graphSubgroup s hα eH : Set (A × B)) := by
      rw [hProdTop]
      exact graph_isClosed s hα eH hSigmaContinuous
    letI : UniformSpace (A × B) := mProd.toUniformSpace
    letI : TopologicalSpace (A × B) := mProd.toUniformSpace.toTopologicalSpace
    exact hGraphClosedMetric.completeSpace_coe
  have hGraphLeft :
      ∀ c : graphSubgroup s hα eH, Isometry (fun x : graphSubgroup s hα eH ↦ c * x) := by
    intro c
    apply isometry_iff_dist_eq.2
    intro x y
    change dist (c.val * x.val) (c.val * y.val) = dist x.val y.val
    exact (hProdIsometry c.val).dist_eq x.val y.val
  exact ⟨mGraph, hGraphTop, hGraphComplete, hGraphLeft⟩

theorem graph_nonarch
    (hBefore : NonarchimedeanGroup (Before s H α))
    (hSigma : NonarchimedeanGroup (NonarchSigma G)) :
    NonarchimedeanGroup (graphSubgroup s hα eH) := by
  letI : NonarchimedeanGroup (Before s H α) := hBefore
  letI : NonarchimedeanGroup (NonarchSigma G) := hSigma
  letI : NonarchimedeanGroup (Before s H α × NonarchSigma G) := inferInstance
  exact Papers.ComplexityPolishSubgroups20261115.nonarchimedean_subgroup
    (graphSubgroup s hα eH)

noncomputable def graphProjection : graphSubgroup s hα eH →* s.Ambient α H where
  toFun z := s.beforeProjection z.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem graphProjection_continuous :
    Continuous (graphProjection s hα eH) := by
  exact s.continuous_beforeProjection.comp
    (continuous_fst.comp continuous_subtype_val)

theorem graphProjection_injective
    (hSigmaInj : Function.Injective (nonarchSigmaRowHomInto G eH)) :
    Function.Injective (graphProjection s hα eH) := by
  intro x y hxy
  have hfirst : x.val.1 = y.val.1 := by
    apply s.beforeProjection_injective
    change s.beforeProjection x.val.1 = s.beforeProjection y.val.1 at hxy
    exact hxy
  apply Subtype.ext
  apply Prod.ext
  · exact hfirst
  · apply hSigmaInj
    calc
      nonarchSigmaRowHomInto G eH x.val.2 =
          nonarchRootRowHom (H := H) s hα x.val.1 := x.property.symm
      _ = nonarchRootRowHom (H := H) s hα y.val.1 := by rw [hfirst]
      _ = nonarchSigmaRowHomInto G eH y.val.2 := y.property

theorem graphProjection_range :
    Set.range (graphProjection s hα eH) =
      {x : s.Ambient α H | x ∈ s.beforeCarrier α.val ∧
        s.rootRow x hα ∈ Set.range (nonarchSigmaRowHomInto G eH)} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    constructor
    · rw [← s.range_beforeProjection (G := H) (α := α) (γ := α)]
      exact ⟨z.val.1, rfl⟩
    · change s.rootRow (s.beforeProjection z.val.1) hα ∈ _
      refine ⟨z.val.2, ?_⟩
      have hz := z.property
      change nonarchRootRowHom (H := H) s hα z.val.1 =
        nonarchSigmaRowHomInto G eH z.val.2 at hz
      exact hz.symm
  · rintro ⟨hx, hroot⟩
    have hxrange : x ∈ Set.range (s.beforeProjection (G := H) (α := α) (γ := α)) := by
      rw [s.range_beforeProjection (G := H) (α := α) (γ := α)]
      exact hx
    obtain ⟨b, hb⟩ := hxrange
    obtain ⟨w, hw⟩ := hroot
    refine ⟨⟨(b, w), ?_⟩, ?_⟩
    · change nonarchRootRowHom (H := H) s hα b = nonarchSigmaRowHomInto G eH w
      change s.rootRow (s.beforeProjection b) hα = nonarchSigmaRowHomInto G eH w
      rw [hb]
      exact hw.symm
    · change s.beforeProjection b = x
      exact hb

/-- The new nonconvergent-root Z_alpha subgroup, with exactly the closed graph
topology from the manuscript. The target range is transported from the graph. -/
noncomputable def nonarchStage :
    PolishSubgroup (s.Ambient α H) := by
  have hSigmaContinuous := nonarchSigmaRowHomInto_continuous G eH heHsymm
  letI : PolishSpace (graphSubgroup s hα eH) :=
    graph_polish s hα eH hSigmaContinuous
  exact PolishSubgroup.ofContinuousInjectiveHom
    (graphProjection s hα eH)
    (graphProjection_continuous s hα eH)
    (graphProjection_injective s hα eH
      (nonarchSigmaRowHomInto_injective G eH (nonarchSigmaRowHom_injective G)))

theorem nonarchStage_cli
    (hBeforeCLI : HasCompatibleCompleteLeftInvariantMetric (Before s H α))
    (hSigmaCLI : HasCompatibleCompleteLeftInvariantMetric (NonarchSigma G)) :
    @HasCompatibleCompleteLeftInvariantMetric (nonarchStage s hα eH heHsymm).subgroup
      inferInstance (nonarchStage s hα eH heHsymm).topology := by
  have hSigmaContinuous := nonarchSigmaRowHomInto_continuous G eH heHsymm
  letI : PolishSpace (graphSubgroup s hα eH) :=
    graph_polish s hα eH hSigmaContinuous
  exact PolishSubgroup.ofContinuousInjectiveHom_hasCompatibleCompleteLeftInvariantMetric
    (graphProjection s hα eH)
    (graphProjection_continuous s hα eH)
    (graphProjection_injective s hα eH
      (nonarchSigmaRowHomInto_injective G eH (nonarchSigmaRowHom_injective G)))
    (graph_cli s hα eH hSigmaContinuous hBeforeCLI hSigmaCLI)

theorem nonarchStage_nonarch
    (hBefore : NonarchimedeanGroup (Before s H α))
    (hSigma : NonarchimedeanGroup (NonarchSigma G)) :
    @NonarchimedeanGroup (nonarchStage s hα eH heHsymm).subgroup inferInstance
      (nonarchStage s hα eH heHsymm).topology := by
  let Z := graphSubgroup s hα eH
  let f := graphProjection s hα eH
  have hf : Function.Injective f := graphProjection_injective s hα eH
    (nonarchSigmaRowHomInto_injective G eH (nonarchSigmaRowHom_injective G))
  let e : Z ≃* f.range := MonoidHom.ofInjective hf
  letI : NonarchimedeanGroup Z := graph_nonarch s hα eH hBefore hSigma
  letI : TopologicalSpace f.range := TopologicalSpace.induced e.symm inferInstance
  change @NonarchimedeanGroup f.range inferInstance inferInstance
  exact Papers.ComplexityPolishSubgroups20261115.nonarchimedean_of_isInducing
    e.symm.toMonoidHom (IsInducing.induced e.symm)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

/-! ### Source recursion bridge (existing generic sequence equations) -/

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Papers.ComplexityPolishSubgroups20261115
open Papers.ComplexityPolishSubgroups20261115.SequenceGroups
open Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

variable (s : Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem)
  {G : Type*} [Group G] [TopologicalSpace G]
  {α : CountableOrdinal}

/-- Existing carrier equations encode the paper's ordinal recursion exactly: the
strict carrier is the intersection of all previous stages, while a stage adds only
the convergence conditions at nodes of that exact rank. -/
theorem source_before_is_all_lower_stages (x : s.Ambient α G) (γ : CountableOrdinal) :
    x ∈ s.beforeCarrier γ.val ↔ ∀ δ < γ.val, x ∈ s.stageCarrier δ :=
  s.mem_beforeCarrier_iff x γ.val

theorem source_stage_is_before_and_exact_rank (x : s.Ambient α G)
    (γ : CountableOrdinal) :
    x ∈ s.stageCarrier γ.val ↔
      x ∈ s.beforeCarrier γ.val ∧
        ∀ u : s.Node α, ∀ hu : (s.level u).val ≠ 0,
          (s.level u).val = γ.val → s.RowConverges x u hu :=
  s.mem_stageCarrier_iff x γ.val

theorem source_zero_stage : s.stageCarrier (G := G) (α := α) 0 = Set.univ :=
  s.stageCarrier_zero

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

/-! ### Exact base-power specialization -/

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Papers.ComplexityPolishSubgroups20261115.SequenceGroups

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [Countable G] [Nontrivial G]

/-- The manuscript base group H = G^N, with N represented by positive naturals.
The first coordinate is therefore exactly `1`, with no index shift. -/
abbrev ManuscriptSequenceGroup (G : Type*) := PNat → G

/-- The identity coordinate equivalence used by the graph construction. This explicit
name records that the distinguished coordinate `1` is fixed. -/
def manuscriptSequenceCoordinateEquiv :
    ManuscriptSequenceGroup G ≃* (PNat → G) := MulEquiv.refl _

@[simp] theorem manuscriptSequenceCoordinateEquiv_apply
    (x : ManuscriptSequenceGroup G) (k : PNat) :
    manuscriptSequenceCoordinateEquiv (G := G) x k = x k := rfl

@[simp] theorem manuscriptSequenceCoordinateEquiv_first
    (x : ManuscriptSequenceGroup G) :
    manuscriptSequenceCoordinateEquiv (G := G) x 1 = x 1 := rfl

/-- A nonidentity row has a first nonidentity coordinate, because the index set is
well-ordered. -/
theorem manuscriptFirstSupport_exists (x : ManuscriptSequenceGroup G) (hx : x ≠ 1) :
    ∃ n : Nat, x (Nat.succPNat n) ≠ 1 := by
  classical
  by_contra h
  apply hx
  funext k
  have hk : x (Nat.succPNat k.natPred) = 1 := by
    by_contra hk
    exact h ⟨k.natPred, hk⟩
  simpa using hk

/-- The Nat predecessor of the least positive coordinate where a row differs from one. -/
noncomputable def manuscriptFirstSupportNat (x : ManuscriptSequenceGroup G)
    (hx : x ≠ 1) : Nat := by
  classical
  exact Nat.find (manuscriptFirstSupport_exists x hx)

theorem manuscriptFirstSupportNat_spec (x : ManuscriptSequenceGroup G) (hx : x ≠ 1) :
    x (Nat.succPNat (manuscriptFirstSupportNat x hx)) ≠ 1 :=
  by classical exact Nat.find_spec (manuscriptFirstSupport_exists x hx)

theorem manuscriptFirstSupportNat_min (x : ManuscriptSequenceGroup G) (hx : x ≠ 1)
    {n : Nat} (hn : x (Nat.succPNat n) ≠ 1) : manuscriptFirstSupportNat x hx ≤ n :=
  by classical exact Nat.find_min' (manuscriptFirstSupport_exists x hx) hn


/-- The exact ultralength formula in the manuscript, expressed using Nat.find after
identifying `n : Nat` with the manuscript coordinate `n+1 : PNat`. -/
noncomputable def manuscriptUltralength (x : ManuscriptSequenceGroup G) : ℝ :=
  by
    classical
    exact if hx : x = 1 then 0 else
      Real.exp (-((manuscriptFirstSupportNat x hx + 1 : Nat) : ℝ))

@[simp] theorem manuscriptUltralength_one :
    manuscriptUltralength (G := G) (1 : ManuscriptSequenceGroup G) = 0 := by
  classical
  simp [manuscriptUltralength]

theorem manuscriptUltralength_eq_exp (x : ManuscriptSequenceGroup G) (hx : x ≠ 1) :
    manuscriptUltralength x =
      Real.exp (-((manuscriptFirstSupportNat x hx + 1 : Nat) : ℝ)) := by
  classical
  simp [manuscriptUltralength, hx]


/-- The source's left-invariant distance associated to its exact ultralength. -/
noncomputable def manuscriptUltradistance (x y : ManuscriptSequenceGroup G) : ℝ :=
  manuscriptUltralength (x⁻¹ * y)

/-- Agreement on the first `n+1` manuscript coordinates (1 through n+1). -/
def manuscriptPrefixAgreement (x y : ManuscriptSequenceGroup G) (n : Nat) : Prop :=
  ∀ j ≤ n, x (Nat.succPNat j) = y (Nat.succPNat j)

theorem manuscriptInvMul_eq_one_iff (a b : G) : a⁻¹ * b = 1 ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg (fun z : G => a * z) h
    have hba : b = a := by simpa using h'
    exact hba.symm
  · rintro rfl
    simp

theorem manuscriptMulDifference_eq_one_iff (x y : ManuscriptSequenceGroup G) :
    x⁻¹ * y = 1 ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg (fun z : ManuscriptSequenceGroup G => x * z) h
    have hyx : y = x := by simpa using h'
    exact hyx.symm
  · rintro rfl
    simp

/-- At the exponential radius exp(-(n+1)), an ultralength ball is exactly a
finite-coordinate cylinder. This is the topology bridge from the displayed source
length to the product topology; the positive-coordinate convention is respected. -/
theorem manuscriptUltradistance_ball_iff_prefix
    (x y : ManuscriptSequenceGroup G) (n : Nat) :
    manuscriptUltradistance x y < Real.exp (-((n + 1 : Nat) : ℝ)) ↔
      manuscriptPrefixAgreement x y n := by
  classical
  by_cases hxy : x = y
  · subst y
    simp [manuscriptUltradistance, manuscriptUltralength, manuscriptPrefixAgreement]
      <;> positivity
  · have hz : x⁻¹ * y ≠ 1 := fun h => hxy ((manuscriptMulDifference_eq_one_iff x y).mp h)
    have hdist : manuscriptUltradistance x y =
        Real.exp (-((manuscriptFirstSupportNat (x⁻¹ * y) hz + 1 : Nat) : ℝ)) := by
      exact manuscriptUltralength_eq_exp _ hz
    rw [hdist]
    constructor
    · intro h
      have hmn : n < manuscriptFirstSupportNat (x⁻¹ * y) hz := by
        by_contra hnot
        have hle := Nat.le_of_not_gt hnot
        have hnat : manuscriptFirstSupportNat (x⁻¹ * y) hz + 1 ≤ n + 1 :=
          Nat.add_le_add_right hle 1
        have hreal : ((manuscriptFirstSupportNat (x⁻¹ * y) hz + 1 : Nat) : ℝ) ≤
            ((n + 1 : Nat) : ℝ) := by exact_mod_cast hnat
        have hweights : Real.exp (-((n + 1 : Nat) : ℝ)) ≤
            Real.exp (-((manuscriptFirstSupportNat (x⁻¹ * y) hz + 1 : Nat) : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      intro j hj
      by_contra hne
      have hne' : (x⁻¹ * y) (Nat.succPNat j) ≠ 1 := by
        change ((x (Nat.succPNat j))⁻¹ * y (Nat.succPNat j)) ≠ 1
        exact mt (manuscriptInvMul_eq_one_iff _ _).mp hne
      have hmin := manuscriptFirstSupportNat_min (x⁻¹ * y) hz hne'
      have hnot : ¬ manuscriptFirstSupportNat (x⁻¹ * y) hz ≤ n :=
        Nat.not_le_of_gt hmn
      exact hnot (hmin.trans hj)
    · intro hprefix
      have hmn : n < manuscriptFirstSupportNat (x⁻¹ * y) hz := by
        by_contra hnot
        have hle : manuscriptFirstSupportNat (x⁻¹ * y) hz ≤ n := Nat.le_of_not_gt hnot
        have hspec := manuscriptFirstSupportNat_spec (x⁻¹ * y) hz
        have hcoord := hprefix (manuscriptFirstSupportNat (x⁻¹ * y) hz) hle
        have hidentity : (x⁻¹ * y) (Nat.succPNat (manuscriptFirstSupportNat (x⁻¹ * y) hz)) = 1 := by
          change (x (Nat.succPNat (manuscriptFirstSupportNat (x⁻¹ * y) hz)))⁻¹ *
            y (Nat.succPNat (manuscriptFirstSupportNat (x⁻¹ * y) hz)) = 1
          exact (manuscriptInvMul_eq_one_iff _ _).2 hcoord
        exact hspec hidentity
      apply Real.exp_lt_exp.mpr
      have hnat : n + 1 < manuscriptFirstSupportNat (x⁻¹ * y) hz + 1 :=
        Nat.add_lt_add_right hmn 1
      have hreal : ((n + 1 : Nat) : ℝ) <
          ((manuscriptFirstSupportNat (x⁻¹ * y) hz + 1 : Nat) : ℝ) := by exact_mod_cast hnat
      linarith

/-- The exponential thresholds tend to zero, so the special-radius balls from the
previous theorem form a neighborhood base. -/
theorem manuscriptExpThresholds_tendsto :
    Tendsto (fun n : Nat => Real.exp (-((n + 1 : Nat) : ℝ))) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : Nat => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  convert Real.tendsto_exp_neg_atTop_nhds_zero.comp hn using 1 <;>
    ext n <;> simp [Nat.cast_add]

theorem manuscriptUltralength_pos (x : ManuscriptSequenceGroup G) (hx : x ≠ 1) :
    0 < manuscriptUltralength x := by
  rw [manuscriptUltralength_eq_exp x hx]
  exact Real.exp_pos _

/-- Initial-coordinate cylinders are open in the product topology on `G^N`. -/
theorem manuscriptPrefixCylinder_isOpen (x : ManuscriptSequenceGroup G) (n : Nat) :
    IsOpen {y : ManuscriptSequenceGroup G | manuscriptPrefixAgreement x y n} := by
  classical
  rw [isOpen_pi_iff]
  intro z hz
  change manuscriptPrefixAgreement x z n at hz
  let I : Finset PNat := Finset.image Nat.succPNat (Finset.range (n + 1))
  let u : PNat → Set G := fun k => if k ∈ I then {z k} else univ
  refine ⟨I, u, ?_, ?_⟩
  · intro k hk
    constructor
    · exact isOpen_discrete _
    · simp [u, hk]
  · intro y hy
    change manuscriptPrefixAgreement x y n
    intro j hj
    have hjI : Nat.succPNat j ∈ I :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
    have hyz : y (Nat.succPNat j) = z (Nat.succPNat j) := by
      have hmem : y (Nat.succPNat j) ∈ u (Nat.succPNat j) :=
        (Set.mem_pi.mp hy) _ hjI
      simpa [u, hjI] using hmem
    exact (hz j hj).trans hyz.symm

/-- Every product-open neighborhood contains an initial-coordinate cylinder. A finite
set of constrained positive coordinates is bounded by its largest predecessor. -/
theorem manuscriptOpen_contains_prefix (s : Set (ManuscriptSequenceGroup G))
    (hs : IsOpen s) (x : ManuscriptSequenceGroup G) (hx : x ∈ s) :
    ∃ n : Nat, {y : ManuscriptSequenceGroup G | manuscriptPrefixAgreement x y n} ⊆ s := by
  classical
  obtain ⟨I, u, hu, hus⟩ := (isOpen_pi_iff.mp hs) x hx
  let n : Nat := I.sup fun k : PNat => k.natPred
  refine ⟨n, ?_⟩
  intro y hy
  apply hus
  apply Set.mem_pi.mpr
  intro k hk
  have hbound : k.natPred ≤ n := by
    exact Finset.le_sup hk
  have hprefix := hy k.natPred hbound
  have hEq : y k = x k := by
    simpa using hprefix.symm
  rw [hEq]
  exact (hu k hk).2

/-- The source's exact ultralength balls form a neighborhood basis for the product
topology. The preceding ball/cylinder equivalence gives the finite-prefix refinement;
the decay of `exp (-(n+1))` gives cofinality as the radius tends to zero. -/
theorem manuscriptUltradistanceSpecialBalls_hasBasis (x : ManuscriptSequenceGroup G) :
    (𝓝 x).HasBasis (fun _ : Nat => True)
      (fun n => {y : ManuscriptSequenceGroup G |
        manuscriptUltradistance x y < Real.exp (-((n + 1 : Nat) : ℝ))}) := by
  refine ⟨fun s => ?_⟩
  constructor
  · intro hs
    obtain ⟨u, hus, hu, hxu⟩ := mem_nhds_iff.mp hs
    obtain ⟨n, hn⟩ := manuscriptOpen_contains_prefix u hu x hxu
    refine ⟨n, trivial, ?_⟩
    intro y hy
    exact hus (hn ((manuscriptUltradistance_ball_iff_prefix x y n).1 hy))
  · rintro ⟨n, _, hsub⟩
    have hp : {y : ManuscriptSequenceGroup G | manuscriptPrefixAgreement x y n} ∈ 𝓝 x :=
      (manuscriptPrefixCylinder_isOpen x n).mem_nhds (by
        change manuscriptPrefixAgreement x x n
        intro j hj
        rfl)
    have hball : {y : ManuscriptSequenceGroup G |
        manuscriptUltradistance x y < Real.exp (-((n + 1 : Nat) : ℝ))} ∈ 𝓝 x :=
      Filter.mem_of_superset hp (by
        intro y hy
        exact (manuscriptUltradistance_ball_iff_prefix x y n).2 hy)
    exact Filter.mem_of_superset hball hsub

/-- Every positive-radius ball for the source's exact ultradistance is a neighborhood
in the Pi topology. The exponential thresholds tend to zero, so a special-radius
prefix ball is contained in any prescribed positive-radius ball. -/
theorem manuscriptUltradistanceBall_mem_nhds (x : ManuscriptSequenceGroup G)
    (ε : ℝ) (hε : 0 < ε) :
    {y : ManuscriptSequenceGroup G | manuscriptUltradistance x y < ε} ∈ 𝓝 x := by
  have hEv : ∀ᶠ n : Nat in atTop,
      Real.exp (-((n + 1 : Nat) : ℝ)) < ε :=
    manuscriptExpThresholds_tendsto.eventually (Iio_mem_nhds hε)
  rcases eventually_atTop.1 hEv with ⟨n, hn⟩
  have hrad : Real.exp (-((n + 1 : Nat) : ℝ)) < ε := hn n le_rfl
  have hp : {y : ManuscriptSequenceGroup G | manuscriptPrefixAgreement x y n} ∈ 𝓝 x :=
    (manuscriptPrefixCylinder_isOpen x n).mem_nhds (by
      change manuscriptPrefixAgreement x x n
      intro j hj
      rfl)
  apply Filter.mem_of_superset hp
  intro y hy
  have hball := (manuscriptUltradistance_ball_iff_prefix x y n).2 hy
  exact hball.trans hrad

/-- The neighborhoods of the manuscript's exact ultradistance (with all positive
radii) have the product topology. This identifies the source-length topology with
the installed Pi topology, rather than merely comparing selected balls. -/
theorem manuscriptUltradistanceBalls_hasBasis (x : ManuscriptSequenceGroup G) :
    (𝓝 x).HasBasis (fun ε : ℝ => 0 < ε)
      (fun ε => {y : ManuscriptSequenceGroup G | manuscriptUltradistance x y < ε}) := by
  refine ⟨fun s => ?_⟩
  constructor
  · intro hs
    obtain ⟨n, _, hsub⟩ := (manuscriptUltradistanceSpecialBalls_hasBasis x).mem_iff.mp hs
    refine ⟨Real.exp (-((n + 1 : Nat) : ℝ)), Real.exp_pos _, ?_⟩
    exact hsub
  · rintro ⟨ε, hε, hsub⟩
    exact Filter.mem_of_superset (manuscriptUltradistanceBall_mem_nhds x ε hε) hsub

/-- A complete product metric for H. Its uniformity is the product uniformity. The
source ultradistance balls have this same topology by
`manuscriptUltradistanceBalls_hasBasis`, and this metric supplies the complete CLI
witness required by the sequence construction. -/
noncomputable def manuscriptSequenceMetric :
    MetricSpace (ManuscriptSequenceGroup G) := by
  letI : MetricSpace G := nonarchDiscreteGroupMetric (A := G)
  letI : Encodable PNat := Encodable.ofCountable PNat
  exact invariantPiMetric (fun _ : PNat => G)

theorem manuscriptSequenceMetric_uniformity :
    (manuscriptSequenceMetric (G := G)).toUniformSpace =
      @Pi.uniformSpace PNat (fun _ : PNat => G)
        (fun _ : PNat => (nonarchDiscreteGroupMetric (A := G)).toUniformSpace) := by
  letI : MetricSpace G := nonarchDiscreteGroupMetric (A := G)
  letI : Encodable PNat := Encodable.ofCountable PNat
  change (invariantPiMetric (fun _ : PNat => G)).toUniformSpace = _
  exact invariantPiMetric_uniformity _

theorem manuscriptSequenceMetric_topology :
    (manuscriptSequenceMetric (G := G)).toUniformSpace.toTopologicalSpace =
      Pi.topologicalSpace := by
  letI : MetricSpace G := nonarchDiscreteGroupMetric (A := G)
  letI : Encodable PNat := Encodable.ofCountable PNat
  let tG : TopologicalSpace G := inferInstance
  have hGTop :
      (nonarchDiscreteGroupMetric (A := G)).toUniformSpace.toTopologicalSpace = tG :=
    nonarchDiscreteGroupMetric_topology (A := G) tG
  calc
    (manuscriptSequenceMetric (G := G)).toUniformSpace.toTopologicalSpace =
        Pi.topologicalSpace
          (t₂ := fun _ : PNat =>
            (nonarchDiscreteGroupMetric (A := G)).toUniformSpace.toTopologicalSpace) := by
      rw [manuscriptSequenceMetric_uniformity (G := G)]
      rfl
    _ = Pi.topologicalSpace (t₂ := fun _ : PNat => tG) := by
      exact congrArg
        (fun t : TopologicalSpace G => Pi.topologicalSpace (t₂ := fun _ : PNat => t)) hGTop
    _ = Pi.topologicalSpace := rfl

theorem manuscriptSequenceMetric_complete :
    @CompleteSpace (ManuscriptSequenceGroup G)
      (manuscriptSequenceMetric (G := G)).toUniformSpace := by
  letI : MetricSpace G := nonarchDiscreteGroupMetric (A := G)
  letI : Encodable PNat := Encodable.ofCountable PNat
  haveI : @CompleteSpace G (nonarchDiscreteGroupMetric (A := G)).toUniformSpace :=
    nonarchDiscreteGroupMetric_complete
  rw [manuscriptSequenceMetric_uniformity (G := G)]
  infer_instance

theorem manuscriptSequenceMetric_left_isometry (c : ManuscriptSequenceGroup G) :
    letI : MetricSpace (ManuscriptSequenceGroup G) := manuscriptSequenceMetric (G := G)
    Isometry (fun x : ManuscriptSequenceGroup G => c * x) := by
  letI : MetricSpace G := nonarchDiscreteGroupMetric (A := G)
  letI : Encodable PNat := Encodable.ofCountable PNat
  letI : MetricSpace (ManuscriptSequenceGroup G) := manuscriptSequenceMetric (G := G)
  haveI : IsIsometricSMul G G :=
    ⟨fun a => nonarchDiscreteGroupMetric_mul_left_isometry a⟩
  exact invariantPiMetric_mul_left_isometry _ c

theorem manuscriptSequenceMetric_secondCountable :
    SecondCountableTopology (ManuscriptSequenceGroup G) := by
  haveI : SecondCountableTopology G :=
    DiscreteTopology.secondCountableTopology_of_countable
  infer_instance

/-- Turn the complete invariant product metric into the normed commutative group
structure used by the checked graph-stage construction. -/
noncomputable def manuscriptSequenceNormedCommGroup :
    NormedCommGroup (ManuscriptSequenceGroup G) := by
  letI : MetricSpace (ManuscriptSequenceGroup G) := manuscriptSequenceMetric (G := G)
  refine
    { toNorm := ⟨fun x => dist (1 : ManuscriptSequenceGroup G) x⟩
      toCommGroup := inferInstance
      toMetricSpace := manuscriptSequenceMetric (G := G)
      dist_eq := ?_ }
  intro x y
  change dist x y = dist (1 : ManuscriptSequenceGroup G) (x⁻¹ * y)
  calc
    dist x y = dist (x⁻¹ * x) (x⁻¹ * y) :=
      ((manuscriptSequenceMetric_left_isometry (G := G) x⁻¹).dist_eq x y).symm
    _ = dist (1 : ManuscriptSequenceGroup G) (x⁻¹ * y) := by simp

theorem manuscriptSequenceHasCLI :
    HasCompatibleCompleteLeftInvariantMetric (ManuscriptSequenceGroup G) := by
  letI : MetricSpace (ManuscriptSequenceGroup G) := manuscriptSequenceMetric (G := G)
  refine ⟨manuscriptSequenceMetric (G := G), ?_, manuscriptSequenceMetric_complete (G := G), ?_⟩
  · exact manuscriptSequenceMetric_topology (G := G)
  · intro c
    exact manuscriptSequenceMetric_left_isometry (G := G) c

local instance manuscriptSequencePiTopology :
    TopologicalSpace (ManuscriptSequenceGroup G) := Pi.topologicalSpace

local instance manuscriptSequencePolishSpace :
    PolishSpace (ManuscriptSequenceGroup G) := by
  letI : MetricSpace G := nonarchDiscreteGroupMetric (A := G)
  letI : Encodable PNat := Encodable.ofCountable PNat
  letI : MetricSpace (ManuscriptSequenceGroup G) := manuscriptSequenceMetric (G := G)
  letI : CompleteSpace (ManuscriptSequenceGroup G) :=
    manuscriptSequenceMetric_complete (G := G)
  letI : SecondCountableTopology (ManuscriptSequenceGroup G) :=
    manuscriptSequenceMetric_secondCountable (G := G)
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace (ManuscriptSequenceGroup G) :=
    ⟨⟨manuscriptSequenceMetric (G := G),
      manuscriptSequenceMetric_topology (G := G),
      manuscriptSequenceMetric_complete (G := G)⟩⟩
  infer_instance

/-- Transfer a Polish subgroup across an equality of ambient topologies. -/
def nonarchStage_transportAmbientTopology
    {A : Type*} [g : Group A] {t u : TopologicalSpace A}
    [gt : @IsTopologicalGroup A t g] [pt : @PolishSpace A t]
    [gu : @IsTopologicalGroup A u g] [pu : @PolishSpace A u]
    (h : t = u) (S : @PolishSubgroup A g t gt pt) :
    @PolishSubgroup A g u gu pu := by
  cases h
  exact S
/-- The checked graph construction specialized to the manuscript's exact H=G^N.
The identity coordinate equivalence fixes the distinguished first coordinate. -/
noncomputable def nonarchStageOnManuscriptPower
    (s : CofinalSystem) {α : CountableOrdinal} (hα : α.val ≠ 0) :
    PolishSubgroup (s.Ambient α (ManuscriptSequenceGroup G)) := by
  letI : MetricSpace G := nonarchDiscreteGroupMetric (A := G)
  letI : Encodable PNat := Encodable.ofCountable PNat
  letI : TopologicalSpace (ManuscriptSequenceGroup G) := Pi.topologicalSpace
  letI : NormedCommGroup (ManuscriptSequenceGroup G) := manuscriptSequenceNormedCommGroup (G := G)
  have hMetricParent :
      (manuscriptSequenceNormedCommGroup (G := G)).toMetricSpace =
        manuscriptSequenceMetric (G := G) := by
    apply MetricSpace.ext
    rfl
  letI : MetricSpace (ManuscriptSequenceGroup G) :=
    (manuscriptSequenceNormedCommGroup (G := G)).toMetricSpace
  letI : UniformSpace (ManuscriptSequenceGroup G) :=
    ((manuscriptSequenceNormedCommGroup (G := G)).toMetricSpace).toUniformSpace
  have hParentUniformity :
      ((manuscriptSequenceNormedCommGroup (G := G)).toMetricSpace).toUniformSpace =
        (manuscriptSequenceMetric (G := G)).toUniformSpace := by
    exact congrArg (fun m : MetricSpace (ManuscriptSequenceGroup G) => m.toUniformSpace)
      hMetricParent
  letI : @CompleteSpace (ManuscriptSequenceGroup G)
      (((manuscriptSequenceNormedCommGroup (G := G)).toMetricSpace).toUniformSpace) :=
    hParentUniformity.symm ▸ manuscriptSequenceMetric_complete (G := G)

  letI : TopologicalSpace (ManuscriptSequenceGroup G) := Pi.topologicalSpace
  letI : SecondCountableTopology G := DiscreteTopology.secondCountableTopology_of_countable
  have hPiSC : @SecondCountableTopology (ManuscriptSequenceGroup G) Pi.topologicalSpace := by
    infer_instance
  have hParentTopology :

      ((manuscriptSequenceNormedCommGroup (G := G)).toMetricSpace).toUniformSpace.toTopologicalSpace =
        Pi.topologicalSpace := by
    calc
      _ = (manuscriptSequenceMetric (G := G)).toUniformSpace.toTopologicalSpace :=
        congrArg (fun u : UniformSpace (ManuscriptSequenceGroup G) => u.toTopologicalSpace)
          hParentUniformity
      _ = Pi.topologicalSpace := manuscriptSequenceMetric_topology (G := G)
  letI : TopologicalSpace (ManuscriptSequenceGroup G) :=
    ((manuscriptSequenceNormedCommGroup (G := G)).toMetricSpace).toUniformSpace.toTopologicalSpace
  letI : IsTopologicalGroup (ManuscriptSequenceGroup G) := SeminormedCommGroup.toIsTopologicalGroup
  letI : @SecondCountableTopology (ManuscriptSequenceGroup G)
      (((manuscriptSequenceNormedCommGroup (G := G)).toMetricSpace).toUniformSpace.toTopologicalSpace) :=
    hParentTopology.symm ▸ hPiSC
  letI : PolishSpace (ManuscriptSequenceGroup G) := inferInstance
  let tMetric : TopologicalSpace (ManuscriptSequenceGroup G) :=
    (manuscriptSequenceMetric (G := G)).toUniformSpace.toTopologicalSpace
  let tPi : TopologicalSpace (ManuscriptSequenceGroup G) := Pi.topologicalSpace
  have hMetricTopology : tMetric = tPi := by
    exact manuscriptSequenceMetric_topology (G := G)
  have hForward :
      @Continuous (ManuscriptSequenceGroup G) (PNat → G) tMetric tPi
        (manuscriptSequenceCoordinateEquiv (G := G)) := by
    change @Continuous (ManuscriptSequenceGroup G) (ManuscriptSequenceGroup G)
      tMetric tPi (id : ManuscriptSequenceGroup G → ManuscriptSequenceGroup G)
    exact continuous_id_of_le (by rw [hMetricTopology])
  have hBackward :
      @Continuous (PNat → G) (ManuscriptSequenceGroup G) tPi tMetric
        (manuscriptSequenceCoordinateEquiv (G := G)).symm := by
    change @Continuous (ManuscriptSequenceGroup G) (ManuscriptSequenceGroup G)
      tPi tMetric (id : ManuscriptSequenceGroup G → ManuscriptSequenceGroup G)
    exact continuous_id_of_le (by rw [← hMetricTopology])
  have hPiTopology : (Pi.topologicalSpace : TopologicalSpace (ManuscriptSequenceGroup G)) = manuscriptSequencePiTopology := rfl
  have hAmbientTopology :
      Pi.topologicalSpace (t₂ := fun _ : s.Leaf α =>
        ((manuscriptSequenceNormedCommGroup (G := G)).toMetricSpace).toUniformSpace.toTopologicalSpace) =
      Pi.topologicalSpace (t₂ := fun _ : s.Leaf α => manuscriptSequencePiTopology) := by
    exact congrArg
      (fun t : TopologicalSpace (ManuscriptSequenceGroup G) =>
        Pi.topologicalSpace (t₂ := fun _ : s.Leaf α => t))
      (hParentTopology.trans hPiTopology)
  let tParentAmbient : TopologicalSpace (s.Ambient α (ManuscriptSequenceGroup G)) :=
    Pi.topologicalSpace (t₂ := fun _ : s.Leaf α =>
      ((manuscriptSequenceNormedCommGroup (G := G)).toMetricSpace).toUniformSpace.toTopologicalSpace)
  let tTargetAmbient : TopologicalSpace (s.Ambient α (ManuscriptSequenceGroup G)) :=
    Pi.topologicalSpace (t₂ := fun _ : s.Leaf α => manuscriptSequencePiTopology)
  have hParentAmbientGroup :
      @IsTopologicalGroup (s.Ambient α (ManuscriptSequenceGroup G))
        tParentAmbient (Pi.group) := by infer_instance
  have hParentAmbientPolish :
      @PolishSpace (s.Ambient α (ManuscriptSequenceGroup G)) tParentAmbient := by infer_instance
  have hStage :=
    nonarchStage s hα (manuscriptSequenceCoordinateEquiv (G := G)) hBackward
  letI : TopologicalSpace (ManuscriptSequenceGroup G) := manuscriptSequencePiTopology
  letI : @SecondCountableTopology (ManuscriptSequenceGroup G) manuscriptSequencePiTopology := hPiSC
  letI : @PolishSpace (ManuscriptSequenceGroup G) manuscriptSequencePiTopology :=
    manuscriptSequencePolishSpace
  letI : IsTopologicalGroup (ManuscriptSequenceGroup G) := Pi.topologicalGroup
  have hTargetAmbientGroup :
      @IsTopologicalGroup (s.Ambient α (ManuscriptSequenceGroup G))
        tTargetAmbient (Pi.group) := by infer_instance
  have hTargetAmbientPolish :
      @PolishSpace (s.Ambient α (ManuscriptSequenceGroup G)) tTargetAmbient := by infer_instance
  exact @nonarchStage_transportAmbientTopology
    (s.Ambient α (ManuscriptSequenceGroup G)) (Pi.group)
    tParentAmbient tTargetAmbient hParentAmbientGroup hParentAmbientPolish
    hTargetAmbientGroup hTargetAmbientPolish hAmbientTopology hStage

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
