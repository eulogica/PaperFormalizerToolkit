module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiLimitExactClassification
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRankFractionalRounding

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Filter Order Set Topology TopologicalSpace FractionalOrdinal CosetComplexity
open scoped Ordinal

section ProjectiveNeighborhood

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- One predecessor already controls any given neighborhood at a limit stage. -/
theorem soleckiStage_limit_mem_nhds (H : PolishSubgroup G) (a : CountableOrdinal)
    (ha : IsSuccLimit a.val) (x : (soleckiStage H a).subgroup)
    (U : Set (soleckiStage H a).subgroup)
    (hU : U ∈ @nhds _ (soleckiStage H a).topology x) :
    ∃ b : {b : CountableOrdinal // b.val < a.val},
      let S := soleckiStage H b.val
      let j : (soleckiStage H a).subgroup →* S.subgroup :=
        PolishSubgroup.inclusion (soleckiStage_antitone H b.val a b.property.le)
      ∃ V : Set S.subgroup, V ∈ @nhds _ S.topology (j x) ∧ j ⁻¹' V ⊆ U := by
  let A := soleckiStage H a
  let I := {b : CountableOrdinal // b.val < a.val}
  let S (b : I) := soleckiStage H b.val
  let j (b : I) : A.subgroup →* (S b).subgroup :=
    PolishSubgroup.inclusion (soleckiStage_antitone H b.val a b.property.le)
  let tp (b : I) : TopologicalSpace A.subgroup := induced (j b) (S b).topology
  have hTop : A.topology = ⨅ b : I, tp b := soleckiStage_limit_topology H a ha
  have ha0 : (0 : Ordinal.{0}) < a.val := bot_lt_iff_ne_bot.mpr ha.ne_bot
  let : Nonempty I := ⟨⟨⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩, ha0⟩⟩
  have hMono {b c : I} (hbc : b ≤ c) : tp c ≤ tp b := by
    let k : (S c).subgroup →* (S b).subgroup :=
      PolishSubgroup.inclusion (soleckiStage_antitone H b.val c.val hbc)
    have hCont : @Continuous _ _ (S c).topology (S b).topology k :=
      PolishSubgroup.continuous_subgroup_inclusion _
    calc
      tp c ≤ induced (j c) (induced k (S b).topology) := induced_mono hCont.le_induced
      _ = tp b := by rw [induced_compose]; rfl
  have hDirected : Directed (· ≥ ·) (fun b : I ↦ @nhds _ (tp b) x) := by
    intro b c
    rcases le_total b c with hbc | hcb
    · exact ⟨c, nhds_mono (hMono hbc), le_rfl⟩
    · exact ⟨b, le_rfl, nhds_mono (hMono hcb)⟩
  change U ∈ @nhds _ A.topology x at hU
  rw [hTop, nhds_iInf] at hU
  obtain ⟨b, hb⟩ := (Filter.mem_iInf_of_directed hDirected U).mp hU
  exact ⟨b, Filter.mem_comap.mp (by simpa only [tp, nhds_induced] using hb)⟩

end ProjectiveNeighborhood

section ClosedRange

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [IsUniformAddGroup Y] [T2Space Y]
  [ContinuousSMul ℝ Y]

/-- A zero neighborhood whose inverse image lies in the unit ball makes the
range of a Banach-space operator closed: dilate the neighborhood to control
every metric ball, then apply completeness to the induced uniformity. -/
theorem isClosed_range_of_unitBall_control (T : E →L[ℝ] Y) (U : Set Y) (hU : U ∈ 𝓝 (0 : Y))
    (hControl : ∀ x, T x ∈ U → ‖x‖ < 1) : IsClosed (range T) := by
  have hInd : IsInducing T := by
    apply IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr
    have hCont : Tendsto T (𝓝 0) (𝓝 0) := by
      simpa only [T.map_zero] using (T.continuous.tendsto (0 : E))
    refine le_antisymm (tendsto_iff_comap.mp hCont) ?_
    rw [Metric.nhds_basis_ball.ge_iff]
    intro ε hε
    let V := (fun y : Y ↦ ε⁻¹ • y) ⁻¹' U
    have hV : V ∈ 𝓝 (0 : Y) := by
      have hCont : Continuous (fun y : Y ↦ ε⁻¹ • y) := continuous_const.smul continuous_id
      exact (show Tendsto (fun y : Y ↦ ε⁻¹ • y) (𝓝 0) (𝓝 0) by
        simpa only [smul_zero] using (hCont.tendsto (0 : Y))) hU
    refine Filter.mem_comap.mpr ⟨V, hV, ?_⟩
    intro x hx
    change ε⁻¹ • T x ∈ U at hx
    have hUnit := hControl (ε⁻¹ • x) (by simpa only [T.map_smul] using hx)
    have hDiv : ‖x‖ / ε < 1 := by
      simpa only [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, div_eq_inv_mul] using hUnit
    simpa only [Metric.mem_ball, dist_zero_right, one_mul] using (div_lt_iff₀ hε).mp hDiv
  exact (AddMonoidHom.isUniformInducing_of_isInducing hInd).isComplete_range.isClosed

end ClosedRange

namespace LimitDifference

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SeparableSpace E]
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [ContinuousSMul ℝ X]
  [LocallyConvexSpace ℝ X] [IsTopologicalGroup (Multiplicative X)]
  [PolishSpace (Multiplicative X)] (R : E →L[ℝ] X) (hR : Function.Injective R)

/-- When a limit stage has a Banach presentation, a single predecessor
already has the same carrier and topology. -/
theorem exists_earlier_stage_eq_of_limit_banach_model (H : PolishSubgroup (Multiplicative X))
    (hH : H.IsIntrinsicFrechet) (a : CountableOrdinal) (ha : IsSuccLimit a.val)
    (hEq : operatorPolishRange R hR = soleckiStage H a) :
    ∃ b : CountableOrdinal, b.val < a.val ∧ soleckiStage H b = soleckiStage H a := by
  let A := soleckiStage H a
  let K := operatorPolishRange R hR
  let S := soleckiStage H
  let stable (b : CountableOrdinal) := (isIntrinsicFrechet_soleckiStage H hH b).choose
  let Vspace (b : CountableOrdinal) : Type _ := ↥(realSubmoduleOfStable (S b).subgroup (stable b))
  let top (b : CountableOrdinal) := (S b).intrinsicRealTopology (stable b)
  have hIncl {b : CountableOrdinal} (hb : b.val < a.val) : K.subgroup ≤ (S b).subgroup := by
    change (operatorPolishRange R hR).subgroup ≤ (S b).subgroup
    rw [hEq]
    exact soleckiStage_antitone H b a hb.le
  let J {b : CountableOrdinal} (hb : b.val < a.val) :=
    operatorInIntermediate R hR (S b) (stable b) (hIncl hb)
  have getControl (K : PolishSubgroup (Multiplicative X)) (hK : K = A)
      (e : @Homeomorph (Multiplicative E) K.subgroup inferInstance K.topology)
      (he : ∀ x : E, (e (Multiplicative.ofAdd x) : Multiplicative X) = Multiplicative.ofAdd (R x)) :
      ∃ (b : CountableOrdinal) (hb : b.val < a.val),
        letI := top b
        ∃ V : Set (Vspace b), V ∈ 𝓝 0 ∧ ∀ x, J hb x ∈ V → ‖x‖ < 1 := by
    subst K
    let : TopologicalSpace A.subgroup := A.topology
    let U := e '' (Metric.ball (0 : E) 1 : Set (Multiplicative E))
    have he0 : e (Multiplicative.ofAdd (0 : E)) = 1 := by
      apply Subtype.ext
      rw [he, R.map_zero]
      rfl
    have hU : U ∈ 𝓝 (1 : A.subgroup) := by
      have hOpen : IsOpen U := e.isOpenMap _ Metric.isOpen_ball
      exact hOpen.mem_nhds ⟨Multiplicative.ofAdd 0, Metric.mem_ball_self zero_lt_one, he0⟩
    obtain ⟨b, V, hV, hVU⟩ := soleckiStage_limit_mem_nhds H a ha 1 U hU
    let := top b.val
    let j : A.subgroup →* (S b.val).subgroup :=
      PolishSubgroup.inclusion (soleckiStage_antitone H b.val a b.property.le)
    have hV0 : V ∈ 𝓝 (0 : Vspace b.val) := by
      change V ∈ @nhds _ (S b.val).topology (1 : (S b.val).subgroup)
      change V ∈ @nhds _ (S b.val).topology (j 1) at hV
      rwa [j.map_one] at hV
    refine ⟨b.val, b.property, V, hV0, ?_⟩
    intro x hx
    have hx' : j (e (Multiplicative.ofAdd x)) ∈ V := by
      have h : j (e (Multiplicative.ofAdd x)) = J b.property x := Subtype.ext (he x)
      exact h ▸ hx
    obtain ⟨y, hy, hyx⟩ := hVU hx'
    have hyx' := e.injective hyx
    subst y
    change x ∈ Metric.ball (0 : E) 1 at hy
    simpa only [Metric.mem_ball, dist_zero_right] using hy
  let : TopologicalSpace K.subgroup := K.topology
  let : PolishSpace (Multiplicative E) := inferInstanceAs (PolishSpace E)
  let f : Multiplicative E →* Multiplicative X := R.toLinearMap.toAddMonoidHom.toMultiplicative
  let e : Multiplicative E ≃ₜ K.subgroup := PolishSubgroup.rangeHomeomorph f R.continuous hR
  obtain ⟨b, hb, V, hV, hControl⟩ := getControl K hEq e
    (fun x ↦ PolishSubgroup.coe_rangeHomeomorph_apply f R.continuous hR (Multiplicative.ofAdd x))
  refine ⟨b, hb, ?_⟩
  let := (S b).intrinsicRealUniformity (stable b)
  let := top b
  let := (isIntrinsicFrechet_soleckiStage H hH b).choose_spec
  let := (S b).intrinsicRealTopology_polish (stable b)
  let T := J hb
  have hClosed : IsClosed (range T) := isClosed_range_of_unitBall_control T V hV hControl
  have hDense : Dense (range T) := by
    have hSourceDense : @Dense (Vspace b) (top b) (range (soleckiCarrierStage H b).sourceMap) :=
      soleckiStage_sourceDense H b
    apply hSourceDense.mono
    rintro _ ⟨x, rfl⟩
    have hx : (x : Multiplicative X) ∈ K.subgroup := by
      change (x : Multiplicative X) ∈ (operatorPolishRange R hR).subgroup
      rw [hEq]
      exact soleckiStage_contains H a x.property
    obtain ⟨z, hz⟩ := e.surjective ⟨x, hx⟩
    refine ⟨z, Subtype.ext ?_⟩
    change (T z).val = ((soleckiCarrierStage H b).sourceMap x).val
    have hzR : (e z).val = (T z).val :=
      PolishSubgroup.coe_rangeHomeomorph_apply f R.continuous hR z
    have hzX : (e z).val = x.val := congrArg Subtype.val hz
    have hxX : ((soleckiCarrierStage H b).sourceMap x).val = x.val :=
      DFunLike.congr_fun (soleckiCarrierStage H b).sourceMap_to_ambient x
    exact hzR.symm.trans (hzX.trans hxX.symm)
  apply PolishSubgroup.eq_of_subgroup_eq
  apply le_antisymm _ (soleckiStage_antitone H b a hb.le)
  intro y hy
  have hyRange : (⟨y, hy⟩ : Vspace b) ∈ range T := by
    rw [← hClosed.closure_eq]
    exact hDense _
  obtain ⟨x, hx⟩ := hyRange
  rw [← hEq]
  exact ⟨Multiplicative.ofAdd x, congrArg Subtype.val hx⟩

/-- If the limit stage is the original Banach range, it is already reached
at an earlier stage. -/
theorem exists_earlier_stage_eq_of_limit_eq (a : CountableOrdinal) (ha : IsSuccLimit a.val)
    (hEq : operatorStage R hR a = operatorPolishRange R hR) :
    ∃ b : CountableOrdinal, b.val < a.val ∧ operatorStage R hR b = operatorPolishRange R hR := by
  have hH := PolishSubgroup.ofContinuousInjectiveLinearMap_isIntrinsicFrechet R.toLinearMap
    R.continuous hR
  obtain ⟨b, hb, hbEq⟩ := exists_earlier_stage_eq_of_limit_banach_model R hR
    (operatorPolishRange R hR) hH a ha hEq.symm
  exact ⟨b, hb, hbEq.trans hEq⟩

/-- The least fractional index of an injective Banach-space operator is never
an integral positive limit ordinal. -/
theorem operatorIndex_ne_limit_whole (a : CountableOrdinal) (ha : IsSuccLimit a.val) :
    cosetBorelIndex (operatorPolishRange R hR) ≠ whole a := by
  intro hIdx
  let H := operatorPolishRange R hR
  have hrLe := (cosetBorelIndex_le_whole_iff_soleckiRank_le H a).mp hIdx.le
  obtain ⟨b, hb, _⟩ := exists_soleckiRank_stage_eq H
  have hab : a.val ≤ b.val := by
    have hLe := (cosetBorelIndex_le_whole_iff_soleckiRank_le H b).mpr hb.ge
    rw [hIdx] at hLe
    by_contra! hba
    exact (not_lt_of_ge hLe) (FractionalOrdinal.lt_iff.mpr (Or.inl hba))
  have hRank : soleckiRank H = a.val := le_antisymm hrLe (hb ▸ hab)
  obtain ⟨c, hc, hcEq⟩ := exists_earlier_stage_eq_of_limit_eq R hR a ha
    (soleckiStage_at_exact_rank H a hRank)
  exact (not_le_of_gt hc) (hRank ▸ soleckiRank_le_of_stage_eq H c hcEq)

end LimitDifference
end Papers.ComplexityPolishSubgroups20261115
