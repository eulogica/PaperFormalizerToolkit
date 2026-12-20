module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiAmbientSuccessor
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiAmbientLimit

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace Order
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Stage zero is the closure with its inherited topology, so every intrinsic open set
is the trace of an ambient open set. -/
theorem soleckiStage_zero_openTrace (H : PolishSubgroup G) :
    SoleckiStageOpenTrace H ⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩ := by
  let a : CountableOrdinal := ⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩
  let C := H.subgroup.topologicalClosure
  let : PolishSpace C := H.subgroup.isClosed_topologicalClosure.polishSpace
  let T := soleckiStageZero H
  let : TopologicalSpace T.subgroup := T.topology
  let e : C ≃ₜ T.subgroup :=
    PolishSubgroup.rangeHomeomorph C.subtype continuous_subtype_val Subtype.val_injective
  unfold SoleckiStageOpenTrace
  rw [soleckiStage_zero]
  dsimp only
  intro U hU
  change @IsOpen T.subgroup T.topology U at hU
  have hPreimage : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
  obtain ⟨V, hV, hEq⟩ := isOpen_induced_iff.mp hPreimage
  refine ⟨V, ?_, ?_⟩
  · have hRank : 1 + a.val = 1 := add_zero 1
    exact hRank.symm ▸ BorelHierarchy.IsSigma.openSet hV
  · apply e.surjective.preimage_injective
    rw [← hEq]
    ext x
    change (e x : G) ∈ V ↔ (x : G) ∈ V
    rw [show (e x : G) = (x : G) from PolishSubgroup.coe_rangeHomeomorph_apply
      C.subtype continuous_subtype_val Subtype.val_injective x]

/-- At a limit, the directed family of predecessor topologies yields a predecessor
neighborhood at each point. Second countability then yields a single ambient trace. -/
theorem soleckiStage_limit_openTrace (H : PolishSubgroup G) (a : CountableOrdinal)
    (ha : IsSuccLimit a.val) (hEarlier : ∀ b : CountableOrdinal, b.val < a.val →
      SoleckiStageOpenTrace H b) : SoleckiStageOpenTrace H a := by
  let S := soleckiStage H a
  let : TopologicalSpace S.subgroup := S.topology
  let : PolishSpace S.subgroup := S.polish
  let I := {b : CountableOrdinal // b.val < a.val}
  let R (b : I) := soleckiStage H b.val
  let inc (b : I) : S.subgroup →* (R b).subgroup :=
    PolishSubgroup.inclusion (soleckiStage_antitone H b.val a b.property.le)
  let tp (b : I) : TopologicalSpace S.subgroup := induced (inc b) (R b).topology
  have hTop : S.topology = ⨅ b : I, tp b := soleckiStage_limit_topology H a ha
  have ha0 : (0 : Ordinal.{0}) < a.val := bot_lt_iff_ne_bot.mpr ha.ne_bot
  let : Nonempty I := ⟨⟨⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩, ha0⟩⟩
  have hMono {i j : I} (hij : i ≤ j) : tp j ≤ tp i := by
    let f : (R j).subgroup →* (R i).subgroup :=
      PolishSubgroup.inclusion (soleckiStage_antitone H i.val j.val hij)
    have hf : @Continuous (R j).subgroup (R i).subgroup (R j).topology (R i).topology f :=
      PolishSubgroup.continuous_subgroup_inclusion _
    calc
      tp j ≤ induced (inc j) (induced f (R i).topology) := induced_mono hf.le_induced
      _ = tp i := by rw [induced_compose]; rfl
  have hDirected (x : S.subgroup) : Directed (· ≥ ·) (fun b : I ↦ @nhds _ (tp b) x) := by
    intro i j
    rcases le_total i j with hij | hji
    · exact ⟨j, nhds_mono (hMono hij), le_rfl⟩
    · exact ⟨i, le_rfl, nhds_mono (hMono hji)⟩
  change BorelHierarchy.OpenHasTrace (S.subgroup.subtype : S.subgroup → G) (1 + a.val)
  intro U hU
  let P (A : Set G) : Prop := ∃ b : Ordinal.{0}, BorelHierarchy.IsSigma G b A ∧
    0 < b ∧ b + 1 < 1 + a.val
  have hrank (b : I) : (1 + b.val.val + 1 : Ordinal.{0}) < 1 + a.val := by
    have h := ha.succ_lt b.property
    rw [succ_eq_add_one] at h
    simpa only [add_assoc] using (add_lt_add_iff_left (1 : Ordinal.{0})).mpr h
  have hEmpty : P ∅ := by
    let b : I := ⟨⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩, ha0⟩
    exact ⟨1, BorelHierarchy.IsSigma.openSet isOpen_empty, zero_lt_one,
      by simpa only [b, add_zero] using hrank b⟩
  have hLocal (x : S.subgroup) (hx : x ∈ U) : ∃ A : Set G, P A ∧
      S.subgroup.subtype ⁻¹' A ∈ 𝓝 x ∧ S.subgroup.subtype ⁻¹' A ⊆ U := by
    have hxN : U ∈ @nhds _ S.topology x := hU.mem_nhds hx
    rw [hTop, nhds_iInf] at hxN
    obtain ⟨b, hb⟩ := (Filter.mem_iInf_of_directed (hDirected x) U).mp hxN
    let : TopologicalSpace (R b).subgroup := (R b).topology
    have hb' : U ∈ Filter.comap (inc b : S.subgroup → (R b).subgroup) (𝓝 (inc b x)) := by
      simpa only [tp, nhds_induced] using hb
    obtain ⟨D, hD, hDU⟩ := Filter.mem_comap.mp hb'
    have hxD : inc b x ∈ interior D := mem_interior_iff_mem_nhds.mpr hD
    obtain ⟨A, hA, hAeq⟩ := hEarlier b.val b.property (interior D) isOpen_interior
    have hSet : S.subgroup.subtype ⁻¹' A = inc b ⁻¹' interior D := by
      rw [← hAeq]
      rfl
    have hc : Continuous (inc b : S.subgroup → (R b).subgroup) :=
      PolishSubgroup.continuous_subgroup_inclusion _
    refine ⟨A, ⟨1 + b.val.val, hA, zero_lt_one.trans_le le_self_add, hrank b⟩, ?_, ?_⟩
    · rw [hSet]
      exact (isOpen_interior.preimage hc).mem_nhds hxD
    · rw [hSet]
      exact (preimage_mono interior_subset).trans hDU
  obtain ⟨F, hF, heF⟩ := BorelHierarchy.exists_countable_trace_cover
    (S.subgroup.subtype : S.subgroup → G) U P hEmpty hLocal
  choose b hB hPos hLt using hF
  refine ⟨⋃ n, F n, BorelHierarchy.IsSigma.lowerUnion (fun n ↦ b n + 1) F ?_ ?_, heF⟩
  · exact fun n ↦ ⟨(hPos n).trans (lt_add_one _), hLt n⟩
  · exact fun n ↦ BorelHierarchy.IsSigma.compl_at G (hB n) (hPos n) (lt_add_one _)

end Papers.ComplexityPolishSubgroups20261115
