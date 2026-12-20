module

public import Papers.ComplexityPolishSubgroups20261115.TTheoremComplexityNAP
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactFractionalIndices
public import Papers.ComplexityPolishSubgroups20261115.TTheoremPolishableComplexity

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Order Topology BorelHierarchy FractionalOrdinal CosetComplexity
open scoped Ordinal

/-- A realization with both group-topological properties on the
intrinsic topology of the actual Polish subgroup. -/
def NonarchLeafExample (A : Type*) [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [PolishSpace A] (ξ : FractionalOrdinal) : Prop :=
  ∃ N : PolishSubgroup A, ¬ IsOpen (N.subgroup : Set A) ∧
    @NonarchimedeanGroup N.subgroup _ N.topology ∧
    @HasCompatibleCompleteLeftInvariantMetric N.subgroup _ N.topology ∧
    cosetBorelIndex N = ξ

private theorem whole_zero_le (ξ : FractionalOrdinal) : whole CountableOrdinal.zero ≤ ξ := by
  apply le_of_not_gt
  intro h
  rcases lt_iff.mp h with hBase | ⟨_, hTag⟩
  · exact (not_lt_of_ge (show (0 : Ordinal.{0}) ≤ (base ξ).val from zero_le)) hBase
  · exact (Nat.not_lt_zero _) hTag

private theorem not_open_of_index_ne_zero {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [PolishSpace A] (N : PolishSubgroup A)
    (h : cosetBorelIndex N ≠ whole CountableOrdinal.zero) :
    ¬ IsOpen (N.subgroup : Set A) := by
  intro ho
  let _ : MeasurableSpace A := borel A
  let _ : BorelSpace A := ⟨rfl⟩
  have hPi : IsPi A 1 (N.subgroup : Set A) :=
    (isPi_one_iff A).mpr (N.subgroup.isClosed_of_isOpen ho)
  have hNo : ¬ ∃ b : Ordinal.{0}, CountableOrdinal.zero.val = b + 1 := by
    rintro ⟨b, hb⟩
    exact (ne_of_gt (add_pos_of_right (zero_lt_one' Ordinal) b)) hb.symm
  have hC : Cumulative A (whole CountableOrdinal.zero) (N.subgroup : Set A) :=
    (cumulative_whole_of_not_successor A CountableOrdinal.zero hNo _).mpr
      (by simpa only [show CountableOrdinal.zero.val = 0 from rfl, add_zero] using hPi)
  apply h
  exact (borelIndex_le_of_cumulative A _ N.borel_carrier hC).antisymm (whole_zero_le _)

private theorem exists_zero_or_limit_add_nat (a : CountableOrdinal) :
    ∃ (lim : CountableOrdinal) (k : ℕ),
      (lim.val = 0 ∨ IsSuccLimit lim.val) ∧ a.val = lim.val + k := by
  refine (@Ordinal.limitRecOn
    (fun x : Ordinal.{0} ↦ x < ω₁ →
      ∃ (lim : CountableOrdinal) (k : ℕ),
        (lim.val = 0 ∨ IsSuccLimit lim.val) ∧ x = lim.val + k)
    a.val ?_ ?_ ?_) a.property
  · intro _
    exact ⟨CountableOrdinal.zero, 0, Or.inl rfl, by simp [CountableOrdinal.zero]⟩
  · intro b ih hCount
    obtain ⟨lim, k, hZeroOrLimit, hb⟩ := ih ((lt_add_one b).trans hCount)
    exact ⟨lim, k + 1, hZeroOrLimit, by rw [hb]; simp only [Nat.cast_add, Nat.cast_one, add_assoc]⟩
  · intro b hLim _ hCount
    exact ⟨⟨b, hCount⟩, 0, Or.inr hLim, by simp⟩

private def finiteLeafTail (n : ℕ) : CountableOrdinal :=
  ⟨n, (Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one⟩

private theorem no_succ_of_zero_or_limit {lim : CountableOrdinal}
    (h : lim.val = 0 ∨ IsSuccLimit lim.val) : ¬ ∃ b : Ordinal.{0}, lim.val = b + 1 := by
  rintro ⟨b, hb⟩
  rcases h with h | h
  · exact (ne_of_gt (add_pos_of_right (zero_lt_one' Ordinal) b)) (hb.symm.trans h)
  · exact h.succ_ne b (by rw [Order.succ_eq_add_one, ← hb])

namespace CofinalSystem

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [Countable G] [Nontrivial G]
  {H : Type*} [NormedCommGroup H] [CompleteSpace H] [SecondCountableTopology H]
  (eH : H ≃* (PNat → G)) (he : Continuous eH) (heInv : Continuous eH.symm)
  (s : CofinalSystem)

include eH he heInv

omit [Countable G] [Nontrivial G] [CompleteSpace H] [SecondCountableTopology H] in
private theorem base_nonarchimedean : NonarchimedeanGroup H := by
  let e : H ≃ₜ (PNat → G) := ⟨eH.toEquiv, he, heInv⟩
  let _ : NonarchimedeanGroup G := nonarchimedean_of_discrete
  let _ : NonarchimedeanGroup (PNat → G) := nonarchimedean_pi
  exact nonarchimedean_of_isInducing eH.toMonoidHom e.isInducing

private theorem limitIntegralLeafExample (lim : CountableOrdinal) (hLim : IsSuccLimit lim.val) :
    NonarchLeafExample (s.Ambient lim H) (whole lim) := by
  let A := s.Ambient lim H
  let _ : PseudoMetricSpace A := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  let _ : MeasurableSpace A := borel A
  let _ : BorelSpace A := ⟨rfl⟩
  let _ : NonarchimedeanGroup H := base_nonarchimedean eH he heInv
  let N := s.exactBeforePolishSubgroup (G := H) (α := lim) (γ := lim)
  have hIndex : lim.val = 1 + lim.val + (0 : ℕ) := by
    simp only [Nat.cast_zero, add_zero, Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)]
  have hClass := (theorem_complexity_nAP eH he heInv s lim lim 0 (Or.inr hLim) hIndex).1 rfl hLim
  have hRank : wholeRank lim = lim.val := by
    rw [wholeRank, if_neg (no_succ_of_zero_or_limit (Or.inr hLim)),
      Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)]
  have hBorelIndex : cosetBorelIndex N = whole lim := by
    apply borelIndex_eq_whole_of_exact_pi N.borel_carrier lim
    · rw [hRank]
      exact hClass.2.1
    · rw [hRank]
      exact hClass.2.2
  refine ⟨N, not_open_of_index_ne_zero N ?_,
    s.exactBeforePolishSubgroup_nonarchimedean lim,
    s.beforeProjectiveTopology_hasCompatibleCompleteLeftInvariantMetric, hBorelIndex⟩
  rw [hBorelIndex]
  intro h
  exact hLim.ne_bot (congrArg (fun ξ ↦ (base ξ).val) h)

private theorem successorIntegralLeafExample (lim : CountableOrdinal) (n : ℕ)
    (hZeroOrLimit : lim.val = 0 ∨ IsSuccLimit lim.val) :
    NonarchLeafExample (s.Ambient ((CountableOrdinal.one.add lim).add (finiteLeafTail n)) H)
      (whole (lim.add (finiteLeafTail n)).succ) := by
  let α := (CountableOrdinal.one.add lim).add (finiteLeafTail n)
  let σ := (lim.add (finiteLeafTail n)).succ
  let A := s.Ambient α H
  let _ : PseudoMetricSpace A := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  let _ : MeasurableSpace A := borel A
  let _ : BorelSpace A := ⟨rfl⟩
  let _ : NonarchimedeanGroup H := base_nonarchimedean eH he heInv
  let N := s.exactStagePolishSubgroup (G := H) (α := α) (γ := α.val)
  have hClass := (theorem_complexity_nAP eH he heInv s α lim n hZeroOrLimit rfl).2.1.2.2
  have hRank : wholeRank σ = 1 + lim.val + n + 2 := by
    rw [wholeRank, if_pos ⟨lim.val + n, rfl⟩]
    change (1 : Ordinal.{0}) + (lim.val + n + 1) + 1 = 1 + lim.val + n + 2
    simp only [add_assoc, one_add_one_eq_two]
  have hBorelIndex : cosetBorelIndex N = whole σ := by
    apply borelIndex_eq_whole_of_exact_pi N.borel_carrier σ
    · rw [hRank]
      exact hClass.1
    · rw [hRank]
      exact hClass.2
  refine ⟨N, not_open_of_index_ne_zero N ?_,
    s.exactStagePolishSubgroup_nonarchimedean α.val,
    s.stageTopology_hasCompatibleCompleteLeftInvariantMetric, hBorelIndex⟩
  rw [hBorelIndex]
  intro h
  exact (ne_of_gt (add_pos_of_right (zero_lt_one' Ordinal) (lim.val + n)))
    (congrArg (fun ξ ↦ (base ξ).val) h)

private theorem halfLeafExample (lim : CountableOrdinal) (n : ℕ)
    (hZeroOrLimit : lim.val = 0 ∨ IsSuccLimit lim.val) :
    NonarchLeafExample (s.Ambient ((CountableOrdinal.one.add lim).add (finiteLeafTail n)) H)
      (half (lim.add (finiteLeafTail n))) := by
  let α := (CountableOrdinal.one.add lim).add (finiteLeafTail n)
  let ρ := lim.add (finiteLeafTail n)
  let A := s.Ambient α H
  let _ : PseudoMetricSpace A := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  let _ : MeasurableSpace A := borel A
  let _ : BorelSpace A := ⟨rfl⟩
  have hα : α.val ≠ 0 :=
    ne_of_gt ((zero_lt_one.trans_le (le_self_add : (1 : Ordinal.{0}) ≤ 1 + lim.val)).trans_le le_self_add)
  let N := s.nonarchStage hα eH heInv
  have hClass := (theorem_complexity_nAP eH he heInv s α lim n hZeroOrLimit rfl).2.2
  have hBorelIndex : cosetBorelIndex N = half ρ := by
    cases n with
    | zero =>
      have hρ : ρ = lim := Subtype.ext (by change lim.val + 0 = lim.val; exact add_zero _)
      rw [hρ]
      exact borelIndex_eq_half_of_exact_nonsuccessor_sigma N.borel_carrier lim
        (no_succ_of_zero_or_limit hZeroOrLimit) (hClass.1 rfl).1 (hClass.1 rfl).2
    | succ k =>
      have hSucc : ∃ b : Ordinal.{0}, ρ.val = b + 1 :=
        ⟨lim.val + k, by
          change lim.val + (k.succ : ℕ) = (lim.val + k) + 1
          simp only [Nat.cast_succ, add_assoc]⟩
      have hD := hClass.2 (Nat.succ_ne_zero _)
      apply borelIndex_eq_half_of_exact_successor_difference N.borel_carrier ρ hSucc
      · simpa only [successorRank, show ρ.val = lim.val + (k.succ : ℕ) from rfl, add_assoc] using hD.1
      · simpa only [successorRank, show ρ.val = lim.val + (k.succ : ℕ) from rfl, add_assoc] using hD.2
  refine ⟨N, not_open_of_index_ne_zero N ?_, s.nonarchStage_nonarchimedean_of_product hα eH he heInv,
    s.nonarchStage_cli hα eH heInv s.nonarchBefore_cli (nonarchSigma_cli G), hBorelIndex⟩
  rw [hBorelIndex]
  intro h
  have hTag := congrArg tag h
  simp only [tag_half, tag_whole] at hTag
  omega

/-- All positive integral indices and all half indices are realized
inside their actual ranked-tree leaf products. -/
theorem exists_nonarchLeafExample_on_product (ξ : FractionalOrdinal)
    (hξ : (∃ a : CountableOrdinal, a.val ≠ 0 ∧ ξ = whole a) ∨
      ∃ a : CountableOrdinal, ξ = half a) :
    ∃ α : CountableOrdinal, NonarchLeafExample (s.Ambient α H) ξ := by
  rcases hξ with ⟨a, ha, rfl⟩ | ⟨a, rfl⟩
  · obtain ⟨lim, n, hZeroOrLimit, haEq⟩ := exists_zero_or_limit_add_nat a
    cases n with
    | zero =>
      have hA : a = lim := Subtype.ext (by simpa only [Nat.cast_zero, add_zero] using haEq)
      subst a
      rcases hZeroOrLimit with h | h
      · exact (ha h).elim
      · exact ⟨lim, s.limitIntegralLeafExample eH he heInv lim h⟩
    | succ k =>
      have hA : a = (lim.add (finiteLeafTail k)).succ := Subtype.ext (by
        change a.val = (lim.val + k) + 1
        simpa only [Nat.cast_succ, add_assoc] using haEq)
      subst a
      exact ⟨_, s.successorIntegralLeafExample eH he heInv lim k hZeroOrLimit⟩
  · obtain ⟨lim, n, hZeroOrLimit, haEq⟩ := exists_zero_or_limit_add_nat a
    have hA : a = lim.add (finiteLeafTail n) := Subtype.ext haEq
    subst a
    exact ⟨_, s.halfLeafExample eH he heInv lim n hZeroOrLimit⟩

end CofinalSystem

private theorem nonarchLeafExample_transportAmbientTopology {A : Type*} [g : Group A]
    {t u : TopologicalSpace A} [ht : @IsTopologicalGroup A t g] [pt : @PolishSpace A t]
    [hu : @IsTopologicalGroup A u g] [pu : @PolishSpace A u]
    (e : u = t) (ξ : FractionalOrdinal) :
    @NonarchLeafExample A g u hu pu ξ → @NonarchLeafExample A g t ht pt ξ := by
  cases e
  exact id

section ManuscriptPower

variable {G : Type*} [CommGroup G] [tG : TopologicalSpace G] [DiscreteTopology G]
  [Countable G] [Nontrivial G]

local instance countableDiscretePolishSpace : PolishSpace G where
  toSecondCountableTopology := DiscreteTopology.secondCountableTopology_of_countable
  toIsCompletelyMetrizableSpace :=
    ⟨⟨nonarchDiscreteGroupMetric, nonarchDiscreteGroupMetric_topology tG,
      nonarchDiscreteGroupMetric_complete⟩⟩

/-- Specialization to the manuscript's exact base group with the original product
topology. The coordinate equivalence is the identity, including at coordinate 1. -/
theorem CofinalSystem.exists_nonarchLeafExample_on_manuscriptPower (s : CofinalSystem)
    (ξ : FractionalOrdinal)
    (hξ : (∃ a : CountableOrdinal, a.val ≠ 0 ∧ ξ = whole a) ∨
      ∃ a : CountableOrdinal, ξ = half a) :
    ∃ α : CountableOrdinal, NonarchLeafExample (s.Ambient α (ManuscriptSequenceGroup G)) ξ := by
  let H := ManuscriptSequenceGroup G
  let m := manuscriptSequenceNormedCommGroup (G := G)
  let tNew := m.toMetricSpace.toUniformSpace.toTopologicalSpace
  let tPi := @Pi.topologicalSpace PNat (fun _ ↦ G) (fun _ ↦ tG)
  have hMetric : m.toMetricSpace = manuscriptSequenceMetric (G := G) := by
    apply MetricSpace.ext
    rfl
  have hTop : tNew = tPi :=
    (congrArg (fun mH : MetricSpace H ↦ mH.toUniformSpace.toTopologicalSpace) hMetric).trans
      (manuscriptSequenceMetric_topology (G := G))
  have hComplete : @CompleteSpace H m.toMetricSpace.toUniformSpace :=
    (congrArg (fun mH : MetricSpace H ↦ mH.toUniformSpace) hMetric).symm ▸
      manuscriptSequenceMetric_complete (G := G)
  have hPiSC : @SecondCountableTopology H tPi := inferInstance
  have hSC : @SecondCountableTopology H tNew := hTop.symm ▸ hPiSC
  let e := manuscriptSequenceCoordinateEquiv (G := G)
  have hForward : @Continuous H (PNat → G) tNew tPi e :=
    continuous_id_of_le (le_of_eq hTop)
  have hBackward : @Continuous (PNat → G) H tPi tNew e.symm :=
    continuous_id_of_le (le_of_eq hTop.symm)
  obtain ⟨α, hW⟩ := @CofinalSystem.exists_nonarchLeafExample_on_product
    G _ tG _ _ _ H m hComplete hSC e hForward hBackward s ξ hξ
  let tProd := @Pi.topologicalSpace (s.Leaf α) (fun _ ↦ H) (fun _ ↦ tPi)
  let uProd := @Pi.topologicalSpace (s.Leaf α) (fun _ ↦ H) (fun _ ↦ tNew)
  have hProd : uProd = tProd := congrArg
    (fun t : TopologicalSpace H ↦ @Pi.topologicalSpace (s.Leaf α) (fun _ ↦ H) (fun _ ↦ t)) hTop
  have htG : @IsTopologicalGroup (s.Ambient α H) tProd Pi.group := inferInstance
  have htP : @PolishSpace (s.Ambient α H) tProd := inferInstance
  have huG : @IsTopologicalGroup (s.Ambient α H) uProd Pi.group := hProd.symm ▸ htG
  have huP : @PolishSpace (s.Ambient α H) uProd := hProd.symm ▸ htP
  exact ⟨α, @nonarchLeafExample_transportAmbientTopology (s.Ambient α H) Pi.group
    tProd uProd htG htP huG huP hProd ξ hW⟩

end ManuscriptPower
end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
