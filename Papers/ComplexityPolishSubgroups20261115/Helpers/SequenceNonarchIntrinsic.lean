module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchSequence
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchActionClassificationCosets
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforeCLI
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforePolish

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology
open scoped OnePoint

/-- The uniform topology on continuous maps from a compact space into a
non-Archimedean normed group has an open subgroup basis. -/
theorem continuousMap_nonarchimedean {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedCommGroup H] [NonarchimedeanGroup H] : NonarchimedeanGroup C(X, H) := by
  refine { toIsTopologicalGroup := inferInstance, is_nonarchimedean := ?_ }
  intro U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨W, hW⟩ := NonarchimedeanGroup.is_nonarchimedean (G := H)
    (Metric.ball 1 (r / 2)) (Metric.ball_mem_nhds _ (half_pos hr))
  let V : Subgroup C(X, H) :=
    { carrier := {f | MapsTo f univ W}
      one_mem' := fun _ _ ↦ W.one_mem
      mul_mem' := fun hf hg x hx ↦ W.mul_mem (hf hx) (hg hx)
      inv_mem' := fun hf x hx ↦ W.inv_mem (hf hx) }
  have hV : IsOpen (V : Set C(X, H)) :=
    ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ W.isOpen
  refine ⟨{ V with isOpen' := hV }, fun f hf ↦ hball ?_⟩
  change dist f (1 : C(X, H)) < r
  have hdist : dist f (1 : C(X, H)) ≤ r / 2 := (ContinuousMap.dist_le (half_pos hr).le).2
    (fun x ↦ (hW (hf (mem_univ x))).le)
  exact hdist.trans_lt (half_lt_self hr)

namespace SequenceGroups.CofinalSystem

variable {H : Type*} [NormedCommGroup H] (s : CofinalSystem) {α : CountableOrdinal}

theorem compatibleSubgroup_nonarchimedean [NonarchimedeanGroup H] (γ : Ordinal) :
    NonarchimedeanGroup (s.compatibleSubgroup (G := H) (α := α) (γ := γ)) := by
  let _ : NonarchimedeanGroup C(OnePoint ℕ, H) := continuousMap_nonarchimedean
  let _ : NonarchimedeanGroup (s.Ambient α H) := nonarchimedean_pi
  let _ : NonarchimedeanGroup (s.ActiveNode α γ → C(OnePoint ℕ, H)) := nonarchimedean_pi
  exact nonarchimedean_subgroup _

section Polish

variable [CompleteSpace H] [SecondCountableTopology H]

theorem exactStagePolishSubgroup_nonarchimedean [NonarchimedeanGroup H] (γ : Ordinal) :
    let P := s.exactStagePolishSubgroup (G := H) (α := α) (γ := γ)
    @NonarchimedeanGroup P.subgroup _ P.topology := by
  let _ : TopologicalSpace (s.stageSubgroup (G := H) (α := α) γ) := s.stageTopology γ
  let _ : NonarchimedeanGroup (s.compatibleSubgroup (G := H) (α := α) (γ := γ)) :=
    s.compatibleSubgroup_nonarchimedean γ
  change @NonarchimedeanGroup (s.stageSubgroup (G := H) (α := α) γ) _ (s.stageTopology γ)
  apply nonarchimedean_of_isInducing
    (s.stageCompatibleMulEquiv (G := H) (α := α) (γ := γ)).toMonoidHom
  exact s.stageRowHomeomorph.isInducing

theorem exactBeforePolishSubgroup_nonarchimedean [NonarchimedeanGroup H] (γ : CountableOrdinal) :
    let P := s.exactBeforePolishSubgroup (G := H) (α := α) (γ := γ)
    @NonarchimedeanGroup P.subgroup _ P.topology := by
  let _ : TopologicalSpace (s.beforeSubgroup (G := H) (α := α) γ.val) :=
    s.beforeProjectiveTopology (γ := γ)
  let _ : NonarchimedeanGroup (s.Ambient α H) := nonarchimedean_pi
  let _ (δ : LowerRank γ) : NonarchimedeanGroup
      (s.compatibleSubgroup (G := H) (α := α) (γ := δ.val)) :=
    s.compatibleSubgroup_nonarchimedean δ.val
  let _ : NonarchimedeanGroup ((δ : LowerRank γ) →
    s.compatibleSubgroup (G := H) (α := α) (γ := δ.val)) := nonarchimedean_pi
  let _ : NonarchimedeanGroup (s.beforeProjectiveGroup (G := H) (α := α) (γ := γ)) :=
    nonarchimedean_subgroup _
  change @NonarchimedeanGroup (s.beforeSubgroup (G := H) (α := α) γ.val) _
    (s.beforeProjectiveTopology (γ := γ))
  apply nonarchimedean_of_isInducing
    (s.beforeCompatibleMulEquiv (G := H) (α := α) (γ := γ)).toMonoidHom
  exact s.beforeProjectiveHomeomorph.isInducing

theorem nonarchStage_nonarchimedean_of_product
    {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
    (hα : α.val ≠ 0) (eH : H ≃* (PNat → G)) (he : Continuous eH) (heInv : Continuous eH.symm) :
    let N := s.nonarchStage hα eH heInv
    @NonarchimedeanGroup N.subgroup _ N.topology := by
  let h : H ≃ₜ (PNat → G) := ⟨eH.toEquiv, he, heInv⟩
  let _ : NonarchimedeanGroup G := nonarchimedean_of_discrete
  let _ : NonarchimedeanGroup (PNat → G) := nonarchimedean_pi
  let _ : NonarchimedeanGroup H := nonarchimedean_of_isInducing eH.toMonoidHom h.isInducing
  exact s.nonarchStage_nonarch hα eH heInv
    (s.nonarchBefore_nonarch inferInstance (fun δ ↦ s.compatibleSubgroup_nonarchimedean δ.val))
    (nonarchSigma_nonarch G)

end Polish

end SequenceGroups.CofinalSystem
end Papers.ComplexityPolishSubgroups20261115
