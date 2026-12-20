module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetSoleckiSuccessor
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetSubspaceOpenBorel
public import Papers.ComplexityPolishSubgroups20261115.TTheoremCharacterizeSolecki

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order Topology TopologicalSpace BorelHierarchy SequenceGroups
open scoped Ordinal Uniformity

section AllStages

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [IsTopologicalGroup (Multiplicative X)] [PolishSpace (Multiplicative X)]

/-- Every actual Solecki stage retains the locally convex vector structure on
its canonical compatible Polish topology. -/
theorem isIntrinsicFrechet_soleckiStage (H : PolishSubgroup (Multiplicative X))
    (hH : H.IsIntrinsicFrechet) (a : CountableOrdinal) : (soleckiStage H a).IsIntrinsicFrechet := by
  refine (@Ordinal.limitRecOn
    (fun o : Ordinal.{0} ↦ ∀ ho : o < ω₁, (soleckiStage H ⟨o, ho⟩).IsIntrinsicFrechet)
    a.val ?_ ?_ ?_) a.property
  · intro h0
    have hEq : soleckiStage H (⟨0, h0⟩ : CountableOrdinal) = soleckiStageZero H := soleckiStage_zero H
    rw [hEq]
    exact PolishSubgroup.soleckiStageZero_isIntrinsicFrechet H hH.choose
  · intro b ih hb
    let p : CountableOrdinal := ⟨b, (lt_add_one b).trans hb⟩
    exact soleckiStage_succ_isIntrinsicFrechet H hH p (ih p.property)
  · intro l hl ih hCount
    let lim : CountableOrdinal := ⟨l, hCount⟩
    change (soleckiStage H lim).IsIntrinsicFrechet
    rw [soleckiStage_limit_stage H lim hl]
    apply PolishSubgroup.intersection_isIntrinsicFrechet
    intro n
    exact ih _ (chosenCofinalSystem.childLevel_lt lim hl.ne_bot n) (chosenCofinalSystem.childLevel lim n).property

end AllStages

section SeparableFrechetAmbient

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X]
  [BanachTree.FrechetSpace X] [SeparableSpace X]

local instance : PolishSpace (Multiplicative X) := by
  let : (𝓤 X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact inferInstanceAs (PolishSpace X)

/-- The actual α-th Solecki stage is the least Fréchet real subspace containing
Y in the indicated ambient multiplicative Borel class. -/
-- @node: thm:theorem-characterize-solecki-frechet
theorem theorem_characterize_solecki_frechet (Y : Submodule ℝ X)
    (hY : FrechetSubspace Y) (a : CountableOrdinal) :
    let H := PolishSubgroup.ofFrechetSubspace Y hY
    let K := soleckiStage H a
    ∃ stable : RealScalarStable K.subgroup,
      @BanachTree.FrechetSpace (realSubmoduleOfStable K.subgroup stable) inferInstance inferInstance
        (K.intrinsicRealUniformity stable) ∧
      IsLeast {Z : Submodule ℝ X | FrechetSubspace Z ∧ Y ≤ Z ∧ IsPi X (1 + a.val + 1) (Z : Set X)}
        (realSubmoduleOfStable K.subgroup stable) := by
  let H := PolishSubgroup.ofFrechetSubspace Y hY
  let K := soleckiStage H a
  obtain ⟨stable, hF⟩ := isIntrinsicFrechet_soleckiStage H (PolishSubgroup.ofFrechetSubspace_isIntrinsicFrechet Y hY) a
  have hLeast := (theorem_characterize_solecki H a).2
  refine ⟨stable, hF, ?_, ?_⟩
  · refine ⟨K.intrinsicReal_isFrechetSubspace stable hF, ?_, hLeast.1.2⟩
    intro x hx
    exact hLeast.1.1 (show Multiplicative.ofAdd x ∈ H.subgroup from hx)
  · intro Z hZ x hx
    have hLe : H.subgroup ≤ Z.toAddSubgroup.toSubgroup := hZ.2.1
    have hPi : IsPi (Multiplicative X) (1 + a.val + 1) (Z.toAddSubgroup.toSubgroup : Set (Multiplicative X)) := hZ.2.2
    exact hLeast.2 ⟨hLe, hPi⟩ hx

end SeparableFrechetAmbient

end Papers.ComplexityPolishSubgroups20261115
