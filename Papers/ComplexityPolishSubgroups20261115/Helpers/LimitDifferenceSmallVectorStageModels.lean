module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSmallVectorDiagonal
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceStageFunctorialityLinear
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRelativeStabilization

/-! # The small-vector diagonal in linear models of the actual cofinal stages -/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly

open Filter Set TopologicalSpace Topology
open scoped ENNReal Ordinal

noncomputable section

local instance smallVectorStageModelsOneLeTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)

local instance smallVectorStageModelsAmbientPolish : PolishSpace (Multiplicative A.Ambient) :=
  inferInstanceAs (PolishSpace A.Ambient)

local instance smallVectorStageModelsTargetPolish (n : ℕ) :
    PolishSpace (Multiplicative (A.targetBlock n)) :=
  inferInstanceAs (PolishSpace (A.targetBlock n))

local instance smallVectorStageModelsSourcePolish (n : ℕ) :
    PolishSpace (Multiplicative (A.sourceBlock n)) :=
  inferInstanceAs (PolishSpace (A.sourceBlock n))

local instance smallVectorStageModelsGlobalTopology (γ : CountableOrdinal) :
    TopologicalSpace (A.stage γ).subgroup :=
  (A.stage γ).topology

local instance smallVectorStageModelsBlockTopology (n : ℕ) (γ : CountableOrdinal) :
    TopologicalSpace (A.blockStage n γ).subgroup := (A.blockStage n γ).topology

local instance smallVectorStageModelsRangeTopology (n : ℕ) :
    TopologicalSpace (A.blockPolishRange n).subgroup :=
  (A.blockPolishRange n).topology

section Block

variable (n : ℕ) {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  (e : S ≃ₜ (A.blockStage n (A.predecessor n).succ).subgroup)
  (i : S →ₗ[ℝ] A.targetBlock n) (hi : ∀ z, i z = Multiplicative.toAdd (e z).val)

theorem blockRangeHomeomorph_ambient (x : A.sourceBlock n) :
    (A.blockRangeHomeomorph n (Multiplicative.ofAdd x)).val =
      Multiplicative.ofAdd (A.blockOperator n x) :=
  PolishSubgroup.coe_rangeHomeomorph_apply
    (A.blockOperator n).toLinearMap.toAddMonoidHom.toMultiplicative
    (A.blockOperator n).continuous (A.block n).denseOperator_injective (Multiplicative.ofAdd x)

/-- Regard the original block operator as a continuous linear map into a linear
model of its cofinal stage, using the intrinsic inclusion of its range. -/
def blockStageSourceCLM : A.sourceBlock n →L[ℝ] S := by
  let H := A.blockPolishRange n
  let a := (A.predecessor n).succ
  let incl := PolishSubgroup.inclusion (soleckiStage_contains H a)
  let f (x : A.sourceBlock n) := e.symm (incl (A.blockRangeHomeomorph n (Multiplicative.ofAdd x)))
  have hiInj : Function.Injective i := fun x y h ↦
    e.injective (Subtype.ext (congrArg Multiplicative.ofAdd ((hi x).symm.trans (h.trans (hi y)))))
  have hEval (x : A.sourceBlock n) : i (f x) = A.blockOperator n x := by
    rw [hi, show e (f x) = _ from e.apply_symm_apply _]
    exact congrArg Multiplicative.toAdd (blockRangeHomeomorph_ambient A n x)
  exact
    { toFun := f
      map_add' := fun x y ↦ hiInj (by simp only [map_add, hEval])
      map_smul' := fun c x ↦ hiInj (by simp only [map_smul, hEval, RingHom.id_apply])
      cont := e.symm.continuous.comp <|
        (PolishSubgroup.continuous_subgroup_inclusion (soleckiStage_contains H a)).comp
          (A.blockRangeHomeomorph n).continuous }

theorem blockStageSourceCLM_ambient (x : A.sourceBlock n) :
    i (A.blockStageSourceCLM n e i hi x) = A.blockOperator n x := by
  rw [hi]
  let y := PolishSubgroup.inclusion
    (soleckiStage_contains (A.blockPolishRange n) (A.predecessor n).succ)
    (A.blockRangeHomeomorph n (Multiplicative.ofAdd x))
  change Multiplicative.toAdd (e (e.symm y)).val = A.blockOperator n x
  rw [e.apply_symm_apply]
  exact congrArg Multiplicative.toAdd (blockRangeHomeomorph_ambient A n x)

/-- The source map has dense range by stage density. It has proper range because
the block's exact rank is one successor above its cofinal stage. -/
theorem blockStageSourceCLM_dense_proper :
    DenseRange (A.blockStageSourceCLM n e i hi) ∧
      ¬ Function.Surjective (A.blockStageSourceCLM n e i hi) := by
  let H := A.blockPolishRange n
  let a := (A.predecessor n).succ
  let D := soleckiCarrierStage H a
  let T := A.blockStageSourceCLM n e i hi
  have hAmbient (x : A.sourceBlock n) :
      (e (T x)).val = Multiplicative.ofAdd (A.blockOperator n x) :=
    congrArg Multiplicative.ofAdd ((hi (T x)).symm.trans
      (A.blockStageSourceCLM_ambient n e i hi x))
  constructor
  · have hRange : DenseRange (fun x ↦ e (T x)) := by
      apply (soleckiStage_sourceDense H a).mono
      rintro _ ⟨y, rfl⟩
      have hy := y.property
      change y.val ∈ ((A.block n).densePolishRange.subgroup : Set _) at hy
      rw [(A.block n).densePolishRange_carrier] at hy
      obtain ⟨x, hx⟩ := hy
      refine ⟨x, Subtype.ext ((hAmbient x).trans (hx.trans ?_))⟩
      exact (congrArg (fun f : H.subgroup →* Multiplicative (A.targetBlock n) ↦ f y)
        D.sourceMap_to_ambient).symm
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
      e.symm.surjective.denseRange.comp hRange e.symm.continuous
  · intro hSurj
    have hEq : A.blockStage n a = H := by
      apply PolishSubgroup.eq_of_subgroup_eq
      refine le_antisymm ?_ (soleckiStage_contains H a)
      intro z hz
      obtain ⟨x, hx⟩ := hSurj (e.symm ⟨z, hz⟩)
      have hz' : z = Multiplicative.ofAdd (A.blockOperator n x) :=
        calc
          z = (e (e.symm ⟨z, hz⟩)).val := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩).symm
          _ = (e (T x)).val := congrArg (fun t ↦ (e t).val) hx.symm
          _ = _ := hAmbient x
      change z ∈ ((A.block n).densePolishRange.subgroup : Set _)
      exact (A.block n).densePolishRange_carrier.symm ▸ ⟨x, hz'.symm⟩
    have hRank := soleckiRank_le_of_stage_eq H a hEq
    rw [show soleckiRank H = a.succ.val from A.soleckiRank_block n,
      CountableOrdinal.succ_val] at hRank
    exact (not_le_of_gt (lt_add_one a.val)) hRank

end Block

/-- The diagonal construction using models of the actual cofinal stages. The
operator into each block model is dense and proper by the known block rank,
and the linear lifts are the weighted coordinate inclusions. -/
theorem exists_smallVectorDiagonal_of_stageModels (hLim : Order.IsSuccLimit limit.val)
    {S V : ℕ → Type*} [∀ n, NormedAddCommGroup (S n)] [∀ n, NormedSpace ℝ (S n)]
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    (eS : ∀ n, S n ≃ₜ (A.blockStage n (A.predecessor n).succ).subgroup)
    (eV : ∀ j, V j ≃ₜ (A.stage (A.predecessor j).succ).subgroup)
    (iS : ∀ n, S n →ₗ[ℝ] A.targetBlock n) (iV : ∀ j, V j →ₗ[ℝ] A.Ambient)
    (hS : ∀ n x, iS n x = Multiplicative.toAdd (eS n x).val)
    (hV : ∀ j y, iV j y = Multiplicative.toAdd (eV j y).val) :
    ∃ u : ∀ n, A.sourceBlock n,
      (∀ n, ‖u n‖ = 1) ∧ (∀ n, ‖lp.single 1 n (u n)‖ = 1) ∧
      (∀ n (j : Fin (n + 1)),
        ‖(eV j).symm (A.smallVectorStagePoint (A.predecessor j).succ n (u n))‖ < weight n) ∧
      (∀ γ : CountableOrdinal, γ.val < limit.val →
        Tendsto (fun n ↦ A.smallVectorStagePoint γ n (u n)) atTop
          (@nhds _ (A.stage γ).topology 1)) ∧
      Tendsto (fun n ↦ A.smallVectorStagePoint limit n (u n)) atTop
        (@nhds _ (A.stage limit).topology 1) := by
  let T (n : ℕ) := A.blockStageSourceCLM n (eS n) (iS n) (hS n)
  have hT (n : ℕ) : DenseRange (T n) ∧ ¬ Function.Surjective (T n) :=
    A.blockStageSourceCLM_dense_proper n (eS n) (iS n) (hS n)
  have hLe (n : ℕ) (j : Fin (n + 1)) :
      (A.predecessor j).succ.val ≤ (A.predecessor n).succ.val :=
    A.strictlyIncreasing.monotone (Nat.le_of_lt_succ j.isLt)
  let P (n : ℕ) (j : Fin (n + 1)) :=
    A.insertStageCLM n (hLe n j) (eS n) (eV j) (iS n) (iV j) (hS n) (hV j)
  apply A.exists_smallVectorDiagonal hLim T (fun n ↦ (hT n).1) (fun n ↦ (hT n).2) eV P
  intro n j x
  apply Subtype.ext
  change Multiplicative.toAdd (eV j (P n j (T n x))).val = A.operator (lp.single 1 n x)
  rw [← hV]
  change iV j (A.insertStageCLM n (hLe n j) (eS n) (eV j) (iS n) (iV j) (hS n) (hV j)
    (T n x)) = _
  rw [A.insertStageCLM_ambient]
  exact (congrArg (A.insertCoordinate n) (A.blockStageSourceCLM_ambient n (eS n) (iS n) (hS n)
    x)).trans (A.insertCoordinate_operator n x)

end

end Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly
