module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeArchitecture
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ConvergingSequencePointclass
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiConsequences

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology TopologicalSpace BorelHierarchy SequenceGroups
open scoped Ordinal OnePoint

noncomputable section

/-- The countable thresholds used to test uniform vanishing outside finite sets. -/
def printedSmallThreshold (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

theorem tendsto_cofinite_zero_iff_printedThresholds {I Z : Type*} [NormedAddCommGroup Z]
    (g : I → Z) :
    Tendsto g cofinite (𝓝 0) ↔
      ∀ m : ℕ, ∃ F : Finset I, ∀ i ∉ F, ‖g i‖ ≤ printedSmallThreshold m := by
  classical
  constructor
  · intro hg m
    have hε : 0 < printedSmallThreshold m := by unfold printedSmallThreshold; positivity
    have hSmall : ∀ᶠ i in cofinite, ‖g i‖ < printedSmallThreshold m := by
      simpa only [dist_zero_right] using Metric.tendsto_nhds.mp hg _ hε
    have hFin := eventually_cofinite.mp hSmall
    refine ⟨hFin.toFinset, ?_⟩
    intro i hi
    have h : ‖g i‖ < printedSmallThreshold m := by
      by_contra hn
      exact hi (hFin.mem_toFinset.mpr hn)
    exact h.le
  · intro hg
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨F, hF⟩ := hg m
    filter_upwards [F.finite_toSet.eventually_cofinite_notMem] with i hi
    rw [dist_zero_right]
    exact (hF i hi).trans_lt hm

/-- A cofinite family of uniform closed coordinate bounds has multiplicative
class three in any parameter space on which the checked coordinates are continuous. -/
theorem isPi_three_printedUniformSmall {X I J Z : Type*}
    [TopologicalSpace X] [Countable I] [NormedAddCommGroup Z] (r : X → I → J → Z)
    (hr : ∀ i j, Continuous (fun x ↦ r x i j)) :
    IsPi X 3 {x | ∀ m : ℕ, ∃ F : Finset I, ∀ i ∉ F,
      ∀ j, ‖r x i j‖ ≤ printedSmallThreshold m} := by
  classical
  let C (m : ℕ) (F : Finset I) : Set X :=
    ⋂ (i : I) (_ : i ∉ F) (j : J), {x | ‖r x i j‖ ≤ printedSmallThreshold m}
  have hClosed (m : ℕ) (F : Finset I) : IsClosed (C m F) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun j ↦
      isClosed_le (hr i j).norm continuous_const
  have hSet : {x | ∀ m : ℕ, ∃ F : Finset I, ∀ i ∉ F,
      ∀ j, ‖r x i j‖ ≤ printedSmallThreshold m} = ⋂ m, ⋃ F, C m F := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, C]
  rw [hSet]
  change IsSigma X 3 (⋂ m, ⋃ F, C m F)ᶜ
  rw [compl_iInter]
  refine IsSigma.iUnion_lowerPi (by norm_num) _ (fun _ : ℕ ↦ 2) fun m ↦
    ⟨by norm_num, by exact_mod_cast (show (2 : ℕ) < 3 by decide), ?_⟩
  change IsSigma X 2 (⋃ F, C m F)ᶜᶜ
  rw [compl_compl]
  refine IsSigma.iUnion_lowerPi (by norm_num) _ (fun _ : Finset I ↦ 1) fun F ↦
    ⟨by norm_num, by exact_mod_cast (show (1 : ℕ) < 2 by decide), ?_⟩
  exact (isPi_one_iff X).mpr (hClosed m F)

theorem isPi_three_countableInter {X I : Type*} [TopologicalSpace X] [Countable I]
    (A : I → Set X) (hA : ∀ i, IsPi X 3 (A i)) : IsPi X 3 (⋂ i, A i) := by
  have h13 : (1 : Ordinal.{0}) < 3 := by exact_mod_cast (show (1 : ℕ) < 3 by decide)
  choose F q hF hEq using fun i ↦ IsSigma.exists_iUnion_lowerPi h13 (hA i)
  change IsSigma X 3 (⋂ i, A i)ᶜ
  rw [compl_iInter]
  have hSet : ⋃ i, (A i)ᶜ = ⋃ p : I × ℕ, F p.1 p.2 := by
    simp_rw [hEq]
    ext x
    simp only [mem_iUnion, Prod.exists]
  rw [hSet]
  exact IsSigma.iUnion_lowerPi (by norm_num) _ (fun p : I × ℕ ↦ q p.1 p.2)
    (fun p ↦ hF p.1 p.2)

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α γ : CountableOrdinal}

/-- Any convergent finite-coordinate row has the literal node value as limit. -/
theorem row_tendsto_nodeValue_of_tendsto (x : s.Ambient α Z) (u : s.Node α)
    {z : Z} (hz : Tendsto (row s x u) atTop (𝓝 z)) :
    Tendsto (row s x u) atTop (𝓝 (nodeValue s x u)) := by
  by_cases hu : (s.level u).val = 0
  · let l : s.Leaf α := ⟨u, hu⟩
    change Tendsto (row s x l.val) atTop (𝓝 (nodeValue s x l.val))
    have hr : row s x l.val = fun _ ↦ x l := funext (row_leaf s x l)
    rw [nodeValue_leaf, hr]
    exact tendsto_const_nhds
  · rw [nodeValue_positive s x u hu, hz.limUnder_eq]
    exact hz

/-- The printed row condition expressed by coordinatewise convergence and the
cofinite closed tests. The actual sup norm uses the compactified row. -/
theorem printedRowCondition_iff (x : s.Ambient α Z) (δ : Ordinal) :
    RowCondition s δ x ↔
      (∀ u : LevelNode s (α := α) δ, ∃ z, Tendsto (row s x u.val) atTop (𝓝 z)) ∧
      ∀ m : ℕ, ∃ F : Finset (LevelNode s (α := α) δ),
        ∀ u ∉ F, ∀ j, ‖row s x u.val j‖ ≤ printedSmallThreshold m := by
  constructor
  · rintro ⟨f, hf⟩
    have hVan := (hasC0Representative_iff_tendsto_cofinite
      (fun u : LevelNode s (α := α) δ ↦ f u)).mp ⟨f, fun _ ↦ rfl⟩
    refine ⟨?_, ?_⟩
    · intro u
      have h := (OnePoint.continuous_iff_from_nat (f u)).mp (f u).continuous
      exact ⟨f u ∞, by simpa only [hf, rowFunction_nat] using h⟩
    · intro m
      obtain ⟨F, hF⟩ := (tendsto_cofinite_zero_iff_printedThresholds _).mp hVan m
      refine ⟨F, fun u hu j ↦ ?_⟩
      have hj := (convergentRow_norm_le_iff (f u) _).mp (hF u hu) j
      simpa only [hf, rowFunction_nat] using hj
  · rintro ⟨hConv, hSmall⟩
    have hLim (u : LevelNode s (α := α) δ) :
        Tendsto (row s x u.val) atTop (𝓝 (nodeValue s x u.val)) := by
      obtain ⟨z, hz⟩ := hConv u
      exact row_tendsto_nodeValue_of_tendsto s x u.val hz
    let g (u : LevelNode s (α := α) δ) : C(OnePoint ℕ, Z) :=
      OnePoint.continuousMapMkNat (row s x u.val) (nodeValue s x u.val) (hLim u)
    have hg : HasC0Representative g := by
      apply (hasC0Representative_iff_tendsto_cofinite g).mpr
      apply (tendsto_cofinite_zero_iff_printedThresholds g).mpr
      intro m
      obtain ⟨F, hF⟩ := hSmall m
      exact ⟨F, fun u hu ↦ (convergentRow_norm_le_iff (g u) _).mpr (hF u hu)⟩
    obtain ⟨f, hf⟩ := hg
    refine ⟨f, fun u t ↦ ?_⟩
    rw [hf u]
    exact OnePoint.rec rfl (fun _ ↦ rfl) t

/-- The literal relative carrier of the actual weighted Banach stage in the
projective predecessor space. -/
def printedRelativeStage (γ : CountableOrdinal) : Set (beforeSpace s (Z := Z) (α := α) γ.val) :=
  {x | x.val ∈ treeCarrier s γ.val}

theorem continuous_beforeNodeValue (u : s.Node α) (hu : (s.level u).val < γ.val) :
    @Continuous (beforeSpace s (Z := Z) (α := α) γ.val) Z
      (beforeTopology s γ.val) inferInstance (fun x ↦ nodeValue s x.val u) := by
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  let δ : CofinalSystem.LowerRank γ := ⟨(s.level u).val, hu⟩
  let : TopologicalSpace (treeSpace s (Z := Z) (α := α) δ.val) := treeTopology s δ.val
  exact (continuous_nodeValue s u le_rfl).comp (continuous_beforeInclusion s δ)

theorem continuous_beforePrintedRow (hγ : 0 < γ.val) (u : LevelNode s (α := α) γ.val) (j : ℕ) :
    @Continuous (beforeSpace s (Z := Z) (α := α) γ.val) Z
      (beforeTopology s γ.val) inferInstance (fun x ↦ row s x.val u.val j) := by
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  by_cases hu : (s.level u.val).val = 0
  · let l : s.Leaf α := ⟨u.val, hu⟩
    have h : (s.level l.val).val < γ.val := by simpa only [l, hu] using hγ
    have hRow (x : beforeSpace s (Z := Z) (α := α) γ.val) :
        row s x.val u.val j = nodeValue s x.val l.val :=
      (row_leaf s x.val l j).trans (nodeValue_leaf s x.val l).symm
    simp_rw [hRow]
    exact continuous_beforeNodeValue (Z := Z) s l.val h
  · have h : (s.level (s.child u.val hu j)).val < γ.val :=
      (s.child_lt u.val hu j).trans_le u.property
    simp_rw [row_positive s _ _ hu]
    exact (continuous_beforeNodeValue (Z := Z) s _ h).const_smul (weight j)

theorem continuous_beforePrintedCrossing (p : Crossing s (α := α) γ.val) :
    @Continuous (beforeSpace s (Z := Z) (α := α) γ.val) Z
      (beforeTopology s γ.val) inferInstance (fun x ↦ crossingValue s x.val p) := by
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  have h : (s.level (s.child p.val.1 (crossing_parent_positive s p) p.val.2)).val < γ.val := by
    simpa only [s.level_child] using p.property.1
  exact continuous_const.smul (continuous_beforeNodeValue (Z := Z) s _ h)

/-- The upper half of the exact printed relative complexity assertion. -/
theorem printedRelativeStage_isPi_three [CompleteSpace Z] (hγ : 0 < γ.val) :
    @IsPi (beforeSpace s (Z := Z) (α := α) γ.val) (beforeTopology s γ.val) 3
      (printedRelativeStage (Z := Z) (α := α) s γ) := by
  let X := beforeSpace s (Z := Z) (α := α) γ.val
  let : TopologicalSpace X := beforeTopology s γ.val
  let r (x : X) (u : LevelNode s (α := α) γ.val) (j : ℕ) := row s x.val u.val j
  let q (x : X) (p : Crossing s (α := α) γ.val) (_ : Unit) := crossingValue s x.val p
  have hR (u : LevelNode s (α := α) γ.val) (j : ℕ) :
      Continuous (fun x ↦ r x u j) := continuous_beforePrintedRow s hγ u j
  have hQ (p : Crossing s (α := α) γ.val) (j : Unit) :
      Continuous (fun x ↦ q x p j) := continuous_beforePrintedCrossing s p
  let A : Set X := ⋂ u, {x | ∃ z, Tendsto (r x u) atTop (𝓝 z)}
  let B : Set X := {x | ∀ m : ℕ, ∃ F : Finset (LevelNode s (α := α) γ.val),
      ∀ u ∉ F, ∀ j, ‖r x u j‖ ≤ printedSmallThreshold m}
  let C : Set X := {x | ∀ m : ℕ, ∃ F : Finset (Crossing s (α := α) γ.val),
      ∀ p ∉ F, ∀ j, ‖q x p j‖ ≤ printedSmallThreshold m}
  have hA : IsPi X 3 A := isPi_three_countableInter _ fun u ↦
    isPi_three_convergent_sequence (hR u)
  have hB : IsPi X 3 B := isPi_three_printedUniformSmall r hR
  have hC : IsPi X 3 C := isPi_three_printedUniformSmall q hQ
  have hSet : printedRelativeStage (Z := Z) (α := α) s γ = (A ∩ B) ∩ C := by
    ext x
    change x.val ∈ treeCarrier s γ.val ↔ _
    rw [mem_treeCarrier_iff, and_iff_right x.property, CurrentCondition, if_neg (ne_of_gt hγ)]
    rw [printedRowCondition_iff, CrossingCondition, hasC0Representative_iff_tendsto_cofinite,
      tendsto_cofinite_zero_iff_printedThresholds]
    simp only [A, B, C, r, q, mem_inter_iff, mem_iInter, forall_const] <;> rfl
  rw [hSet]
  exact (hA.inter_of_pos (by norm_num) hB).inter_of_pos (by norm_num) hC

end

end Papers.ComplexityPolishSubgroups20261115.BanachTree
