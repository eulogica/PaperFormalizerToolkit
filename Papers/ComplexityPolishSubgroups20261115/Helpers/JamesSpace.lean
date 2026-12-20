module

public import Mathlib.Topology.Instances.PNat
public import Mathlib.Data.PNat.Order
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!+# The actual cyclic James sequence carrier

Source: R.C.James, PNAS37(1951),174--177, formula(1) on printedp175.
The index sets are strictly increasing positive-integer paths of length at least2.
Each block includes its closing last-to-first difference, exactly as in that source.
The sequence carrier is c0 with a bounded family of these Euclidean block norms.

This is development in the workspace. The exact James norm and completeness are proved
below. Separability and dual/bidual infrastructure remain separate obligations; no
Toolkit installation or whole-draft completion follows from this source file alone.
No placeholder instance, opaque postulate or published-source axiom occurs here.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.James

open Set
open scoped ZeroAtInfty ENNReal Topology

noncomputable section

/-- Positive-index real sequences tending to zero, with their ordinary sup norm. -/
abbrev C0Real := C₀(ℕ+, ℝ)

/-- All finite increasing paths used in James's cyclic norm, with length at least two. -/
structure Path where
  extraLength : ℕ
  indices : Fin (extraLength + 2) → ℕ+
  increasing : StrictMono indices

/-- The cyclic successor returns from the last entry to the first entry. -/
def Path.next (p : Path) (i : Fin (p.extraLength + 2)) : Fin (p.extraLength + 2) :=
  ⟨(i.val + 1) % (p.extraLength + 2), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

/-- The finite Euclidean space in which one cyclic difference block lives. -/
abbrev Block (p : Path) := EuclideanSpace ℝ (Fin (p.extraLength + 2))

/-- Literal cyclic differences as a linear map. In particular its last coordinate is the
closing difference, not zero and not omitted. -/
def cyclicBlock (p : Path) : C0Real →ₗ[ℝ] Block p where
  toFun x := WithLp.toLp 2 (fun i ↦ x (p.indices i) - x (p.indices (p.next i)))
  map_add' x y := by
    ext i
    change (x (p.indices i) + y (p.indices i)) -
        (x (p.indices (p.next i)) + y (p.indices (p.next i))) =
      (x (p.indices i) - x (p.indices (p.next i))) +
        (y (p.indices i) - y (p.indices (p.next i)))
    abel
  map_smul' r x := by
    ext i
    change r * x (p.indices i) - r * x (p.indices (p.next i)) =
      r * (x (p.indices i) - x (p.indices (p.next i)))
    exact (mul_sub r _ _).symm

/-- The finite block norm is exactly the sum of squares of the cyclic differences. -/
theorem cyclicBlock_norm_sq (p : Path) (x : C0Real) :
    ‖cyclicBlock p x‖ ^ 2 =
      ∑ i, (x (p.indices i) - x (p.indices (p.next i))) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Boundedness of every cyclic block norm is precisely membership in the ambient lp∞. -/
theorem cyclic_blocks_bounded_iff (x : C0Real) :
    Memℓp (fun p ↦ cyclicBlock p x) ∞ ↔
      ∃ M : ℝ, ∀ p, ‖cyclicBlock p x‖ ≤ M := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := memℓp_infty_iff.mp h
    exact ⟨M, fun p ↦ hM (mem_range_self p)⟩
  · rintro ⟨M, hM⟩
    apply memℓp_infty
    refine ⟨M, ?_⟩
    rintro y ⟨p, rfl⟩
    exact hM p

/-- The exact sequence carrier: real c0 sequences of finite cyclic James variation.
Its inherited sup norm is not declared to be the James norm; that construction is separate. -/
def boundedCyclicSequences : Submodule ℝ C0Real where
  carrier := {x | Memℓp (fun p ↦ cyclicBlock p x) ∞}
  zero_mem' := by
    change Memℓp (fun p ↦ cyclicBlock p 0) ∞
    have he : (fun p ↦ cyclicBlock p (0 : C0Real)) = (0 : ∀ p, Block p) := by
      funext p
      exact map_zero (cyclicBlock p)
    rw [he]
    exact zero_memℓp
  add_mem' := by
    intro x y hx hy
    change Memℓp (fun p ↦ cyclicBlock p x) ∞ at hx
    change Memℓp (fun p ↦ cyclicBlock p y) ∞ at hy
    change Memℓp (fun p ↦ cyclicBlock p (x + y)) ∞
    have he : (fun p ↦ cyclicBlock p (x + y)) =
        (fun p ↦ cyclicBlock p x) + (fun p ↦ cyclicBlock p y) := by
      funext p
      exact map_add (cyclicBlock p) x y
    rw [he]
    exact hx.add hy
  smul_mem' := by
    intro r x hx
    change Memℓp (fun p ↦ cyclicBlock p x) ∞ at hx
    change Memℓp (fun p ↦ cyclicBlock p (r • x)) ∞
    have he : (fun p ↦ cyclicBlock p (r • x)) = r • (fun p ↦ cyclicBlock p x) := by
      funext p
      exact map_smul (cyclicBlock p) r x
    rw [he]
    exact hx.const_smul r

theorem mem_boundedCyclicSequences_iff (x : C0Real) :
    x ∈ boundedCyclicSequences ↔ ∃ M : ℝ, ∀ p, ‖cyclicBlock p x‖ ≤ M := by
  change Memℓp (fun p ↦ cyclicBlock p x) ∞ ↔ _
  exact cyclic_blocks_bounded_iff x

/-- The actual Banach space of uniformly bounded cyclic block vectors. -/
abbrev BlockFamily := lp Block ∞

/-- The usual isometric inclusion of c0 into bounded continuous functions. -/
def c0ToBounded : C0Real →L[ℝ] BoundedContinuousFunction ℕ+ ℝ where
  toFun := ZeroAtInftyContinuousMap.toBCF
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ZeroAtInftyContinuousMap.isometry_toBCF.continuous

def c0Eval (n : ℕ+) : C0Real →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ n).comp c0ToBounded

/-- Every fixed finite cyclic block is continuous for the ordinary c0 norm. -/
def cyclicBlockCLM (p : Path) : C0Real →L[ℝ] Block p :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (p.extraLength + 2) ↦ ℝ)).symm
    |>.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ c0Eval (p.indices i) - c0Eval (p.indices (p.next i)))

theorem cyclicBlockCLM_apply (p : Path) (x : C0Real) :
    cyclicBlockCLM p x = cyclicBlock p x := by
  ext i
  rfl

/-- A graph point retains both the actual c0 sequence and its bounded cyclic-block family.
The inherited norm here is the graph max norm; its exact equality to James's cyclic norm
is proved below using a late small coordinate of the null sequence. -/
def cyclicGraph : Submodule ℝ (C0Real × BlockFamily) where
  carrier := {q | ∀ p, cyclicBlockCLM p q.1 = q.2 p}
  zero_mem' := by
    change ∀ p, cyclicBlockCLM p 0 = 0
    intro p
    exact map_zero (cyclicBlockCLM p)
  add_mem' := by
    intro q r hq hr
    change ∀ p, cyclicBlockCLM p q.1 = q.2 p at hq
    change ∀ p, cyclicBlockCLM p r.1 = r.2 p at hr
    change ∀ p, cyclicBlockCLM p (q.1 + r.1) = q.2 p + r.2 p
    intro p
    rw [map_add, hq p, hr p]
  smul_mem' := by
    intro a q hq
    change ∀ p, cyclicBlockCLM p q.1 = q.2 p at hq
    change ∀ p, cyclicBlockCLM p (a • q.1) = a • q.2 p
    intro p
    rw [map_smul, hq p]

theorem cyclicGraph_closed : IsClosed (cyclicGraph : Set (C0Real × BlockFamily)) := by
  have he : (cyclicGraph : Set (C0Real × BlockFamily)) =
      ⋂ p, {q | cyclicBlockCLM p q.1 = q.2 p} := by
    ext q
    change (∀ p, cyclicBlockCLM p q.1 = q.2 p) ↔ _
    simp only [mem_ofPred_eq, mem_iInter]
  rw [he]
  apply isClosed_iInter
  intro p
  exact isClosed_eq ((cyclicBlockCLM p).continuous.comp continuous_fst)
    ((lp.evalCLM ℝ Block ∞ p).continuous.comp continuous_snd)

/-- Closedness proves completeness of the actual graph space, with no source postulate. -/
instance cyclicGraph_complete : CompleteSpace cyclicGraph :=
  cyclicGraph_closed.completeSpace_coe

/-- The literal c0 sequence carrier with finite cyclic bound. The graph norm is transported
below; equality with the source supremum norm is established by james_norm_source_formula. -/
def JamesSpace : Type := boundedCyclicSequences

instance : AddCommGroup JamesSpace := inferInstanceAs (AddCommGroup boundedCyclicSequences)
instance : Module ℝ JamesSpace := inferInstanceAs (Module ℝ boundedCyclicSequences)

def sequence (x : JamesSpace) : C0Real := (show boundedCyclicSequences from x).val

def blocks (x : JamesSpace) : BlockFamily :=
  ⟨fun p ↦ cyclicBlock p (sequence x), (show boundedCyclicSequences from x).property⟩

def toGraph (x : JamesSpace) : cyclicGraph :=
  ⟨(sequence x, blocks x), by
    change ∀ p, cyclicBlockCLM p (sequence x) = cyclicBlock p (sequence x)
    exact fun p ↦ cyclicBlockCLM_apply p (sequence x)⟩

theorem toGraph_injective : Function.Injective toGraph := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun q : cyclicGraph ↦ q.val.1) h

theorem toGraph_surjective : Function.Surjective toGraph := by
  intro q
  have hq : ∀ p, cyclicBlockCLM p q.val.1 = q.val.2 p := q.property
  have he : (fun p ↦ cyclicBlock p q.val.1) = (fun p ↦ q.val.2 p) := by
    funext p
    exact (cyclicBlockCLM_apply p q.val.1).symm.trans (hq p)
  have hm : Memℓp (fun p ↦ cyclicBlock p q.val.1) ∞ := by
    rw [he]
    exact q.val.2.property
  let x : JamesSpace := (⟨q.val.1, hm⟩ : boundedCyclicSequences)
  refine ⟨x, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply lp.ext
    exact he

def toGraphLinear : JamesSpace →ₗ[ℝ] cyclicGraph where
  toFun := toGraph
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply lp.ext
      funext p
      exact map_add (cyclicBlock p) (sequence x) (sequence y)
  map_smul' r x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply lp.ext
      funext p
      exact map_smul (cyclicBlock p) r (sequence x)

instance jamesNormedAddCommGroup : NormedAddCommGroup JamesSpace :=
  NormedAddCommGroup.induced _ _ toGraphLinear.toAddMonoidHom toGraph_injective

instance jamesNormedSpace : NormedSpace ℝ JamesSpace :=
  NormedSpace.induced ℝ JamesSpace cyclicGraph toGraphLinear

theorem toGraph_isometry : Isometry toGraph := by
  apply Isometry.of_dist_eq
  intro x y
  rfl

instance jamesCompleteSpace : CompleteSpace JamesSpace := by
  apply (completeSpace_iff_isComplete_range toGraph_isometry.isUniformInducing).mpr
  rw [Set.range_eq_univ.mpr toGraph_surjective]
  exact isComplete_univ

/-- A two-point increasing path, with both cyclic differences retained. -/
def pairPath (p q : ℕ+) (hpq : p < q) : Path where
  extraLength := 0
  indices := fun i ↦ if i = 0 then p else q
  increasing := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

theorem pairPath_norm_sq (p q : ℕ+) (hpq : p < q) (x : C0Real) :
    ‖cyclicBlock (pairPath p q hpq) x‖ ^ 2 = 2 * (x p - x q) ^ 2 := by
  rw [cyclicBlock_norm_sq]
  change (∑ i : Fin 2, (x (if i = 0 then p else q) -
    x (if (pairPath p q hpq).next i = 0 then p else q)) ^ 2) = _
  rw [Fin.sum_univ_two]
  norm_num [pairPath, Path.next]
  ring

/-- A c0 sequence tends to zero along increasing positive integer indices. -/
theorem sequence_tendsto_atTop (x : C0Real) :
    Filter.Tendsto x Filter.atTop (𝓝 0) := by
  apply (zero_at_infty x).mono_left
  rw [Filter.cocompact_eq_cofinite]
  exact Filter.atTop_le_cofinite

/-- The two-point cyclic block controls each coordinate, using a sufficiently late small
coordinate of the null sequence. The factor is exact: 2(3/4)² is larger than one. -/
theorem coordinate_le_blocks (x : JamesSpace) (p : ℕ+) :
    |sequence x p| ≤ ‖blocks x‖ := by
  by_cases hz : sequence x p = 0
  · simpa only [hz, abs_zero] using norm_nonneg (blocks x)
  have ha : 0 < |sequence x p| := abs_pos.mpr hz
  have he : ∀ᶠ q in Filter.atTop,
      dist (sequence x q) 0 < |sequence x p| / 4 :=
    Metric.tendsto_nhds.mp (sequence_tendsto_atTop (sequence x)) _ (by positivity)
  obtain ⟨q, hpq, hq⟩ := ((Filter.eventually_gt_atTop p).and he).exists
  rw [Real.dist_eq, sub_zero] at hq
  have htri : |sequence x p| ≤ |sequence x p - sequence x q| + |sequence x q| := by
    calc
      |sequence x p| = |(sequence x p - sequence x q) + sequence x q| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hd : 3 * |sequence x p| / 4 ≤ |sequence x p - sequence x q| := by linarith
  have hs : (3 * |sequence x p| / 4) ^ 2 ≤ |sequence x p - sequence x q| ^ 2 :=
    (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 hd
  have hn : |sequence x p| ≤ ‖cyclicBlock (pairPath p q hpq) (sequence x)‖ := by
    apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [pairPath_norm_sq]
    rw [sq_abs] at hs
    nlinarith [sq_nonneg |sequence x p|]
  exact hn.trans (lp.norm_apply_le_norm ENNReal.top_ne_zero (blocks x) (pairPath p q hpq))

/-- The ordinary c0 supremum norm is bounded by the cyclic-block supremum. -/
theorem sequence_norm_le_blocks (x : JamesSpace) : ‖sequence x‖ ≤ ‖blocks x‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
  intro p
  exact coordinate_le_blocks x p

/-- The transported graph norm is exactly the cyclic James norm, with no extra max term. -/
theorem james_norm_eq_blocks (x : JamesSpace) : ‖x‖ = ‖blocks x‖ := by
  change max ‖sequence x‖ ‖blocks x‖ = ‖blocks x‖
  exact max_eq_right (sequence_norm_le_blocks x)

/-- Literal source formula: the supremum of all finite cyclic Euclidean block norms. -/
theorem james_norm_eq_iSup (x : JamesSpace) :
    ‖x‖ = ⨆ p, ‖cyclicBlock p (sequence x)‖ := by
  rw [james_norm_eq_blocks, lp.norm_eq_ciSup]
  rfl

#print axioms pairPath_norm_sq
#print axioms sequence_tendsto_atTop
#print axioms coordinate_le_blocks
#print axioms sequence_norm_le_blocks
#print axioms james_norm_eq_blocks
#print axioms james_norm_eq_iSup

#print axioms jamesNormedSpace

/-- On positive integers the cofinite and increasing-index filters coincide. -/
theorem pnat_cofinite_eq_atTop : (Filter.cofinite : Filter ℕ+) = Filter.atTop := by
  refine le_antisymm ?_ Filter.atTop_le_cofinite
  intro s hs
  obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp hs
  apply Filter.mem_cofinite.mpr
  have hfin : {n : ℕ+ | (n : ℕ) < (a : ℕ)}.Finite :=
    (Set.finite_Iio (a : ℕ)).preimage PNat.coe_injective.injOn
  apply hfin.subset
  intro n hn
  exact not_le.mp (fun h ↦ hn (ha n h))

/-- Any ordinary real null sequence on positive integers is an actual c0 function. -/
def fromNullSequence (x : ℕ+ → ℝ) (hx : Filter.Tendsto x Filter.atTop (𝓝 0)) : C0Real where
  toFun := x
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    simpa only [Filter.cocompact_eq_cofinite, pnat_cofinite_eq_atTop] using hx

theorem fromNullSequence_apply (x : ℕ+ → ℝ)
    (hx : Filter.Tendsto x Filter.atTop (𝓝 0)) (n : ℕ+) : fromNullSequence x hx n = x n := rfl

/-- The finite block formula applied directly to a sequence, without any bundled topology. -/
def rawCyclicBlock (p : Path) (x : ℕ+ → ℝ) : Block p :=
  WithLp.toLp 2 (fun i ↦ x (p.indices i) - x (p.indices (p.next i)))

/-- The literal source carrier: null sequences with a finite uniform cyclic-block bound. -/
def ClassicalSequences :=
  {x : ℕ+ → ℝ // Filter.Tendsto x Filter.atTop (𝓝 0) ∧
    ∃ M : ℝ, ∀ p, ‖rawCyclicBlock p x‖ ≤ M}

def toClassicalSequence (x : JamesSpace) : ClassicalSequences :=
  ⟨sequence x, sequence_tendsto_atTop (sequence x),
    (mem_boundedCyclicSequences_iff (sequence x)).mp
      (show boundedCyclicSequences from x).property⟩

def ofClassicalSequence (x : ClassicalSequences) : JamesSpace :=
  (⟨fromNullSequence x.val x.property.1,
    (mem_boundedCyclicSequences_iff _).mpr x.property.2⟩ : boundedCyclicSequences)

/-- A checked representation bridge, not a new assumption on the classical carrier. -/
def classicalSequenceEquiv : JamesSpace ≃ ClassicalSequences where
  toFun := toClassicalSequence
  invFun := ofClassicalSequence
  left_inv x := by
    apply Subtype.ext
    ext n
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl

theorem cyclicBlock_norm_eq_sqrt (p : Path) (x : C0Real) :
    ‖cyclicBlock p x‖ =
      Real.sqrt (∑ i, (x (p.indices i) - x (p.indices (p.next i))) ^ 2) := by
  rw [← cyclicBlock_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem james_norm_source_formula (x : JamesSpace) :
    ‖x‖ = ⨆ p : Path, Real.sqrt
      (∑ i, (sequence x (p.indices i) - sequence x (p.indices (p.next i))) ^ 2) := by
  rw [james_norm_eq_iSup]
  congr 1
  funext p
  exact cyclicBlock_norm_eq_sqrt p (sequence x)

#print axioms pnat_cofinite_eq_atTop
#print axioms classicalSequenceEquiv
#print axioms james_norm_source_formula


/-- The actual sequence inclusion is bounded for the cyclic James norm. -/
def sequenceLinear : JamesSpace →ₗ[ℝ] C0Real where
  toFun := sequence
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sequenceCLM : JamesSpace →L[ℝ] C0Real :=
  sequenceLinear.mkContinuous 1 (by
    intro x
    rw [one_mul, james_norm_eq_blocks]
    exact sequence_norm_le_blocks x)

/-- The genuine continuous coordinate functional on the constructed James space. -/
def coordinateFunctional (n : ℕ+) : StrongDual ℝ JamesSpace :=
  (c0Eval n).comp sequenceCLM

theorem coordinateFunctional_apply (n : ℕ+) (x : JamesSpace) :
    coordinateFunctional n x = sequence x n := rfl

#print axioms sequenceCLM
#print axioms coordinateFunctional_apply
set_option pp.explicit true in
#check james_norm_source_formula
set_option pp.explicit true in
#check classicalSequenceEquiv
set_option pp.explicit true in
#check jamesNormedSpace
set_option pp.explicit true in
#check jamesCompleteSpace

#check Path
#check cyclicBlock
#check boundedCyclicSequences
#print axioms cyclicBlock_norm_sq
#print axioms cyclic_blocks_bounded_iff
#print axioms mem_boundedCyclicSequences_iff
#check cyclicGraph
#print axioms cyclicBlockCLM_apply
#print axioms cyclicGraph_closed
#print axioms cyclicGraph_complete
#check JamesSpace
#print axioms toGraph_surjective
#print axioms toGraph_isometry
#print axioms jamesCompleteSpace

end

end Papers.ComplexityPolishSubgroups20261115.James
