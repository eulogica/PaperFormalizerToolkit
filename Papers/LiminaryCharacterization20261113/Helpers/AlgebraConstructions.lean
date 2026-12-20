module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Papers.LiminaryCharacterization20261113.Helpers.IdealSpectrumCorrespondence
public import Toolkit.Foundations.Operator.CompactOperators

/-! # Concrete algebra constructions used by the paper

The dependent c₀-sum is the closed subalgebra of bounded sections whose norms vanish at
infinity. Compact operators are a non-unital star subalgebra of the bounded operators.
-/

@[expose] public section

universe u v

namespace Papers.LiminaryCharacterization20261113

open Set Filter
open scoped Topology ENNReal

/-- A [bundled complex C*-algebra](goal) is a type in a fixed universe together with a
possibly non-unital complex C*-algebra structure on that type. -/
def BundledCStar := Σ A : Type u, NonUnitalCStarAlgebra A

/-- For [a bundled complex C*-algebra](hyp:B), the [C*-algebra structure on its underlying
type](goal) is the structure stored in the bundle. -/
noncomputable instance bundledCStarInstance (B : BundledCStar.{u}) :
    NonUnitalCStarAlgebra B.1 := B.2

variable {ι : Type u} (D : ι → Type v) [∀ i, NonUnitalCStarAlgebra (D i)]

/-- For [an indexed family of complex C*-algebras](hyp:D) and [a bounded section of that
family](hyp:x), [vanishing at infinity](goal) means that, for every positive tolerance,
only finitely many coordinates have norm at least that tolerance. -/
def VanishesAtInfinity (x : lp D ∞) : Prop :=
  Tendsto (fun i ↦ ‖x i‖) cofinite (𝓝 0)

-- @node: c0_stability
/-- For an indexed family of complex C*-algebras, [the zero section vanishes at
infinity, and bounded sections vanishing at infinity remain so under addition,
multiplication, complex scalar multiplication, and adjoints](goal). -/
lemma c0_stability :
    VanishesAtInfinity D 0 ∧
    (∀ x y : lp D ∞, VanishesAtInfinity D x → VanishesAtInfinity D y →
      VanishesAtInfinity D (x + y)) ∧
    (∀ x y : lp D ∞, VanishesAtInfinity D x → VanishesAtInfinity D y →
      VanishesAtInfinity D (x * y)) ∧
    (∀ (c : ℂ) (x : lp D ∞), VanishesAtInfinity D x →
      VanishesAtInfinity D (c • x)) ∧
    (∀ x : lp D ∞, VanishesAtInfinity D x → VanishesAtInfinity D (star x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [VanishesAtInfinity] using
      (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℝ)) cofinite (𝓝 0))
  · intro x y hx hy
    apply squeeze_zero (fun i ↦ norm_nonneg ((x + y) i))
      (fun i ↦ norm_add_le (x i) (y i))
    simpa only [add_zero] using hx.add hy
  · intro x y hx hy
    apply squeeze_zero (fun i ↦ norm_nonneg ((x * y) i))
      (fun i ↦ norm_mul_le (x i) (y i))
    simpa only [mul_zero] using hx.mul hy
  · intro c x hx
    have h := hx.const_mul ‖c‖
    simpa [VanishesAtInfinity, lp.coeFn_smul, norm_smul] using h
  · intro x hx
    simpa [VanishesAtInfinity, lp.star_apply] using hx

/-- For [an indexed family of complex C*-algebras](hyp:D), the [c₀ direct sum](goal) is the
star subalgebra of bounded sections whose coordinate norms vanish at infinity. -/
noncomputable def c0Sum : NonUnitalStarSubalgebra ℂ (lp D ∞) where
  carrier := {x | VanishesAtInfinity D x}
  zero_mem' := (c0_stability D).1
  add_mem' := (c0_stability D).2.1 _ _
  mul_mem' := (c0_stability D).2.2.1 _ _
  smul_mem' := (c0_stability D).2.2.2.1
  star_mem' := (c0_stability D).2.2.2.2 _

-- @node: c0Sum_isClosed
/-- For an indexed family of complex C*-algebras, [the sections vanishing at
infinity form a closed subset of the bounded sections in the supremum norm](goal). -/
lemma c0Sum_isClosed : IsClosed (c0Sum D : Set (lp D ∞)) := by
  apply isClosed_of_closure_subset
  intro x hx
  change Tendsto (fun i ↦ ‖x i‖) cofinite (𝓝 0)
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Eventually.of_forall fun i ↦ hr.trans_le (norm_nonneg (x i))
  · intro ε hε
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (by positivity)
    have hy0 : Tendsto (fun i ↦ ‖y i‖) cofinite (𝓝 0) := hy
    filter_upwards [(tendsto_order.mp hy0).2 (ε / 2) (by positivity)] with i hi
    have hdiff : ‖x i - y i‖ < ε / 2 :=
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) i).trans_lt
        (by simpa only [dist_eq_norm] using hxy)
    calc
      ‖x i‖ ≤ ‖x i - y i‖ + ‖y i‖ := by simpa only [add_comm] using norm_le_insert' (x i) (y i)
      _ < ε / 2 + ε / 2 := add_lt_add hdiff hi
      _ = ε := by ring

/-- For [an indexed family of complex C*-algebras](hyp:D), the [complex C*-algebra structure
on its c₀ direct sum](goal) is inherited from the bounded sections, using closedness of the
sections vanishing at infinity. -/
noncomputable instance c0SumCStar : NonUnitalCStarAlgebra (c0Sum D) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ (h_closed := c0Sum_isClosed D)

variable {D}

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


/-- For [a complex Hilbert space](hyp:H), the [algebra of compact operators](goal) is the
star subalgebra of bounded linear operators consisting of the compact operators. -/
noncomputable def compactOperators (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | IsCompactOperator T}
  zero_mem' := isCompactOperator_zero
  add_mem' := fun hT hS ↦ hT.add hS
  mul_mem' := fun _ hS ↦ hS.clm_comp _
  smul_mem' := fun c _ hT ↦ hT.smul c
  star_mem' := fun hT ↦ Toolkit.Foundations.Operator.IsCompactOperator.star _ hT

/-- For [a complex Hilbert space](hyp:H), the [complex C*-algebra structure on its compact
operators](goal) is inherited from bounded linear operators, using closedness of the compact
operators in the operator norm. -/
noncomputable instance compactOperatorsCStar : NonUnitalCStarAlgebra (compactOperators H) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _
    (h_closed := isClosed_setOfPred_isCompactOperator)

/-- The [standard complex Hilbert space](goal) consists of square-summable sequences of
complex numbers indexed by the natural numbers. -/
noncomputable abbrev StandardHilbert := lp (fun _ : ℕ ↦ ℂ) 2

-- @env: S4
/-- The [standard compact-operator algebra](goal) is the algebra of compact operators on
the Hilbert space of square-summable complex sequences indexed by the natural numbers. -/
noncomputable abbrev K := compactOperators StandardHilbert
  -- @realizes \K(compact operators on l² of positive integers)

-- @env: S4
variable (X : Type u) [TopologicalSpace X]

open scoped ZeroAtInfty
/-- For [a topological space](hyp:X), the [algebra of scalar-valued functions vanishing at
infinity](goal) consists of continuous complex-valued functions for which, at every positive
tolerance, the set where the absolute value is at least that tolerance is compact. -/
abbrev ScalarFunctions := C₀(X, ℂ)
  -- @realizes C_0(X)(complex continuous functions vanishing at infinity)
/-- For [a topological space](hyp:X), the [algebra of compact-operator fields vanishing at
infinity](goal) consists of continuous functions into the standard compact-operator algebra
for which, at every positive tolerance, the set where the operator norm is at least that
tolerance is compact. -/
abbrev CompactOperatorFields := C₀(X, K)

end Papers.LiminaryCharacterization20261113
