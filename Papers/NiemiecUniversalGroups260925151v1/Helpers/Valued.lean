module

public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Completion
public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.GroupTheory.OrderOfElement

/-! Values, their induced metrics and completions, and the paper's valued-group classes. -/

@[expose] public section

set_option linter.unusedVariables false
set_option warn.classDefReducibility false

set_option linter.style.openClassical false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open Filter TopologicalSpace
open scoped Topology ENNReal NNReal

-- @env: S1
variable (G : Type u) [AddCommGroup G] -- @realizes G(Abelian carrier)
variable (p : AddGroupNorm G) -- @realizes p(nonnegative group value)

-- @node: def:value
/-- A [value](goal) on a group is a nonnegative, symmetric, subadditive function that vanishes
exactly at zero.
@realizes p(semivalue: nonnegative, zero-preserving, symmetric and subadditive; -/
abbrev Value := AddGroupNorm

/-- On [a group A](hyp:A), a [semivalue](goal) is a nonnegative, symmetric, subadditive
function that vanishes at zero, but may also vanish elsewhere.

@realizes p(semivalue: nonnegative, zero-preserving, symmetric and subadditive;
no zero-separation requirement) -/
abbrev Semivalue (A : Type*) [AddGroup A] := AddGroupSeminorm A

/-- For [an abelian group G](hyp:G) and [a value p on it](hyp:p), the
[separate valued carrier](goal) is the same underlying group, distinguished by its value.
@realizes d_p(the induced invariant metric; distance agrees with p(x-y)) -/
def WithValue (p : AddGroupNorm G) := G

/-- For [an abelian group G](hyp:G) with [value p](hyp:p), the separate valued carrier
inherits [the abelian group operations of G](goal).
@realizes \widehat{(G,p)}(Hausdorff uniform completion for the p metric) -/
instance (p : AddGroupNorm G) : AddCommGroup (WithValue G p) :=
  inferInstanceAs (AddCommGroup G)

/-- For [an abelian group G](hyp:G) with [value p](hyp:p), the separate valued carrier
has [a normed abelian group structure whose norm is p](goal).
@realizes \mathcal{O}_0(pointwise sublinear growth; no separability restriction) -/
instance (p : AddGroupNorm G) : NormedAddCommGroup (WithValue G p) :=
  p.toNormedAddCommGroup

-- @node: def:metric-from-value
/-- For [an abelian group G](hyp:G) with [value p](hyp:p), the [induced metric](goal)
measures the distance between two elements by the value of their difference.

@realizes d_p(the induced invariant metric; distance agrees with p(x-y))
@realizes \mathfrak{G}(separability in the topology induced by the actual value) -/
def valueMetric : MetricSpace (WithValue G p) := inferInstance

-- @node: valueMetric_dist
/-- [The distance between two elements of a valued abelian group equals the value of their
difference](goal).
@realizes r(allowed diameter parameters exactly one and infinity) -/
lemma valueMetric_dist (x y : WithValue G p) : dist x y = p (x - y) := by
  rw [dist_eq_norm]
  rfl

-- @node: def:completion
/-- For [an abelian group G](hyp:G) with [value p](hyp:p), its [valued completion](goal)
is the Hausdorff uniform completion for the metric induced by p.

@realizes \widehat{(G,p)}(Hausdorff uniform completion for the p metric)
@realizes N(zero or at least two; zero has no annihilator restriction) -/
abbrev valuedCompletion := UniformSpace.Completion (WithValue G p)

-- @node: def:class-o-zero
/-- @realizes \mathcal{O}_0(pointwise sublinear growth; no separability restriction) -/
structure ClassOZero : Prop where
  sublinear : ∀ x : G, -- @realizes \mathcal{O}_0(sublinear growth at every element)
    Tendsto (fun n : ℕ ↦ p (n • x) / (n : ℝ)) atTop (𝓝 0) -- @realizes n(limit index)

-- @node: def:separable-valued-abelian-groups
/-- @realizes \mathfrak{G}(separability in the topology induced by the actual value)
@realizes \G_r(N)(the designated carrier family; no properties assumed as data) -/
structure SeparableValuedAbelian : Prop where
  separable : SeparableSpace (WithValue G p) -- @realizes \mathfrak{G}(separable p-metric)

-- @node: def:valued-group-classes-zero
/-- For [an abelian group G](hyp:G) with [value p](hyp:p) and [diameter parameter r](hyp:r),
[membership in the zero-growth valued group class](goal) requires
[separability in the value metric](step:1), [sublinear growth of values of integer multiples](step:2),
and [values at most one whenever r equals one](step:3). -/
structure ValuedGroupClassZero (r : ℝ≥0∞) : Prop where
  separable : SeparableValuedAbelian G p -- @realizes \mathfrak{G}_r(N)(separability)
  sublinear : ClassOZero G p -- @realizes \mathfrak{G}_r(N)(class O_0)
  bounded : r = 1 → ∀ x : G, p x ≤ 1 -- @realizes \mathfrak{G}_r(N)(bound only at r=1)

-- @node: def:almost-isometry
/-- For [an abelian group G](hyp:G) with [value p](hyp:p), [a target value q](hyp:q),
[a tolerance ε](hyp:ε), and [an additive map u into the target group](hyp:u),
[being an almost isometry](goal) means [ε is positive](step:1), [ε is below one](step:2),
[the target value is at least one minus ε times the source value](step:3), and
[the target value is at most one plus ε times the source value](step:4). -/
structure AlmostIsometry {F : Type v} [AddCommGroup F] (q : AddGroupNorm F)
    (ε : ℝ) (u : G →+ F) : Prop where -- @realizes F(codomain group)
  tolerance_pos : 0 < ε -- @realizes \varepsilon(positive tolerance)
  tolerance_lt_one : ε < 1 -- @realizes \varepsilon(tolerance below one)
  lower : ∀ x, (1 - ε) * p x ≤ q (u x) -- @realizes u(additive map, lower distortion)
  upper : ∀ x, q (u x) ≤ (1 + ε) * p x -- @realizes q(codomain value, upper distortion)

-- @node: def:admissible-set
/-- For [a set Q of nonnegative real numbers](hyp:Q), [admissibility](goal) means
[Q is countable](step:1), [contains zero](step:2), [is dense among nonnegative reals](step:3),
and [is closed under addition](step:4). -/
structure AdmissibleValues (Q : Set ℝ≥0) : Prop where
  countable : Q.Countable -- @realizes Q(countable range set)
  zero_mem : 0 ∈ Q -- @realizes Q(contains zero)
  dense : Dense Q -- @realizes Q(dense among nonnegative reals)
  add_mem : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Q -- @realizes Q(addition closure)

-- @node: def:q-valued-group
/-- For [an abelian group G](hyp:G) with [value p](hyp:p) and
[a set Q of nonnegative real numbers](hyp:Q), [being Q-valued](goal) means
[every value of p belongs to Q](step:1). -/
structure QValued (Q : Set ℝ≥0) : Prop where
  range_mem : ∀ x : G, -- @realizes Q(value range containment, without countability)
    (⟨p x, apply_nonneg p x⟩ : ℝ≥0) ∈ Q

-- @node: ass:niemiec-characterization-r
/-- A [diameter parameter r](hyp:r) is [valid](goal) when it equals one or infinity.

@realizes r(allowed diameter parameters exactly one and infinity) -/
def ValidDiameterParameter (r : ℝ≥0∞) : Prop := r = 1 ∨ r = ∞

-- @node: ass:niemiec-characterization-n
/-- An [exponent parameter N](hyp:N) is [valid](goal) when it is zero or at least two.

@realizes N(zero or at least two; zero has no annihilator restriction) -/
def ValidExponentParameter (N : ℕ) : Prop := N = 0 ∨ 2 ≤ N

-- @node: ass:exact-halves-in-g-r-0-r
/-- A [diameter parameter r](hyp:r) [permits the exact-halves construction](goal) when
it equals one or infinity. -/
def ExactHalvesDiameterParameter (r : ℝ≥0∞) : Prop := r = 1 ∨ r = ∞

-- @node: ass:characterizing-niemiec-groups-dense-torsion
/-- For [an abelian group G](hyp:G) with [value p](hyp:p), the
[dense finite-order property](goal) means that elements killed by some positive integer
are dense in the value metric. -/
def DenseFiniteOrderElements : Prop :=
  Dense {x : WithValue G p | IsOfFinAddOrder x}

/-- Between [a metric abelian group A](hyp:A) and [a metric abelian group B](hyp:B), an
[isometric additive equivalence](goal) is an additive bijection preserving all distances. -/
def IsometricAddEquiv (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B]
    [PseudoMetricSpace A] [PseudoMetricSpace B] := {e : A ≃+ B // Isometry e}

/-- From [a family U indexed by diameter and exponent](hyp:U), at
[diameter parameter r](hyp:r) and [exponent parameter N](hyp:N), the
[universal carrier](goal) selects the corresponding member of the family.

@realizes \G_r(N)(the designated carrier family; no properties assumed as data) -/
abbrev UniversalCarrier (U : ℝ≥0∞ → ℕ → Type u) (r : ℝ≥0∞) (N : ℕ) := U r N

end Papers.NiemiecUniversalGroups260925151v1
