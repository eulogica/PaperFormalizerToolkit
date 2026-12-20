module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Valued
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.FiniteExtension
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log

/-! Algebraic exponent, intrinsic cyclic multiplicities, and the explicit countable groups. -/

@[expose] public section

set_option linter.unusedVariables false

set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open scoped ENNReal

variable (G : Type u) [AddCommGroup G]

-- @node: def:valued-group-classes-positive
/-- For [an abelian group](hyp:G), [a group norm](hyp:p), [a diameter parameter](hyp:r),
[an exponent parameter](hyp:N), and [the requirement that this exponent parameter be at least
two](hyp:hN), [membership in the positive-exponent valued class](goal) means
[the normed group is separable, has pointwise sublinear growth, and has norm at most one
when the diameter parameter is one](step:1), and
[multiplication by the exponent parameter sends every element to zero](step:2). -/
structure ValuedGroupClassPositive (p : AddGroupNorm G) (r : ℝ≥0∞)
    (N : ℕ) (hN : 2 ≤ N) : Prop where
  zero_class : ValuedGroupClassZero G p r
  annihilates : ∀ x : G, N • x = 0 -- @realizes \mathfrak{G}_r(N)(exponent divides N)

/-- For [an abelian group](hyp:G), [a group norm](hyp:p), [a diameter parameter](hyp:r),
and [an exponent parameter](hyp:N), [membership in the valued class](goal) requires
separability, pointwise sublinear norm growth, and norms at most one when the diameter
parameter is one; when the exponent parameter is at least two, it also requires that
multiplication by that parameter send every group element to zero. -/
def InValuedClass (p : AddGroupNorm G) (r : ℝ≥0∞) (N : ℕ) : Prop :=
  if hN : 2 ≤ N then ValuedGroupClassPositive G p r N hN
  else ValuedGroupClassZero G p r -- @realizes \GG_r(N)(no exponent bound at N=0)

-- @node: def:bounded-exponent
/-- For [an abelian group](hyp:G), [bounded exponent](goal) means that
[some positive integer sends every element to zero by repeated addition](step:1). -/
structure BoundedExponent : Prop where
  positive_annihilator : AddMonoid.ExponentExists G

/-- For [an abelian group](hyp:G), [a natural-number base](hyp:p), and
[a natural-number layer index](hyp:n), [the torsion layer](goal) consists of the elements
annihilated by the base that are also multiples of the base raised to one less than the index,
with subtraction truncated at zero.
@realizes m_G(the dimension of the successive elementary p-layer, finite or infinite) -/
def torsionLayer (p n : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom p : G →+ G).ker ⊓
    (nsmulAddMonoidHom (p ^ (n - 1)) : G →+ G).range

/-- For [an abelian group](hyp:G), [a natural-number base](hyp:p), and
[a natural-number layer index](hyp:n), [the layer quotient](goal) is the torsion layer at that
index modulo the elements that also belong to the next torsion layer.
@realizes \Gamma_N(explicit countable sums: Q/Z at zero, ZMod N otherwise) -/
def layerQuotient (p n : ℕ) :=
  (torsionLayer G p n) ⧸
    (torsionLayer G p (n + 1)).comap (torsionLayer G p n).subtype

-- @node: def:prufer-multiplicity
/-- For [an abelian group](hyp:G), [a natural-number base](hyp:p), and
[a natural-number layer index](hyp:n), [the cyclic multiplicity](goal) is zero unless the base
is prime and the index is positive; otherwise it is the integer logarithm, in that base, of
the size of the corresponding layer quotient when that quotient is finite, and infinity
when the quotient is infinite.

@realizes m_G(the dimension of the successive elementary p-layer, finite or infinite)
@realizes \Gamma_N(the concrete carrier; relative extension is a proof obligation) -/
noncomputable def pruferMultiplicity (p n : ℕ) : ℕ∞ :=
  if p.Prime ∧ 1 ≤ n then -- @realizes p(prime base of the multiplicity index)
    if Finite (layerQuotient G p n) then (Nat.log p (Nat.card (layerQuotient G p n)) : ℕ∞)
    else ⊤
  else 0

-- @node: def:eq-exponent-condition
/-- For [an abelian group](hyp:G), [the multiplicity condition on its exponent](goal) says
that, for every prime base and positive layer index with positive cyclic multiplicity,
some layer at least as high has infinite cyclic multiplicity. -/
def exponentCondition : Prop :=
  ∀ p : ℕ, p.Prime → ∀ n : ℕ, 1 ≤ n → -- @realizes p(prime in multiplicity indices)
    0 < pruferMultiplicity G p n →
      ∃ k : ℕ, n ≤ k ∧ pruferMultiplicity G p k = ⊤ -- @realizes k(index at least n)

-- @node: def:finite-abelian-group-classes
/-- For [an abelian group](hyp:G) and [an exponent parameter](hyp:N),
[membership in the finite abelian class](goal) requires [the group to be finite](step:1)
and [every element to be annihilated by the exponent parameter whenever it is at least
two](step:2). -/
structure FiniteAbelianClass (N : ℕ) : Prop where
  finite : Finite G -- @realizes \mathfrak{F}_N(finite Abelian carriers)
  annihilates : 2 ≤ N → ∀ x : G, N • x = 0 -- @realizes \mathfrak{F}_N(exponent bound)

-- @node: def:gamma-n-direct-sums
/-- [The countable direct-sum family](goal) assigns [the direct sum of countably many copies
of the rational numbers modulo the integers to parameter zero](step:1), and
[the direct sum of countably many copies of the integers modulo the parameter to each
positive parameter](step:2).

@realizes \Gamma_N(explicit countable sums: Q/Z at zero, ZMod N otherwise)
-/
def gammaDirectSum : ℕ → Type
  | 0 => ℕ →₀ AddCircle (1 : ℚ)
  | N + 1 => ℕ →₀ ZMod (N + 1)

/-- For [a natural-number parameter](hyp:N), [the abelian-group structure on the countable
direct sum](goal) uses [coordinatewise addition of rational numbers modulo integers when
the parameter is zero](step:1), and [coordinatewise addition of integers modulo the parameter
when the parameter is positive](step:2). -/
noncomputable instance (N : ℕ) : AddCommGroup (gammaDirectSum N) :=
  match N with
  | 0 => inferInstanceAs (AddCommGroup (ℕ →₀ AddCircle (1 : ℚ)))
  | N + 1 => inferInstanceAs (AddCommGroup (ℕ →₀ ZMod (N + 1)))
-- @node: def:gamma-n-fraisse-limit
/-- For [a natural-number exponent parameter](hyp:N), [the concrete Fraisse group](goal)
is the countable direct sum of rational numbers modulo integers when the parameter is zero,
and of integers modulo the parameter when it is positive.

@realizes \Gamma_N(the concrete carrier; relative extension is a proof obligation)
-/
abbrev gammaFraisse (N : ℕ) := gammaDirectSum N

-- @node: gamma_countable
/-- For any natural-number exponent parameter, [the corresponding concrete Fraisse group
has at most countably many elements](goal). -/
lemma gamma_countable (N : ℕ) : Countable (gammaFraisse N) := by
  cases N with
  | zero =>
    have : Countable (AddCircle (1 : ℚ)) :=
      (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℚ))).countable
    exact inferInstanceAs (Countable (ℕ →₀ AddCircle (1 : ℚ)))
  | succ N => exact inferInstanceAs (Countable (ℕ →₀ ZMod (N + 1)))

-- @node: finsupp_isAddTorsion
/-- If [every element of an abelian group has finite order](hyp:hA), then
[every finitely supported sequence of elements of that group has finite order under
coordinatewise addition](goal). -/
lemma finsupp_isAddTorsion {A : Type*} [AddCommGroup A] (hA : IsAddTorsion A) :
    IsAddTorsion (ℕ →₀ A) := by
  intro f
  induction f using Finsupp.induction_linear with
  | zero => exact IsOfFinAddOrder.zero
  | add f g hf hg => exact hf.add hg
  | single i a =>
    obtain ⟨n, hn, ha⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).mp (hA a)
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    exact ⟨n, hn, by simpa using congrArg (Finsupp.singleAddHom i) ha⟩

-- @node: gamma_isAddTorsion
/-- If [the exponent parameter is zero or at least two](hyp:hN), then
[every element of the corresponding concrete Fraisse group has finite order](goal). -/
lemma gamma_isAddTorsion (N : ℕ) (hN : ValidExponentParameter N) :
    IsAddTorsion (gammaFraisse N) := by
  cases N with
  | zero =>
    apply finsupp_isAddTorsion
    intro x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← addOrderOf_pos_iff]
    have ho := AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := q)
    simpa using (ho ▸ q.pos : 0 < addOrderOf ((q * 1 : ℚ) : AddCircle (1 : ℚ)))
  | succ N =>
    apply finsupp_isAddTorsion
    have : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
    exact isAddTorsion_of_finite

-- @node: gamma_locallyFinite
/-- If [the exponent parameter is zero or at least two](hyp:hN), then, for any finite set
of elements of its concrete Fraisse group, [the subgroup generated by that set is finite](goal).
-/
lemma gamma_locallyFinite (N : ℕ) (hN : ValidExponentParameter N)
    (s : Finset (gammaFraisse N)) : Finite (AddSubgroup.closure (s : Set (gammaFraisse N))) :=
  by
    apply AddCommGroup.finite_of_fg_isAddTorsion
    intro x
    exact (AddSubgroup.closure (s : Set (gammaFraisse N))).subtype_injective.isOfFinAddOrder_iff.mp
      (gamma_isAddTorsion N hN x.val)

-- @node: gamma_relativeExtension
/-- Suppose [the exponent parameter is zero or at least two](hyp:hN) and
[an abelian group is finite, with every element annihilated by the parameter when the
parameter is at least two](hyp:hB). If [an additive map from a subgroup of this finite group
into the corresponding concrete Fraisse group is injective](hyp:hf), then
[it extends to an injective additive map on the whole finite group](goal). -/
lemma gamma_relativeExtension (N : ℕ) (hN : ValidExponentParameter N)
    (B : Type u) [AddCommGroup B] (hB : FiniteAbelianClass B N) (A : AddSubgroup B)
    (f : A →+ gammaFraisse N) (hf : Function.Injective f) :
    ∃ g : B →+ gammaFraisse N, Function.Injective g ∧ ∀ a : A, g a = f a := by
  have : Finite B := hB.finite
  cases N with
  | zero =>
    exact finite_finsupp_relativeExtension (AddMonoidHom.id (AddCircle (1 : ℚ)))
      Function.injective_id (fun χ ↦ ⟨χ, rfl⟩) A f hf
  | succ N =>
    have : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
    have hbound : ∀ b : B, (N + 1) • b = 0 :=
      hB.annihilates (hN.resolve_left (Nat.succ_ne_zero N))
    exact finite_finsupp_relativeExtension (zmodRationalCircle (N + 1))
      (zmodRationalCircle_injective (N + 1))
      (rationalCircle_character_lift_zmod (N + 1) hbound) A f hf

-- @node: ass:criterion-for-extreme-amenability-countable-abelian
/-- For [an abelian group](hyp:G), [the countable abelian criterion](goal) requires
[at most countably many elements](step:1) and [commutativity of addition](step:2). -/
def CriterionCountableAbelian : Prop := Countable G ∧ ∀ x y : G, x + y = y + x

-- @node: ass:criterion-for-extreme-amenability-alternatives
/-- For [an abelian group](hyp:G), [the exponent alternative in the criterion](goal) means
either that no positive integer annihilates the whole group, or that such an integer exists
and, for every prime and every positive layer index with positive cyclic multiplicity,
some layer at least as high has infinite cyclic multiplicity. -/
def CriterionExponentAlternative : Prop :=
  ¬AddMonoid.ExponentExists G ∨ (AddMonoid.ExponentExists G ∧ exponentCondition G)

-- @node: ass:generic-bounded-completion-countable-abelian
/-- For [an abelian group](hyp:G), [the countable abelian condition for bounded completions](goal)
requires [at most countably many elements](step:1) and [commutativity of addition](step:2). -/
def BoundedCompletionCountableAbelian : Prop := Countable G ∧ ∀ x y : G, x + y = y + x

-- @node: ass:generic-bounded-completion-alternatives
/-- For [an abelian group](hyp:G), [the exponent alternative for bounded completions](goal)
means either that every positive integer fails to annihilate some element, or that a positive
integer annihilates all elements and, for every prime and every positive layer index with
positive cyclic multiplicity, some layer at least as high has infinite cyclic multiplicity. -/
def BoundedCompletionExponentAlternative : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∃ x : G, n • x ≠ 0) ∨
    ((∃ n : ℕ, 1 ≤ n ∧ ∀ x : G, n • x = 0) ∧ exponentCondition G)

-- @node: ass:properties-of-g-n-exponent
/-- For [a natural-number exponent parameter](hyp:N), [the submeasure exponent requirement](goal)
is that the parameter be at least two. -/
def SubmeasureExponentParameter (N : ℕ) : Prop := 2 ≤ N

end Papers.NiemiecUniversalGroups260925151v1
