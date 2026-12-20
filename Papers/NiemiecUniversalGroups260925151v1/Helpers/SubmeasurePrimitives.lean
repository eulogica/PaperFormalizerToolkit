module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Algebra
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Submeasure
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Representations

/-! The two distinct borrowed primitives: pathological existence and representation rigidity. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

-- @node: lem:pathological-submeasure-existence-herer-christensen
/-- [The pathological-submeasure existence assertion](goal) says that some countable Boolean
algebra admits a nonzero submeasure dominating no nonzero nonnegative finitely additive measure.

Wojciech Herer and Jens Peter Reus Christensen (1975), On the existence of pathological
submeasures and the construction of exotic topological groups, Corollary, p. 205.
Handle: cite:herer1975existence. Countable-algebra consequence also recorded by
Schneider and Solecki (2025), Corollary A.9, https://arxiv.org/abs/2402.11388. -/
def pathologicalSubmeasureExists : Sort 0 :=
  ∃ (B : Type u) (_ : BooleanAlgebra B) (φ : BooleanSubmeasure B),
    NonzeroPathologicalSubmeasure φ

-- @node: lem:strong-exoticity-submeasure-groups-schneider-solecki
/-- [The strong-exoticity assertion for submeasure groups](goal) says that, for every nonzero
pathological submeasure and every natural-number modulus at least two, the completed
submeasure group has only trivial representations by bounded invertible complex linear
operators on complex Hilbert spaces that are continuous in the weak operator topology.

Friedrich Martin Schneider and Sławomir Solecki (2025), Groups without unitary
representations, submeasures, and the escape property, Theorem 5.5.
Handle: cite:schneider2025groups-strong-exoticity; https://arxiv.org/abs/2402.11388. -/
def submeasureGroupStrongExoticity : Sort 0 :=
  ∀ (B : Type u) [BooleanAlgebra B] (φ : BooleanSubmeasure B) (N : ℕ),
    NonzeroPathologicalSubmeasure φ → SubmeasureExponentParameter N →
      StronglyExotic.{u, v} (submeasureGroup φ N)

end Papers.NiemiecUniversalGroups260925151v1
