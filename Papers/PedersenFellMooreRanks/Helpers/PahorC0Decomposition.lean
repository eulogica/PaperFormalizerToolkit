module
public import Papers.PedersenFellMooreRanks.Helpers.CitedClaims
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra

/-!
# Genuine c0 direct sums and Pahor's homogeneous decomposition

The direct sum is the norm closure of finitely supported families in the bounded
product of C*-algebras. It carries its inherited actual C*-algebra structure.
-/

@[expose] public section

open Set
open scoped ENNReal

universe u v

namespace Papers.PedersenFellMooreRanks

namespace CStarC0Sum

variable {ι : Type u} (A : ι → Type v) [∀ i, NonUnitalCStarAlgebra (A i)]

/-- For [a family of C*-algebras A](hyp:A), the [finite-support subalgebra](goal)
consists of bounded families with only finitely many nonzero coordinates. -/
noncomputable def finiteSupportSubalgebra : NonUnitalStarSubalgebra ℂ (lp A ∞) where
  carrier := {f : lp A ∞ | {i : ι | f i ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    apply (hf.union hg).subset
    intro i hi
    by_contra hn
    have hf0 : f i = 0 := by simpa using (not_or.mp hn).1
    have hg0 : g i = 0 := by simpa using (not_or.mp hn).2
    exact hi (by change f i + g i = 0; rw [hf0, hg0, add_zero])
  mul_mem' := by
    intro f g hf hg
    apply hf.subset
    intro i hi hfi
    exact hi (by change f i * g i = 0; rw [hfi, zero_mul])
  smul_mem' := by
    intro c f hf
    apply hf.subset
    intro i hi hfi
    exact hi (by change c • f i = 0; rw [hfi, smul_zero])
  star_mem' := by
    intro f hf
    apply hf.subset
    intro i hi hfi
    exact hi (by change star (f i) = 0; rw [hfi, star_zero])

/-- For [a family of C*-algebras A](hyp:A), the [closed subalgebra defining its c₀ sum](goal)
is the norm closure of the finitely supported families in the bounded product. -/
noncomputable def closedSubalgebra : NonUnitalStarSubalgebra ℂ (lp A ∞) :=
  (finiteSupportSubalgebra A).topologicalClosure

/-- For [a family of C*-algebras A](hyp:A), this is the [closedness of its c₀ sum
inside the bounded product](goal). -/
instance closedSubalgebra_isClosed : IsClosed (closedSubalgebra A : Set (lp A ∞)) :=
  (finiteSupportSubalgebra A).isClosed_topologicalClosure

end CStarC0Sum

/-- For [a family A of possibly nonunital C*-algebras](hyp:A), the [c₀ direct sum](goal)
is the algebra of bounded families that are norm limits of finitely supported families. -/
noncomputable abbrev CStarC0Sum {ι : Type u} (A : ι → Type v)
    [∀ i, NonUnitalCStarAlgebra (A i)] := CStarC0Sum.closedSubalgebra A

namespace CStarC0Sum

variable {ι : Type u} (A : ι → Type v) [∀ i, NonUnitalCStarAlgebra (A i)]

/-- For the coordinate index set, [equality of any two indices can be decided](goal)
using classical logic. -/
noncomputable local instance : DecidableEq ι := Classical.decEq ι

/-- If [a bounded family has only finitely many nonzero coordinates](hyp:hf),
then [it belongs to the c₀ sum](goal). -/
theorem finiteSupport_mem (f : lp A ∞) (hf : {i : ι | f i ≠ 0}.Finite) :
    f ∈ closedSubalgebra A :=
  (finiteSupportSubalgebra A).le_topologicalClosure hf

/-- For [a family of C*-algebras A](hyp:A), [an index i](hyp:i), and
[an element a of its i-th algebra](hyp:a), the [single-coordinate inclusion](goal)
is the family equal to a at i and zero elsewhere. -/
noncomputable def single (i : ι) (a : A i) : CStarC0Sum A := by
  classical
  refine ⟨lp.single ∞ i a, finiteSupport_mem A _ ?_⟩
  apply (Set.finite_singleton i).subset
  intro j hj
  by_contra hji
  exact hj (lp.single_apply_ne ∞ i a hji)

/-- [The j-th coordinate of the single-coordinate inclusion of a at i is a when
j equals i and zero otherwise](goal). -/
@[simp] theorem single_apply (i : ι) (a : A i) (j : ι) :
    (single A i a).val j = Pi.single i a j := rfl

/-- [The norm of the single-coordinate inclusion of a equals the norm of a](goal). -/
theorem norm_single (i : ι) (a : A i) : ‖single A i a‖ = ‖a‖ := by
  classical
  exact lp.norm_single (by simp) i a

/-- For [a family of C*-algebras A](hyp:A) and [an index i](hyp:i), the
[coordinate projection](goal) sends a member of the c₀ sum to its i-th coordinate,
preserving addition, multiplication, complex scalar multiplication, and adjoints. -/
noncomputable def evaluation (i : ι) : CStarC0Sum A →⋆ₙₐ[ℂ] A i where
  toFun f := f.val i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- [Projecting the single-coordinate inclusion of a at i back to coordinate i
returns a](goal). -/
@[simp] theorem evaluation_single (i : ι) (a : A i) :
    evaluation A i (single A i a) = a := by
  classical
  exact lp.single_apply_self ∞ i a

/-- [Every element of the i-th algebra is the i-th coordinate of some member
of the c₀ sum](goal). -/
theorem evaluation_surjective (i : ι) : Function.Surjective (evaluation A i) :=
  fun a ↦ ⟨single A i a, evaluation_single A i a⟩

/-- If [the indices i and j are distinct](hyp:hij), then [the product of the
single-coordinate inclusions of a at i and b at j is zero](goal). -/
theorem single_mul_single_of_ne (i j : ι) (hij : i ≠ j) (a : A i) (b : A j) :
    single A i a * single A j b = 0 := by
  classical
  apply Subtype.ext
  apply lp.ext
  funext k
  change Pi.single i a k * Pi.single j b k = 0
  by_cases hki : k = i
  · subst k
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, mul_zero]
  · rw [Pi.single_eq_of_ne hki, zero_mul]

/-- For [a positive tolerance ε](hyp:hε), [every member f of the c₀ sum has a
bounded, finitely supported approximation g with the norm of f minus g less than ε](goal). -/
theorem exists_finite_approximation (f : CStarC0Sum A) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : lp A ∞, {i : ι | g i ≠ 0}.Finite ∧ ‖f.val - g‖ < ε := by
  have hf : f.val ∈ closure (finiteSupportSubalgebra A : Set (lp A ∞)) := f.property
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hf ε hε
  exact ⟨g, hg, by simpa only [dist_eq_norm] using hdist⟩

/-- For [a positive threshold ε](hyp:hε), [a member of the c₀ sum has only
finitely many coordinates whose norms are at least ε](goal). -/
theorem finite_norm_ge (f : CStarC0Sum A) (ε : ℝ) (hε : 0 < ε) :
    {i : ι | ε ≤ ‖f.val i‖}.Finite := by
  obtain ⟨g, hg, hfg⟩ := exists_finite_approximation A f ε hε
  apply hg.subset
  intro i hi hgi
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (f.val - g) i
  change ‖f.val i - g i‖ ≤ ‖f.val - g‖ at h
  rw [hgi, sub_zero] at h
  exact (not_lt_of_ge hi) (h.trans_lt hfg)

/-- If [a bounded family has only finitely many coordinates with norm at least ε
for every positive ε](hyp:hf), then [it belongs to the c₀ sum](goal). -/
theorem mem_of_finite_norm_ge (f : lp A ∞)
    (hf : ∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖f i‖}.Finite) :
    f ∈ closedSubalgebra A := by
  change f ∈ closure (finiteSupportSubalgebra A : Set (lp A ∞))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  let s : Finset ι := (hf (ε / 2) hδ).toFinset
  let g : lp A ∞ := ∑ i ∈ s, lp.single ∞ i (f i)
  have hgi (i : ι) : g i = if i ∈ s then f i else 0 := by
    simp only [g, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply,
      Finset.sum_pi_single]
  have hg : g ∈ finiteSupportSubalgebra A := by
    apply s.finite_toSet.subset
    intro i hi
    by_contra hni
    exact hi ((hgi i).trans (if_neg (show i ∉ s from hni)))
  refine ⟨g, hg, ?_⟩
  have hn : ‖f - g‖ ≤ ε / 2 := by
    apply lp.norm_le_of_forall_le (le_of_lt hδ)
    intro i
    change ‖f i - g i‖ ≤ ε / 2
    rw [hgi]
    by_cases hi : i ∈ s
    · simp only [if_pos hi, sub_self, norm_zero]
      exact le_of_lt hδ
    · rw [if_neg hi, sub_zero]
      have hni : ¬ ε / 2 ≤ ‖f i‖ := by simpa only [s, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] using hi
      exact le_of_lt (lt_of_not_ge hni)
  exact (show dist f g = ‖f - g‖ from dist_eq_norm f g) ▸
    (hn.trans_lt (half_lt_self hε))

/-- [A bounded family belongs to the c₀ sum if and only if, for every positive
threshold ε, only finitely many coordinates have norm at least ε](goal). -/
-- @node: helper:cstar-c0-sum-vanishing-criterion
theorem mem_iff_finite_norm_ge (f : lp A ∞) :
    f ∈ closedSubalgebra A ↔ ∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖f i‖}.Finite :=
  ⟨fun hf ε hε ↦ finite_norm_ge A ⟨f, hf⟩ ε hε, mem_of_finite_norm_ge A f⟩

-- keep: Preserve eq_zero_of_isEmpty as a public construction or compatibility law of the actual PahorC0Decomposition background counterpart; these independently checked source-facing interfaces remain part of the full draft certificate.
/-- When the index set is empty, [every member of the c₀ sum equals zero](goal). -/
theorem eq_zero_of_isEmpty [IsEmpty ι] (f : CStarC0Sum A) : f = 0 := by
  apply Subtype.ext
  apply lp.ext
  funext i
  exact isEmptyElim i

end CStarC0Sum

/-- An actual completed c0-sum presentation with homogeneous algebra summands.
The dimension is extended natural and may be infinite; neither summands nor the algebra are
required to be unital. Empty and zero summands have their ordinary meanings. -/
structure HomogeneousC0Decomposition (B : Type v) [NonUnitalCStarAlgebra B] where
  index : Type (v + 1)
  algebra : index → Type v
  cstar : ∀ i, NonUnitalCStarAlgebra (algebra i)
  dimension : index → ℕ∞
  typeI : letI : ∀ i, NonUnitalCStarAlgebra (algebra i) := cstar
    ∀ i, IsTypeIAlgebra (algebra i)
  homogeneous : letI : ∀ i, NonUnitalCStarAlgebra (algebra i) := cstar
    ∀ i (t : AlgebraDual.{v, v} (algebra i)),
      algebraDimension (algebra i) t = dimension i
  equivalence : letI : ∀ i, NonUnitalCStarAlgebra (algebra i) := cstar
    B ≃⋆ₐ[ℂ] CStarC0Sum algebra

namespace HomogeneousC0Decomposition

variable {B : Type v} [NonUnitalCStarAlgebra B]

/-- [The star-algebra equivalence in a homogeneous c₀ decomposition preserves
the distance between every pair of elements](goal). -/
-- @node: helper:cstar-c0-sum-isometry
theorem equivalence_isometry (D : HomogeneousC0Decomposition B) :
    letI : ∀ i, NonUnitalCStarAlgebra (D.algebra i) := D.cstar
    Isometry D.equivalence := by
  let : ∀ i, NonUnitalCStarAlgebra (D.algebra i) := D.cstar
  exact NonUnitalStarAlgHom.isometry D.equivalence D.equivalence.injective

/-- For [a C*-algebra B](hyp:B), [a homogeneous c₀ decomposition D of B](hyp:D),
and [a summand index i](hyp:i), the [coordinate homomorphism](goal) first applies
the decomposition and then projects onto the i-th summand. -/
noncomputable def coordinate (D : HomogeneousC0Decomposition B) (i : D.index) :
    letI : ∀ i, NonUnitalCStarAlgebra (D.algebra i) := D.cstar
    B →⋆ₙₐ[ℂ] D.algebra i := by
  letI : ∀ i, NonUnitalCStarAlgebra (D.algebra i) := D.cstar
  exact (CStarC0Sum.evaluation D.algebra i).comp
    (D.equivalence : B →⋆ₙₐ[ℂ] CStarC0Sum D.algebra)

/-- [Every element of the i-th summand in a homogeneous c₀ decomposition is
the coordinate image of some element of the original algebra](goal). -/
theorem coordinate_surjective (D : HomogeneousC0Decomposition B) (i : D.index) :
    letI : ∀ i, NonUnitalCStarAlgebra (D.algebra i) := D.cstar
    Function.Surjective (D.coordinate i) := by
  let : ∀ i, NonUnitalCStarAlgebra (D.algebra i) := D.cstar
  exact (CStarC0Sum.evaluation_surjective D.algebra i).comp D.equivalence.surjective

end HomogeneousC0Decomposition

/-- For [a locally compact Hausdorff group H](hyp:H), the [open dimension
partition property](goal) asserts that its unitary dual admits a family of sets
that [are open](step:1), [are pairwise disjoint](step:2), [cover the entire
dual](step:3), and [each have a constant representation dimension, possibly infinite](step:4). -/
def PahorOpenDimensionPartition (H : Type u) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] : Prop :=
  ∃ (ι : Type (u + 1)) (U : ι → Set (UnitaryDual H)),
    (∀ i, IsOpen (U i)) ∧ Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
    (⋃ i, U i) = univ ∧ ∀ i, ∃ d : ℕ∞, ∀ t ∈ U i, groupDimension H t = d

/-- The [full Pahor assertion](goal) combines [an open partition of the unitary dual
into constant-dimension pieces for every second-countable Type I locally compact Hausdorff
group with a compact normal subgroup and abelian quotient](step:1) with [a homogeneous
c₀ decomposition of the full group C*-algebra for every group under the same hypotheses](step:2).

This definition alone asserts no source theorem. -/
-- @node: thm:pahor
def pahorFullC0Statement : Sort 0 :=
  CitedClaims.pahorStatement.{u} ∧
    ∀ (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] (K : Subgroup H) [K.Normal],
      Assumptions.pahor_group H K →
        Nonempty (HomogeneousC0Decomposition (GroupAlgebra H))

/-- The exact published payload: Pahor (1993), Lemma1 and Theorem2 pp171–172,
Corollary4 and its proof p173. The published analytic result remains an explicit input;
the local c0 construction and projection proofs do not reprove Pahor's analysis. -/
-- @source-axiom: thm:pahor
axiom pahor_full_c0_source : pahorFullC0Statement.{u}

/-- [Every second-countable Type I locally compact Hausdorff group with a compact
normal subgroup and abelian quotient has a unitary dual partitioned into disjoint
open sets of constant representation dimension, possibly infinite](goal). -/
theorem pahor_open_partition_projection : CitedClaims.pahorStatement.{u} :=
  pahor_full_c0_source.1

/-- [The full Pahor assertion holds: every second-countable Type I locally compact
Hausdorff group with a compact normal subgroup and abelian quotient has both an open
constant-dimension partition of its unitary dual and a homogeneous c₀ decomposition
of its full group C*-algebra](goal).

This uses the explicit published input. -/
-- @node: helper:cited-pahor-full-proof
-- @quoted-node: thm:pahor
theorem pahorFullC0Statement_holds : pahorFullC0Statement.{u} := pahor_full_c0_source

/-- If [H is second countable and Type I, K is compact, and H modulo K is
abelian](hyp:h), then [the full group C*-algebra of H admits a homogeneous
c₀ decomposition](goal). -/
theorem pahor_homogeneous_c0 (H : Type u) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    (K : Subgroup H) [K.Normal] (h : Assumptions.pahor_group H K) :
    Nonempty (HomogeneousC0Decomposition (GroupAlgebra H)) :=
  pahor_full_c0_source.2 H K h

/-- If [H is second countable and Type I, K is compact, and H modulo K is
abelian](hyp:h), then [existence of a homogeneous c₀ decomposition of its full
group C*-algebra is equivalent to existence of a disjoint open partition of its
unitary dual into sets of constant representation dimension](goal).

This uses the two published conclusions; it makes no claim to reprove the general duality
dictionary for arbitrary C*-algebra direct sums outside these hypotheses. -/
-- @node: helper:pahor-algebraic-spectral-equivalence
theorem pahor_c0_iff_open_partition (H : Type u) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    (K : Subgroup H) [K.Normal] (h : Assumptions.pahor_group H K) :
    Nonempty (HomogeneousC0Decomposition (GroupAlgebra H)) ↔ PahorOpenDimensionPartition H :=
  ⟨fun _ ↦ pahor_open_partition_projection H K h, fun _ ↦ pahor_homogeneous_c0 H K h⟩

end Papers.PedersenFellMooreRanks
