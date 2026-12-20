module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Valued
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Baire.Lemmas

/-! Spaces of invariant values have the topology of pointwise convergence. -/

@[expose] public section

set_option linter.unusedVariables false

set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open scoped ENNReal

-- @env: S2
variable (G : Type u) [AddCommGroup G] (r : ℝ≥0∞)

-- @node: def:invariant-value-spaces
/-- For [an additive commutative group G](hyp:G) and [a diameter parameter r](hyp:r),
[the space of invariant values](goal) consists of group norms on G that are bounded by
one when r is one, with no additional bound otherwise.

@realizes \mathfrak{M}_r(G)(all group values, with a bound only at r=1) -/
def invariantValues :=
  {lam : AddGroupNorm G // -- @realizes \lambda(actual positive definite group value)
    r = 1 → ∀ g : G, lam g ≤ 1} -- @realizes \lambda(bounded by one only at r=1)

-- @node: def:value-space-topology
/-- For [an additive commutative group G](hyp:G) and [a diameter parameter r](hyp:r),
[the topology on invariant values](goal) is the topology of pointwise convergence of
the group norms on G.

@realizes \mathfrak{M}_r(G)(topology induced by evaluation into the product G->Real) -/
def invariantValueTopology : TopologicalSpace (invariantValues G r) :=
  TopologicalSpace.induced (fun lam : invariantValues G r ↦ fun g : G ↦ lam.val g) inferInstance

/-- For [an additive commutative group G](hyp:G) and [a diameter parameter r](hyp:r),
[the chosen topology on invariant values](goal) is pointwise convergence on G. -/
instance : TopologicalSpace (invariantValues G r) := invariantValueTopology G r

-- @node: invariantValues_polish
/-- When the additive commutative group G is countable, [its invariant values, bounded
by one when r is one, form a separable topological space admitting a complete compatible
metric under pointwise convergence](goal). -/
lemma invariantValues_polish [Countable G] : PolishSpace (invariantValues G r) := by
  classical
  -- Reciprocals at nonzero coordinates turn definiteness into closed equations.
  let ev : invariantValues G r → G → ℝ := fun lam g ↦ lam.val g
  have hev : Continuous ev := continuous_induced_dom
  have hevi : Function.Injective ev := by
    intro lam mu h
    apply Subtype.ext
    exact DFunLike.ext _ _ (congrFun h)
  let e : invariantValues G r → (G → ℝ) × ({g : G // g ≠ 0} → ℝ) :=
    fun lam ↦ (ev lam, fun g ↦ (ev lam g.val)⁻¹)
  have he : Continuous e := by
    apply hev.prodMk
    apply continuous_pi
    intro g
    apply (continuous_apply g.val |>.comp hev).inv₀
    intro lam
    exact fun h ↦ g.property (eq_zero_of_map_eq_zero lam.val h)
  have hemb : Topology.IsEmbedding e :=
    Topology.IsEmbedding.of_comp he continuous_fst
      (show Topology.IsEmbedding ev from ⟨⟨rfl⟩, hevi⟩)
  let S : Set ((G → ℝ) × ({g : G // g ≠ 0} → ℝ)) :=
    {z | z.1 0 = 0 ∧ (∀ x y, z.1 (x + y) ≤ z.1 x + z.1 y) ∧
      (∀ x, z.1 (-x) = z.1 x) ∧ (∀ g, z.1 g.val * z.2 g = 1) ∧
      (r = 1 → ∀ g, z.1 g ≤ 1)}
  have hS : IsClosed S := by
    have hc (g : G) : Continuous (fun z : (G → ℝ) × ({g : G // g ≠ 0} → ℝ) ↦
        z.1 g) := by fun_prop
    have hd (g : {g : G // g ≠ 0}) :
        Continuous (fun z : (G → ℝ) × ({g : G // g ≠ 0} → ℝ) ↦ z.2 g) := by
      fun_prop
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_eq (hc 0) continuous_const).inter
      ((isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_le (hc (x + y)) ((hc x).add (hc y))).inter
      ((isClosed_iInter fun x ↦ isClosed_eq (hc (-x)) (hc x)).inter
      ((isClosed_iInter fun g ↦ isClosed_eq ((hc g.val).mul (hd g)) continuous_const).inter
        (isClosed_iInter fun _ : r = 1 ↦ isClosed_iInter fun g ↦
          isClosed_le (hc g) continuous_const))))
  have hrange : Set.range e = S := by
    ext z
    constructor
    · rintro ⟨lam, rfl⟩
      refine ⟨map_zero lam.val, ?_, ?_, ?_, lam.property⟩
      · exact fun x y ↦ map_add_le_add lam.val x y
      · exact fun x ↦ map_neg_eq_map lam.val x
      · intro g
        exact mul_inv_cancel₀ (fun h ↦ g.property (eq_zero_of_map_eq_zero lam.val h))
    · rintro ⟨hz, ha, hn, hi, hb⟩
      let p : AddGroupNorm G :=
        { toFun := z.1
          map_zero' := hz
          add_le' := ha
          neg' := hn
          eq_zero_of_map_eq_zero' := by
            intro g hg
            by_contra h
            have := hi ⟨g, h⟩
            rw [hg, zero_mul] at this
            exact zero_ne_one this }
      refine ⟨⟨p, hb⟩, ?_⟩
      apply Prod.ext
      · rfl
      · funext g
        change (z.1 g.val)⁻¹ = z.2 g
        have hne : z.1 g.val ≠ 0 := by
          intro h
          have := hi g
          rw [h, zero_mul] at this
          exact zero_ne_one this
        apply (mul_left_cancel₀ hne)
        rw [mul_inv_cancel₀ hne, hi g]
  exact (show Topology.IsClosedEmbedding e from ⟨hemb, hrange ▸ hS⟩).polishSpace

-- @node: invariantValues_nonempty
/-- For every additive commutative group G and diameter parameter r,
[there exists an invariant group norm satisfying the bound required at r](goal). -/
lemma invariantValues_nonempty : Nonempty (invariantValues G r) := by
  classical
  -- The discrete value is positive definite and bounded by one for every group.
  refine ⟨⟨1, fun _ g ↦ ?_⟩⟩
  rw [AddGroupNorm.apply_one]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

end Papers.NiemiecUniversalGroups260925151v1
