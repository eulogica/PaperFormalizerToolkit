module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ValueDynamics

/-! Truncating a value at one preserves its completion as a topological group. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped ENNReal Topology

variable {G : Type u} [AddCommGroup G]

-- @node: truncateValue
/-- For [an additive commutative group G](hyp:G) and [a group norm on G](hyp:p),
[the truncated group norm](goal) replaces each norm value by its minimum with one. -/
noncomputable def truncateValue (p : AddGroupNorm G) : AddGroupNorm G where
  toFun x := min 1 (p x)
  map_zero' := by simp
  neg' x := by simp
  add_le' x y := by
    have hx := apply_nonneg p x
    have hy := apply_nonneg p y
    have hxy := map_add_le_add p x y
    by_cases h₁ : p x ≤ 1
    · by_cases h₂ : p y ≤ 1
      · simpa only [min_eq_right h₁, min_eq_right h₂] using
          (min_le_right (1 : ℝ) (p (x + y))).trans hxy
      · rw [min_eq_right h₁, min_eq_left (le_of_not_ge h₂)]
        exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_left (le_of_not_ge h₁)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one hy))
  eq_zero_of_map_eq_zero' x hx := by
    have hp : p x = 0 := ((min_eq_iff.mp hx).resolve_left (by norm_num)).1
    exact eq_zero_of_map_eq_zero p hp

-- @node: truncateValue_apply
/-- For a group norm and an element x, [the truncated norm at x equals the minimum
of one and the original norm at x](goal). -/
lemma truncateValue_apply (p : AddGroupNorm G) (x : G) :
    truncateValue p x = min 1 (p x) := rfl

-- @node: valueForgetBound
/-- For [an additive commutative group G](hyp:G) and [an invariant group norm bounded
by one](hyp:lam), [the value with its bound forgotten](goal) is the same norm viewed
as an invariant value at the infinite diameter parameter. -/
def valueForgetBound (lam : invariantValues G 1) : invariantValues G ∞ :=
  ⟨lam.val, by simp⟩

-- @node: valueTruncate
/-- For [an additive commutative group G](hyp:G) and [an invariant group norm with no
imposed upper bound](hyp:lam), [the associated invariant value bounded by one](goal)
replaces each norm value by its minimum with one. -/
noncomputable def valueTruncate (lam : invariantValues G ∞) : invariantValues G 1 :=
  ⟨truncateValue lam.val, fun _ _ ↦ min_le_left _ _⟩

-- @node: continuous_valueEvaluation
/-- For [a diameter parameter](hyp:r) and an element x of the group,
[evaluating an invariant value at x is continuous for pointwise convergence](goal). -/
@[fun_prop] lemma continuous_valueEvaluation (r : ℝ≥0∞) (x : G) :
    Continuous (fun lam : invariantValues G r ↦ lam.val x) :=
  (continuous_apply x).comp continuous_induced_dom

-- @node: continuous_valueForgetBound
/-- [Forgetting the upper bound of one on an invariant group norm is continuous
for pointwise convergence](goal). -/
@[fun_prop] lemma continuous_valueForgetBound : Continuous (valueForgetBound (G := G)) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun x ↦ continuous_valueEvaluation 1 x

-- @node: continuous_valueTruncate
/-- [Truncating invariant group norms at one is continuous for pointwise convergence](goal). -/
@[fun_prop] lemma continuous_valueTruncate : Continuous (valueTruncate (G := G)) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun x ↦ continuous_const.min (continuous_valueEvaluation ∞ x)

-- @node: valueTruncate_forget
/-- For an invariant group norm bounded by one, [forgetting its bound and then
truncating at one recovers the original invariant value](goal). -/
lemma valueTruncate_forget (lam : invariantValues G 1) :
    valueTruncate (valueForgetBound lam) = lam := by
  apply Subtype.ext
  ext x
  exact min_eq_right (lam.property rfl x)

-- @node: extremelyAmenable_of_surjective
/-- If an additive map from A to B [is continuous](hyp:hf) and [is onto](hyp:hsurj),
and [every continuous action of A on a nonempty compact Hausdorff space has a fixed
point](hyp:hA), then [every such action of B also has a fixed point](goal). -/
lemma extremelyAmenable_of_surjective {A B : Type u} [AddGroup A] [AddGroup B]
    [TopologicalSpace A] [TopologicalSpace B] (f : A →+ B)
    (hf : Continuous f) (hsurj : Function.Surjective f)
    (hA : ExtremelyAmenable.{u, v} A) : ExtremelyAmenable.{u, v} B := by
  intro X _ _ _ _ _ _
  let _ : AddAction A X := AddAction.compHom X f
  let _ : ContinuousVAdd A X := AddAction.continuousVAdd_compHom hf
  obtain ⟨x, hx⟩ := hA X
  refine ⟨x, fun b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hsurj b
  exact hx a

-- @node: truncateValue_uniformContinuous
/-- For a group norm on G, [the identity map from G with its original norm metric
to G with the metric obtained by truncating the norm at one is uniformly continuous](goal). -/
lemma truncateValue_uniformContinuous (p : AddGroupNorm G) :
    UniformContinuous (α := WithValue G p) (β := WithValue G (truncateValue p))
      (fun x ↦ x) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  refine ⟨ε, hε, fun x y hxy ↦ ?_⟩
  rw [valueMetric_dist G p] at hxy
  erw [valueMetric_dist G (truncateValue p)]
  exact (min_le_right _ _).trans_lt hxy

-- @node: truncateValue_uniformContinuous_inv
/-- For a group norm on G, [the identity map from G with its norm truncated at one
to G with its original norm metric is uniformly continuous](goal). -/
lemma truncateValue_uniformContinuous_inv (p : AddGroupNorm G) :
    UniformContinuous (α := WithValue G (truncateValue p)) (β := WithValue G p)
      (fun x ↦ x) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  refine ⟨min ε 1, lt_min hε zero_lt_one, fun x y hxy ↦ ?_⟩
  rw [valueMetric_dist G (truncateValue p)] at hxy
  erw [valueMetric_dist G p]
  change min 1 (p (x - y)) < min ε 1 at hxy
  have ht : p (x - y) < min ε 1 :=
    (min_lt_iff.mp hxy).resolve_left (not_lt_of_ge (min_le_right _ _))
  exact ht.trans_le (min_le_left _ _)

-- @node: extremelyAmenable_truncateValue
/-- If [the metric completion for a group norm is extremely amenable](hyp:hp),
then [the completion for the norm truncated at one is also extremely amenable](goal):
every continuous action of that completion on a nonempty compact Hausdorff space
has a fixed point. -/
lemma extremelyAmenable_truncateValue (p : AddGroupNorm G)
    (hp : ExtremelyAmenable.{u, v} (valuedCompletion G p)) :
    ExtremelyAmenable.{u, v} (valuedCompletion G (truncateValue p)) := by
  let : IsUniformAddGroup (WithValue G p) :=
    SeminormedAddCommGroup.to_isUniformAddGroup
  let : IsUniformAddGroup (WithValue G (truncateValue p)) :=
    SeminormedAddCommGroup.to_isUniformAddGroup
  let f : WithValue G p →+ WithValue G (truncateValue p) :=
    { toFun := fun x ↦ x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let g : WithValue G (truncateValue p) →+ WithValue G p :=
    { toFun := fun x ↦ x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hf : Continuous f := (truncateValue_uniformContinuous p).continuous
  have hg : Continuous g := (truncateValue_uniformContinuous_inv p).continuous
  apply extremelyAmenable_of_surjective (f.completion hf) (f.continuous_completion hf) ?_ hp
  intro z
  refine ⟨g.completion hg z, ?_⟩
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq ((f.continuous_completion hf).comp (g.continuous_completion hg))
      continuous_id) ?_
  intro x
  simp only [AddMonoidHom.completion_coe]
  rfl

end Papers.NiemiecUniversalGroups260925151v1
