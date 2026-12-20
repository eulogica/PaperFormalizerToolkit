module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ValueTruncation
public import Mathlib.Algebra.Group.ULift

/-! Transport of invariant values and extreme amenability across additive equivalences. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v w
open TopologicalSpace Filter
open scoped ENNReal Topology

-- @node: pullInvariantValue
/-- Given [an additive equivalence from A to B](hyp:e) and [an invariant group norm on B
satisfying the bound required at r](hyp:lam), [the pulled-back invariant value on A](goal)
assigns to each element the norm of its image under the equivalence. -/
def pullInvariantValue {A : Type u} {B : Type w} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) {r : ℝ≥0∞} (lam : invariantValues B r) : invariantValues A r :=
  ⟨{ toFun := fun a ↦ lam.val (e a)
     map_zero' := by simp
     add_le' := fun a b ↦ by simpa only [map_add] using map_add_le_add lam.val (e a) (e b)
     neg' := fun a ↦ by simp only [map_neg, map_neg_eq_map]
     eq_zero_of_map_eq_zero' := fun a ha ↦
       e.injective ((eq_zero_of_map_eq_zero lam.val ha).trans e.map_zero.symm) },
   fun hr a ↦ lam.property hr (e a)⟩

-- @node: continuous_pullInvariantValue
/-- For an additive equivalence from A to B and [a diameter parameter](hyp:r),
[pulling back invariant values from B to A is continuous for pointwise convergence](goal). -/
@[fun_prop] lemma continuous_pullInvariantValue
    {A : Type u} {B : Type w} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (r : ℝ≥0∞) : Continuous (pullInvariantValue e (r := r)) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun a ↦ continuous_valueEvaluation r (e a)

-- @node: invariantValueHomeomorph
/-- Given [an additive equivalence from A to B](hyp:e) and [a diameter parameter r](hyp:r),
[the homeomorphism from invariant values on B to invariant values on A](goal) pulls norms
back along the equivalence, with inverse given by pullback along its inverse. -/
def invariantValueHomeomorph {A : Type u} {B : Type w} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (r : ℝ≥0∞) : invariantValues B r ≃ₜ invariantValues A r where
  toFun := pullInvariantValue e
  invFun := pullInvariantValue e.symm
  left_inv lam := by apply Subtype.ext; ext b; exact congrArg lam.val (e.apply_symm_apply b)
  right_inv lam := by apply Subtype.ext; ext a; exact congrArg lam.val (e.symm_apply_apply a)
  continuous_toFun := continuous_pullInvariantValue e r
  continuous_invFun := continuous_pullInvariantValue e.symm r

-- @node: extremelyAmenable_surjective_transport
/-- If an additive map from A to B [is continuous](hyp:hf) and [is onto](hyp:hsurj),
and [every continuous action of A on a nonempty compact Hausdorff space has a fixed
point](hyp:hA), then [every such action of B also has a fixed point](goal), even when
the two groups are represented in different universes. -/
lemma extremelyAmenable_surjective_transport
    {A : Type u} {B : Type w} [AddGroup A] [AddGroup B]
    [TopologicalSpace A] [TopologicalSpace B] (f : A →+ B)
    (hf : Continuous f) (hsurj : Function.Surjective f)
    (hA : ExtremelyAmenable.{u, v} A) : ExtremelyAmenable.{w, v} B := by
  intro X _ _ _ _ _ _
  let _ : AddAction A X := AddAction.compHom X f
  let _ : ContinuousVAdd A X := AddAction.continuousVAdd_compHom hf
  obtain ⟨x, hx⟩ := hA X
  refine ⟨x, fun b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hsurj b
  exact hx a

-- @node: extremelyAmenableCompletion_pullInvariantValue
/-- If [the completion of B for its invariant group norm is extremely amenable](hyp:hB),
then [the completion of A for the norm pulled back along an additive equivalence from A
to B is also extremely amenable](goal): every continuous action of this completion on a
nonempty compact Hausdorff space has a fixed point. -/
lemma extremelyAmenableCompletion_pullInvariantValue
    {A : Type u} {B : Type w} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) {r : ℝ≥0∞} (lam : invariantValues B r)
    (hB : ExtremelyAmenable.{w, v} (valuedCompletion B lam.val)) :
    ExtremelyAmenable.{u, v} (valuedCompletion A (pullInvariantValue e lam).val) := by
  let p := (pullInvariantValue e lam).val
  let f : WithValue B lam.val →+ WithValue A p := e.symm.toAddMonoidHom
  let g : WithValue A p →+ WithValue B lam.val := e.toAddMonoidHom
  have hg : Isometry g := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [valueMetric_dist, valueMetric_dist]
    change lam.val (e x - e y) = lam.val (e (x - y))
    exact congrArg lam.val (map_sub e x y).symm
  have hf : Isometry f := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [valueMetric_dist, valueMetric_dist]
    change lam.val (e (e.symm x - e.symm y)) = lam.val (x - y)
    exact congrArg lam.val ((map_sub e _ _).trans
      (congrArg₂ (fun b c : B ↦ b - c) (e.apply_symm_apply x) (e.apply_symm_apply y)))
  have : IsUniformAddGroup (WithValue A p) := SeminormedAddCommGroup.to_isUniformAddGroup
  have : IsUniformAddGroup (WithValue B lam.val) := SeminormedAddCommGroup.to_isUniformAddGroup
  apply extremelyAmenable_surjective_transport (f.completion hf.continuous)
    (f.continuous_completion hf.continuous) ?_ hB
  intro z
  refine ⟨g.completion hg.continuous z, ?_⟩
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq ((f.continuous_completion hf.continuous).comp
      (g.continuous_completion hg.continuous)) continuous_id) ?_
  intro x
  simp only [AddMonoidHom.completion_coe]
  exact congrArg (fun a : WithValue A p ↦ (a : valuedCompletion A p))
    (e.symm_apply_apply x)

end Papers.NiemiecUniversalGroups260925151v1
