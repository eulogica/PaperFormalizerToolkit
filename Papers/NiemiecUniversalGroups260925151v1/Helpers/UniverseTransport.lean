module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CodeBaire
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ValueTransport
public import Mathlib.Topology.MetricSpace.Kuratowski
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Logic.Small.Basic

/-! Changing the carrier universe in the finite-extension and completion arguments. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v w
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

-- @node: transportedGroupValue
/-- Given [an additive equivalence from A to B](hyp:e) and [a group norm on B](hyp:p),
[the transported group norm on A](goal) assigns to each element the norm of its image in B. -/
def transportedGroupValue {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p : AddGroupNorm B) : AddGroupNorm A :=
  (pullInvariantValue e (r := ∞) ⟨p, by simp⟩).val

-- @node: transportedGroupValue_isometry
/-- For an additive equivalence from A to B and a group norm on B,
[the equivalence preserves distances when A carries the transported norm](goal). -/
lemma transportedGroupValue_isometry {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (p : AddGroupNorm B) :
    @Isometry (WithValue A (transportedGroupValue e p)) (WithValue B p) _ _
      (fun x ↦ e x) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  exact (valueMetric_dist B p (e x) (e y)).trans
    ((congrArg p (e.map_sub x y)).symm.trans
      (valueMetric_dist A (transportedGroupValue e p) x y).symm)

-- @node: inValuedClass_transport
/-- If [B with its norm belongs to the valued-group class specified by r and N](hyp:hc),
[transporting that norm along an additive equivalence from A to B puts A in the same class](goal). -/
lemma inValuedClass_transport {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (p : AddGroupNorm B)
    {r : ℝ≥0∞} {N : ℕ} (hc : InValuedClass B p r N) :
    InValuedClass A (transportedGroupValue e p) r N := by
  have hz : ValuedGroupClassZero B p r := by
    unfold InValuedClass at hc
    split_ifs at hc with hn
    · exact hc.zero_class
    · exact hc
  let E : WithValue A (transportedGroupValue e p) ≃ₜ WithValue B p :=
    (⟨e.toEquiv, transportedGroupValue_isometry e p⟩ :
      WithValue A (transportedGroupValue e p) ≃ᵢ WithValue B p).toHomeomorph
  have : SeparableSpace (WithValue B p) := hz.separable.separable
  have hA : ValuedGroupClassZero A (transportedGroupValue e p) r :=
    ⟨⟨E.symm.surjective.denseRange.separableSpace E.symm.continuous⟩,
      ⟨fun x ↦ by
        change Tendsto (fun n : ℕ ↦ p (e (n • x)) / (n : ℝ)) atTop (𝓝 0)
        simpa only [map_nsmul] using hz.sublinear.sublinear (e x)⟩,
      fun hr x ↦ hz.bounded hr (e x)⟩
  unfold InValuedClass at hc ⊢
  split_ifs at hc ⊢ with hn
  · refine ⟨hA, fun x ↦ e.injective ?_⟩
    simpa only [map_nsmul, map_zero] using hc.annihilates (e x)
  · exact hA

-- @node: small_of_inValuedClass
/-- If [B with its norm belongs to the valued-group class specified by r and N](hyp:hc),
[its elements can be put in bijection with a set in the smallest universe](goal). -/
lemma small_of_inValuedClass {B : Type u} [AddCommGroup B] (p : AddGroupNorm B)
    {r : ℝ≥0∞} {N : ℕ} (hc : InValuedClass B p r N) : Small.{0} B := by
  have hz : ValuedGroupClassZero B p r := by
    unfold InValuedClass at hc
    split_ifs at hc with hn
    · exact hc.zero_class
    · exact hc
  have : SeparableSpace (WithValue B p) := hz.separable.separable
  exact small_of_injective (kuratowskiEmbedding.isometry (WithValue B p)).injective

-- @node: isometry_of_preservesGroupValue
/-- If [an additive map preserves the group norm of every element](hyp:hf),
[it preserves all distances for the metrics induced by the two norms](goal). -/
lemma isometry_of_preservesGroupValue {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] (p : AddGroupNorm A) (q : AddGroupNorm B)
    (f : WithValue A p →+ WithValue B q) (hf : ∀ a, q (f a) = p a) : Isometry f := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [valueMetric_dist, valueMetric_dist, ← map_sub]
  exact hf (x - y)

-- @node: value_preserving_of_isometry
/-- If [an additive map preserves distances for the two group norms](hyp:hf),
[the norm of each image equals the norm of the original element](goal). -/
lemma value_preserving_of_isometry {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] (p : AddGroupNorm A) (q : AddGroupNorm B)
    (f : WithValue A p →+ WithValue B q) (hf : Isometry f) : ∀ a, q (f a) = p a := by
  intro a
  simpa only [map_zero, valueMetric_dist, sub_zero] using hf.dist_eq a 0

-- @node: descendValuedAmalgam
/-- Suppose [the ambient group D belongs to the valued-group class specified by r and N](hyp:hc),
[the map from the universe-lifted B preserves its norm](hyp:hB),
[the map from the universe-lifted C preserves its norm](hyp:hC), and
[these maps agree on the images of A](hyp:heq).
Then [there is a group E in the smallest universe in the same class, with isometric additive
maps from B and C agreeing on A; E is finite whenever D is finite and has values in any set Q
that contains all values of D](goal). -/
lemma descendValuedAmalgam
    {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (pA : AddGroupNorm A) (pB : AddGroupNorm B) (pC : AddGroupNorm C)
    (fB : WithValue A pA →+ WithValue B pB) (fC : WithValue A pA →+ WithValue C pC)
    {D : Type u} [AddCommGroup D] (p : AddGroupNorm D)
    (iB : ULift.{u} B →+ D) (iC : ULift.{u} C →+ D)
    {r : ℝ≥0∞} {N : ℕ} (hc : InValuedClass D p r N)
    (hB : ∀ b, p (iB b) = pB b.down) (hC : ∀ c, p (iC c) = pC c.down)
    (heq : ∀ a, iB (ULift.up (fB a)) = iC (ULift.up (fC a))) :
    ∃ (E : Type) (_ : AddCommGroup E) (q : AddGroupNorm E)
      (jB : WithValue B pB →+ WithValue E q) (jC : WithValue C pC →+ WithValue E q),
      InValuedClass E q r N ∧ Isometry jB ∧ Isometry jC ∧ jB.comp fB = jC.comp fC ∧
      (Finite D → Finite E) ∧ (∀ Q, QValued D p Q → QValued E q Q) := by
  classical
  have : Small.{0} D := small_of_inValuedClass p hc
  let E := Shrink.{0} D
  let _ : AddCommGroup E := (equivShrink D).symm.addCommGroup
  let e : E ≃+ D := (equivShrink D).symm.addEquiv
  let q := transportedGroupValue e p
  let jB : WithValue B pB →+ WithValue E q :=
    e.symm.toAddMonoidHom.comp (iB.comp AddEquiv.ulift.symm.toAddMonoidHom)
  let jC : WithValue C pC →+ WithValue E q :=
    e.symm.toAddMonoidHom.comp (iC.comp AddEquiv.ulift.symm.toAddMonoidHom)
  have hjB : ∀ b, q (jB b) = pB b := by
    intro b
    change p (e (e.symm (iB (ULift.up b)))) = pB b
    rw [e.apply_symm_apply]
    exact hB _
  have hjC : ∀ c, q (jC c) = pC c := by
    intro c
    change p (e (e.symm (iC (ULift.up c)))) = pC c
    rw [e.apply_symm_apply]
    exact hC _
  refine ⟨E, inferInstance, q, jB, jC, inValuedClass_transport e p hc,
    isometry_of_preservesGroupValue pB q jB hjB,
    isometry_of_preservesGroupValue pC q jC hjC, ?_, ?_, ?_⟩
  · ext a
    exact congrArg e.symm (heq a)
  · intro hfinite
    exact Finite.of_injective e e.injective
  · intro Q hQ
    exact ⟨fun x ↦ hQ.range_mem (e x)⟩

-- @node: valuedAmalgamation_universe_down
/-- If [valued-group amalgamation holds in the given universe](hyp:ha),
[it also holds in the smallest universe, including its finite and restricted-value cases](goal). -/
lemma valuedAmalgamation_universe_down (ha : valuedAmalgamation.{u}) :
    valuedAmalgamation.{0} := by
  intro r hr N hN A B C _ _ _ pA pB pC hA hB hC fB fC hf
  let eA : ULift.{u} A ≃+ A := AddEquiv.ulift
  let eB : ULift.{u} B ≃+ B := AddEquiv.ulift
  let eC : ULift.{u} C ≃+ C := AddEquiv.ulift
  let qA := transportedGroupValue eA pA
  let qB := transportedGroupValue eB pB
  let qC := transportedGroupValue eC pC
  let gB : WithValue (ULift.{u} A) qA →+ WithValue (ULift.{u} B) qB :=
    eB.symm.toAddMonoidHom.comp (fB.comp eA.toAddMonoidHom)
  let gC : WithValue (ULift.{u} A) qA →+ WithValue (ULift.{u} C) qC :=
    eC.symm.toAddMonoidHom.comp (fC.comp eA.toAddMonoidHom)
  have hgB : Isometry gB := isometry_of_preservesGroupValue qA qB gB (by
    intro a
    exact value_preserving_of_isometry pA pB fB hf.1 a.down)
  have hgC : Isometry gC := isometry_of_preservesGroupValue qA qC gC (by
    intro a
    exact value_preserving_of_isometry pA pC fC hf.2 a.down)
  have hall := ha r hr N hN (ULift.{u} A) (ULift.{u} B) (ULift.{u} C) qA qB qC
    (inValuedClass_transport eA pA hA) (inValuedClass_transport eB pB hB)
    (inValuedClass_transport eC pC hC) gB gC ⟨hgB, hgC⟩
  have descend {D : Type u} [AddCommGroup D] (p : AddGroupNorm D)
      (iB : WithValue (ULift.{u} B) qB →+ WithValue D p)
      (iC : WithValue (ULift.{u} C) qC →+ WithValue D p)
      (hc : InValuedClass D p r N) (hiB : Isometry iB) (hiC : Isometry iC)
      (heq : iB.comp gB = iC.comp gC) :=
    descendValuedAmalgam pA pB pC fB fC p iB iC hc
      (value_preserving_of_isometry qB p iB hiB)
      (value_preserving_of_isometry qC p iC hiC)
      (fun a ↦ DFunLike.congr_fun heq (ULift.up a))
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨D, _, p, iB, iC, hc, hiB, hiC, heq⟩ := hall.1
    obtain ⟨E, instE, q, jB, jC, hc, hjB, hjC, heq, _⟩ :=
      descend p iB iC hc hiB hiC heq
    exact ⟨E, instE, q, jB, jC, hc, hjB, hjC, heq⟩
  · intro Q hQ
    have hQup : AmalgamationFiniteValueCase qB qC Q :=
      ⟨hQ.1, hQ.2.1, hQ.2.2.1, by
        have : Finite B := hQ.2.2.2.1
        infer_instance, by
        have : Finite C := hQ.2.2.2.2.1
        infer_instance,
        ⟨fun b ↦ hQ.2.2.2.2.2.1.range_mem b.down⟩,
        ⟨fun c ↦ hQ.2.2.2.2.2.2.range_mem c.down⟩⟩
    obtain ⟨D, _, p, iB, iC, hc, hfin, hv, hiB, hiC, heq⟩ := hall.2.1 Q hQup
    obtain ⟨E, instE, q, jB, jC, hc, hjB, hjC, heq, hfinE, hvE⟩ :=
      descend p iB iC hc hiB hiC heq
    exact ⟨E, instE, q, jB, jC, hc, hfinE hfin, hvE Q hv, hjB, hjC, heq⟩
  · intro hfinB hfinC
    have : Finite B := hfinB
    have : Finite C := hfinC
    obtain ⟨D, _, p, iB, iC, hc, hfin, hiB, hiC, heq⟩ :=
      hall.2.2 inferInstance inferInstance
    obtain ⟨E, instE, q, jB, jC, hc, hjB, hjC, heq, hfinE, _⟩ :=
      descend p iB iC hc hiB hiC heq
    exact ⟨E, instE, q, jB, jC, hc, hfinE hfin, hjB, hjC, heq⟩

-- @node: approximateExtensionProperty_transport
/-- If [the norm on B has the approximate extension property for the parameters r, N,
and the set of allowed values Q](hyp:ht), [the norm transported to A along an additive
equivalence has the same approximate extension property](goal). -/
lemma approximateExtensionProperty_transport
    {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p : AddGroupNorm B) {r : ℝ≥0∞} {N : ℕ} {Q : Set ℝ≥0}
    (ht : ApproximateExtensionProperty p r N Q) :
    ApproximateExtensionProperty (transportedGroupValue e p) r N Q := by
  classical
  intro H _ q hc hfin hQ K φ hφ ε hε hε1
  have : Finite H := hfin
  have : Small.{v} H := inferInstance
  let J := Shrink.{v} H
  let s : H ≃ J := equivShrink.{v, u} H
  let _ : AddCommGroup J := s.symm.addCommGroup
  let d : J ≃+ H := s.symm.addEquiv
  let qJ := transportedGroupValue d q
  let KJ : AddSubgroup (WithValue J qJ) := K.comap d.toAddMonoidHom
  let φJ : KJ →+ WithValue B p :=
    e.toAddMonoidHom.comp (φ.comp (d.toAddMonoidHom.addSubgroupComap K))
  have hφJ : Isometry φJ := by
    apply isometry_of_preservesGroupValue (injectivePullbackValue qJ KJ.subtype
      KJ.subtype_injective) p φJ
    intro k
    exact value_preserving_of_isometry
      (injectivePullbackValue q K.subtype K.subtype_injective)
      (transportedGroupValue e p) φ hφ (d.toAddMonoidHom.addSubgroupComap K k)
  have hQJ : QValued J qJ Q := ⟨fun j ↦ hQ.range_mem (d j)⟩
  obtain ⟨ψ, hψ, hdist, hclose⟩ := ht J qJ (inValuedClass_transport d q hc)
    (Finite.of_injective d d.injective) hQJ KJ φJ hφJ ε hε hε1
  let ψA : WithValue H q →+ WithValue A (transportedGroupValue e p) :=
    e.symm.toAddMonoidHom.comp (ψ.comp d.symm.toAddMonoidHom)
  have hval (x : H) : (transportedGroupValue e p) (ψA x) = p (ψ (d.symm x)) := by
    change p (e (e.symm (ψ (d.symm x)))) = _
    exact congrArg p (e.apply_symm_apply (ψ (d.symm x)))
  have hq (x : H) : qJ (d.symm x) = q x := by
    change q (d (d.symm x)) = q x
    rw [d.apply_symm_apply]
  refine ⟨ψA, e.symm.injective.comp (hψ.comp d.symm.injective),
    ⟨hε, hε1, ?_, ?_⟩, ?_⟩
  · intro x
    change (1 - ε) * q x ≤ (transportedGroupValue e p) (ψA x)
    exact (congrArg (fun z ↦ (1 - ε) * z) (hq x)).symm.le.trans
      ((hdist.lower (d.symm x)).trans (hval x).symm.le)
  · intro x
    change (transportedGroupValue e p) (ψA x) ≤ (1 + ε) * q x
    exact (hval x).le.trans ((hdist.upper (d.symm x)).trans
      (congrArg (fun z ↦ (1 + ε) * z) (hq x)).le)
  · intro k
    let kJ : KJ := ⟨d.symm k.val, by
      change d (d.symm k.val) ∈ K
      erw [d.apply_symm_apply]
      exact k.property⟩
    have hk := hclose kJ
    change p (e (ψA k - φ k)) ≤ ε
    erw [map_sub]
    change p (e (e.symm (ψ (d.symm k.val))) - e (φ k)) ≤ ε
    erw [e.apply_symm_apply]
    convert hk using 1
    congr 2
    change e (φ k) = e (φ (d.toAddMonoidHom.addSubgroupComap K kJ))
    congr 2
    apply Subtype.ext
    exact (d.apply_symm_apply k.val).symm

-- @node: transportedCompletionEquiv
/-- Given [an additive equivalence from A to B](hyp:e) and [a group norm on B](hyp:p),
[the induced additive isometry between their metric completions](goal) extends the
equivalence, with A carrying the transported norm. -/
noncomputable def transportedCompletionEquiv
    {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p : AddGroupNorm B) :
    IsometricAddEquiv (valuedCompletion A (transportedGroupValue e p))
      (valuedCompletion B p) := by
  let f : WithValue A (transportedGroupValue e p) →+ WithValue B p := e.toAddMonoidHom
  let g : WithValue B p →+ WithValue A (transportedGroupValue e p) := e.symm.toAddMonoidHom
  have hf : Isometry f := transportedGroupValue_isometry e p
  have hg : Isometry g := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    exact (hf.dist_eq (g x) (g y)).symm.trans (by
      change @dist (WithValue B p) _ (e (e.symm x)) (e (e.symm y)) =
        @dist (WithValue B p) _ x y
      exact congrArg₂ (@dist (WithValue B p) _) (e.apply_symm_apply x)
        (e.apply_symm_apply y))
  have : IsUniformAddGroup (WithValue A (transportedGroupValue e p)) :=
    SeminormedAddCommGroup.to_isUniformAddGroup
  have : IsUniformAddGroup (WithValue B p) := SeminormedAddCommGroup.to_isUniformAddGroup
  let F := f.completion hf.continuous
  let G := g.completion hg.continuous
  have hGF : ∀ x, G (F x) = x := by
    intro x
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq ((g.continuous_completion hg.continuous).comp
        (f.continuous_completion hf.continuous)) continuous_id) ?_
    intro a
    simp only [F, G, AddMonoidHom.completion_coe]
    exact congrArg (fun a : WithValue A (transportedGroupValue e p) ↦
      (a : valuedCompletion A (transportedGroupValue e p))) (e.symm_apply_apply a)
  have hFG : ∀ x, F (G x) = x := by
    intro x
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq ((f.continuous_completion hf.continuous).comp
        (g.continuous_completion hg.continuous)) continuous_id) ?_
    intro b
    simp only [F, G, AddMonoidHom.completion_coe]
    exact congrArg (fun b : WithValue B p ↦ (b : valuedCompletion B p))
      (e.apply_symm_apply b)
  exact ⟨{ toFun := F
           invFun := G
           left_inv := hGF
           right_inv := hFG
           map_add' := F.map_add }, hf.completion_map⟩

end Papers.NiemiecUniversalGroups260925151v1
