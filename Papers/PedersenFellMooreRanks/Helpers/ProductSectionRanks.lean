module
public import Papers.PedersenFellMooreRanks.Helpers.SectionComparison
public import Papers.PedersenFellMooreRanks.Helpers.WeightedPullbacks

/-!
# Local-section comparisons used in the product Fell-rank proof

Pullback along a continuous map decreases section rank when positive-element weights agree.
A tensor section with a rank-one second factor has the first section's rank, by the open
surjective projection of the product domain. The infimum and supremum lemmas include empty
section families and external infinity.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open Ordinal Set
variable (A : Type u) [NonUnitalCStarAlgebra A]

/-- [Every positive local section has weighted space rank at least one](goal). -/
lemma product_one_le_section {t : AlgebraDual.{u, u} A} (s : PositiveLocalSection A t) :
    1 ≤ spaceRank s.weight := by
  let x : s.U := ⟨t, s.data.2.2.1⟩
  have hpos : 0 < s.weight x :=
    ENat.toNat_pos (ne_of_gt (s.data.2.2.2.1 t s.data.2.2.1).1)
      (ne_of_lt (s.data.2.2.2.1 t s.data.2.2.1).2)
  calc
    (1 : Ordinal.{u + 1}) ≤ (s.weight x : Ordinal.{u + 1}) := by
      exact_mod_cast Nat.succ_le_iff.mpr hpos
    _ ≤ pointRank s.weight x := le_add_left le_rfl
    _ ≤ spaceRank s.weight := Ordinal.le_iSup (pointRank s.weight) x

/-- If [the C*-algebra is separable and of Type I](hyp:hA), then [its Fell rank at a dual
point is no greater than the weighted space rank of any positive local section there](goal). -/
lemma product_pointFellRank_le_section (hA : Assumptions.pin_26 A)
    {t : AlgebraDual.{u, u} A} (s : PositiveLocalSection A t) :
    pointFellRank A hA t ≤ (spaceRank s.weight : WithTop Ordinal.{u + 1}) := by
  classical
  have hs : Nonempty (PositiveLocalSection A t) := ⟨s⟩
  rw [pointFellRank, ordinalInfimum, if_pos hs]
  exact WithTop.coe_le_coe.mpr (csInf_le' (Set.mem_range_self s))

/-- If [the C*-algebra is separable and of Type I](hyp:hA) and [an ordinal, possibly infinity,
is a lower bound for the weighted space ranks of all positive local sections at a dual
point](hyp:hr), then [it is a lower bound for the Fell rank at that point](goal). -/
lemma product_le_pointFellRank (hA : Assumptions.pin_26 A)
    {t : AlgebraDual.{u, u} A} (r : WithTop Ordinal.{u + 1})
    (hr : ∀ s : PositiveLocalSection A t, r ≤ (spaceRank s.weight : WithTop Ordinal.{u + 1})) :
    r ≤ pointFellRank A hA t := by
  classical
  by_cases hs : Nonempty (PositiveLocalSection A t)
  · rw [pointFellRank, ordinalInfimum, if_pos hs]
    cases r with
    | top => exact (WithTop.not_top_le_coe _ (hr (Classical.choice hs))).elim
    | coe r =>
      apply WithTop.coe_le_coe.mpr
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨s, rfl⟩
      exact WithTop.coe_le_coe.mp (hr s)
  · rw [pointFellRank, ordinalInfimum, if_neg hs]
    exact le_top

/-- If [the C*-algebra is separable and of Type I](hyp:hA), then [the Fell rank at any
dual point is at most the Fell rank of the algebra](goal). -/
lemma product_pointFellRank_le_global (hA : Assumptions.pin_26 A)
    (t : AlgebraDual.{u, u} A) : pointFellRank A hA t ≤ algebraFellRank A hA := by
  classical
  unfold algebraFellRank
  split_ifs with ht
  · exact le_top
  · cases hp : pointFellRank A hA t with
    | top => exact (ht ⟨t, hp⟩).elim
    | coe r =>
      apply WithTop.coe_le_coe.mpr
      simpa only [hp, WithTop.untopD_coe] using
        Ordinal.le_iSup (fun q : AlgebraDual.{u, u} A ↦ (pointFellRank A hA q).untopD 0) t

/-- If [the C*-algebra is separable and of Type I](hyp:hA) and [all its pointwise Fell ranks
are bounded above by a given ordinal or infinity](hyp:hr), then [the Fell rank of the
algebra is bounded above by that same value](goal). -/
lemma product_globalFellRank_le (hA : Assumptions.pin_26 A)
    (r : WithTop Ordinal.{u + 1})
    (hr : ∀ t : AlgebraDual.{u, u} A, pointFellRank A hA t ≤ r) :
    algebraFellRank A hA ≤ r := by
  classical
  cases r with
  | top => exact le_top
  | coe r =>
    have hnot : ¬ ∃ t : AlgebraDual.{u, u} A, pointFellRank A hA t = ⊤ := by
      rintro ⟨t, ht⟩
      exact WithTop.not_top_le_coe _ (ht ▸ hr t)
    rw [algebraFellRank, if_neg hnot]
    apply WithTop.coe_le_coe.mpr
    apply Ordinal.iSup_le
    intro t
    cases hp : pointFellRank A hA t with
    | top => exact (hnot ⟨t, hp⟩).elim
    | coe q =>
      have hq := hr t
      rw [hp] at hq
      simpa only [hp, WithTop.untopD_coe] using WithTop.coe_le_coe.mp hq

/-- If [the C*-algebra is separable and of Type I](hyp:hA) and [its Fell rank at a dual
point is at most one](hyp:ht), then [there is a positive local section at that point
whose weighted space rank is exactly one](goal). -/
lemma product_exists_rank_one_section (hA : Assumptions.pin_26 A)
    (t : AlgebraDual.{u, u} A) (ht : pointFellRank A hA t ≤ 1) :
    ∃ s : PositiveLocalSection A t, spaceRank s.weight = 1 := by
  classical
  have hs : Nonempty (PositiveLocalSection A t) := by
    by_contra hn
    simp only [pointFellRank, ordinalInfimum, if_neg hn] at ht
    exact WithTop.not_top_le_coe _ ht
  have := hs
  obtain ⟨s, hsmin⟩ := csInf_mem (Set.range_nonempty
    (fun s : PositiveLocalSection A t ↦ spaceRank s.weight))
  refine ⟨s, le_antisymm ?_ (product_one_le_section A s)⟩
  rw [pointFellRank, ordinalInfimum, if_pos hs, ← hsmin] at ht
  exact WithTop.coe_le_coe.mp ht

/-- Suppose [the target space has a countable base](hyp:hX), [the given extended-natural-valued
function is a weight on it](hyp:hw), and a map into that space is [continuous](hyp:hf) and
[injective](hyp:hinj). If [the source space also has a countable base](hyp:hY), then
[composing the weight with this map gives a weight on the source](goal). -/
lemma product_weight_comp_injective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (w : X → ℕ∞) (hX : SecondCountableTopology X) (hw : Weight X w hX)
    (f : Y → X) (hf : Continuous f) (hinj : Function.Injective f)
    (hY : SecondCountableTopology Y) : Weight Y (fun y ↦ w (f y)) hY := by
  refine ⟨?_⟩
  intro z
  let e : sequenceLimits Y z ↪ sequenceLimits X (fun n ↦ f (z n)) :=
    ⟨fun y ↦ ⟨f y.1, (hf.tendsto y.1).comp y.2⟩,
      fun y y' h ↦ Subtype.ext (hinj
        (congrArg (fun x : sequenceLimits X (fun n ↦ f (z n)) ↦ x.1) h))⟩
  apply le_trans ?_ (hw.inequality (fun n ↦ f (z n)))
  apply iSup_le
  intro E
  calc
    ∑ y ∈ E, w (f y.1) = ∑ x ∈ E.map e, w x.1 := by rw [Finset.sum_map]; rfl
    _ ≤ _ := le_iSup (fun E : Finset (sequenceLimits X (fun n ↦ f (z n))) ↦
      ∑ x ∈ E, w x.1) (E.map e)

/-- For [a C*-algebra](hyp:A) that [is separable and of Type I](hyp:hA),
[an element of the algebra](hyp:a) that [is positive](hyp:ha), and
[a set of dual points](hyp:U) that [is open](hyp:hU) and [contains the base point](hyp:ht),
assume [the element's weights throughout this set are positive and finite](hyp:hw).
The [resulting positive local section](goal) uses this element on this open set, with
[a countable base on the dual inherited from the separable Type I assumptions](step:1). -/
noncomputable def productSectionOfOpen {t : AlgebraDual.{u, u} A}
    (hA : Assumptions.pin_26 A) (a : A) (ha : IsPositive A a)
    (U : Set (AlgebraDual.{u, u} A)) (hU : IsOpen U) (ht : t ∈ U)
    (hw : ∀ q ∈ U, 0 < positiveElementWeight A hA a ha q ∧
      positiveElementWeight A hA a ha q < ⊤) : PositiveLocalSection A t := by
  have hF := separableTypeIDual_is_fellSpace A hA
  letI : SecondCountableTopology (AlgebraDual.{u, u} A) := hF.secondCountable
  have hwglobal : Weight (AlgebraDual.{u, u} A) (positiveElementWeight A hA a ha)
      hF.secondCountable := ⟨positiveElementWeight_weight_inequality A hA a ha⟩
  exact ⟨hA, ⟨(U, ⟨a, ha⟩), hU, ht, hw, ⟨inferInstance,
    product_weight_comp_injective _ hF.secondCountable hwglobal
      (fun q : U ↦ q.1) continuous_subtype_val Subtype.val_injective inferInstance⟩⟩⟩

/-- If [a positive local section has weighted space rank one](hyp:hs), then [its weight
at every point of its domain equals one](goal). -/
lemma product_section_rank_one_weight {t : AlgebraDual.{u, u} A}
    (s : PositiveLocalSection A t) (hs : spaceRank s.weight = 1) (x : s.U) :
    s.weight x = 1 := by
  have hpos : 0 < s.weight x :=
    ENat.toNat_pos (ne_of_gt (s.data.2.2.2.1 x.1 x.2).1)
      (ne_of_lt (s.data.2.2.2.1 x.1 x.2).2)
  have hle : (s.weight x : Ordinal.{u + 1}) ≤ 1 :=
    (le_add_left (le_refl (s.weight x : Ordinal.{u + 1}))).trans
      ((Ordinal.le_iSup (pointRank s.weight) x).trans_eq hs)
  exact Nat.le_antisymm (by exact_mod_cast hle) (Nat.succ_le_iff.mpr hpos)

variable {A}
/-- If [an element of a C*-algebra is positive](hyp:hb), then [its image under a
complex-linear map preserving products and adjoints is positive](goal). -/
lemma product_isPositive_map {B : Type u} [NonUnitalCStarAlgebra B]
    (p : B →⋆ₙₐ[ℂ] A) {b : B} (hb : IsPositive B b) : IsPositive A (p b) := by
  obtain ⟨c, rfl⟩ := hb
  exact ⟨p c, by rw [map_mul, map_star]⟩

/-- Suppose [the target algebra is a separable Type I C*-algebra](hyp:hA) and
[the source algebra is a separable Type I C*-algebra](hyp:hB).
If [a map from the target dual to the source dual is continuous](hyp:hf)
and [weights of positive elements agree after applying the algebra map and the dual map](hyp:hw),
then [the Fell rank at a target dual point is at most the Fell rank at its image](goal). -/
lemma product_pointFellRank_pullback_le {B : Type u} [NonUnitalCStarAlgebra B]
    (hA : Assumptions.pin_26 A) (hB : Assumptions.pin_26 B)
    (p : B →⋆ₙₐ[ℂ] A) (f : AlgebraDual.{u, u} A → AlgebraDual.{u, u} B)
    (hf : Continuous f)
    (hw : ∀ b (hb : IsPositive B b) x,
      positiveElementWeight A hA (p b) (product_isPositive_map p hb) x =
        positiveElementWeight B hB b hb (f x))
    (t : AlgebraDual.{u, u} A) : pointFellRank A hA t ≤ pointFellRank B hB (f t) := by
  apply product_le_pointFellRank B hB
  intro s
  let r : PositiveLocalSection A t := productSectionOfOpen A hA (p s.element)
    (product_isPositive_map p s.data.1.2.2) (f ⁻¹' s.U) (s.data.2.1.preimage hf)
    s.data.2.2.1 (by
      intro q hq
      rw [hw s.element s.data.1.2.2 q]
      exact s.data.2.2.2.1 (f q) hq)
  let F : r.U → s.U := fun x ↦ ⟨f x.1, x.2⟩
  have hF : Continuous F := by fun_prop
  have hrw : r.weight = s.weight ∘ F := by
    funext x
    change (positiveElementWeight A hA (p s.element) _ x.1).toNat =
      (positiveElementWeight B s.algebra_domain s.element _ (f x.1)).toNat
    rw [hw s.element s.data.1.2.2 x.1]
  have hs := positiveLocalSection_preliminary_of_fellSpace B
    (separableTypeIDual_is_fellSpace B hB) s
  have hle := spaceRank_comp_le F hF s.weight hs
  rw [← hrw] at hle
  exact (product_pointFellRank_le_section A hA r).trans (WithTop.coe_le_coe.mpr hle)

/-- Given [a homeomorphism from a space onto a product of two spaces](hyp:e) and
[a subset of the first factor](hyp:U) and [a subset of the second](hyp:V), the
[restricted homeomorphism](goal) identifies the inverse image of their product with
the product of the two subsets, each with its subspace topology. -/
noncomputable def productSectionDomainEquiv {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Z ≃ₜ X × Y) (U : Set X) (V : Set Y) :
    (e ⁻¹' (U ×ˢ V)) ≃ₜ U × V where
  toFun z := (⟨(e z.1).1, z.2.1⟩, ⟨(e z.1).2, z.2.2⟩)
  invFun xy := ⟨e.symm (xy.1.1, xy.2.1), by simp⟩
  left_inv z := by apply Subtype.ext; exact e.symm_apply_apply z.1
  right_inv xy := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Suppose [the first algebra is a separable Type I C*-algebra](hyp:hA),
[the second algebra is a separable Type I C*-algebra](hyp:hB), and
[the resulting algebra is a separable Type I C*-algebra](hyp:hC),
and the resulting dual is identified with the product of
the factor duals. If [the tensor operation preserves positivity](hyp:hpos),
[positive-element weights multiply under this identification](hyp:hw), and [the second
algebra has Fell rank at most one](hyp:hBone), then [the Fell rank at each resulting dual
point is at most the Fell rank at its first coordinate](goal). -/
lemma product_pointFellRank_tensor_le {B C : Type u}
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (hA : Assumptions.pin_26 A) (hB : Assumptions.pin_26 B) (hC : Assumptions.pin_26 C)
    (e : AlgebraDual.{u, u} C ≃ₜ AlgebraDual.{u, u} A × AlgebraDual.{u, u} B)
    (tensor : A → B → C)
    (hpos : ∀ a b, IsPositive A a → IsPositive B b → IsPositive C (tensor a b))
    (hw : ∀ a b (ha : IsPositive A a) (hb : IsPositive B b) z,
      positiveElementWeight C hC (tensor a b) (hpos a b ha hb) z =
        positiveElementWeight A hA a ha (e z).1 * positiveElementWeight B hB b hb (e z).2)
    (hBone : algebraFellRank B hB ≤ 1) (z : AlgebraDual.{u, u} C) :
    pointFellRank C hC z ≤ pointFellRank A hA (e z).1 := by
  obtain ⟨sB, hsB⟩ := product_exists_rank_one_section B hB (e z).2
    ((product_pointFellRank_le_global B hB _).trans hBone)
  have hwB (q : AlgebraDual.{u, u} B) (hq : q ∈ sB.U) :
      positiveElementWeight B hB sB.element sB.data.1.2.2 q = 1 := by
    have h := product_section_rank_one_weight B sB hsB ⟨q, hq⟩
    have hfin : positiveElementWeight B hB sB.element sB.data.1.2.2 q ≠ ⊤ :=
      ne_of_lt (sB.data.2.2.2.1 q hq).2
    calc
      _ = (sB.weight ⟨q, hq⟩ : ℕ∞) := (ENat.natCast_toNat hfin).symm
      _ = 1 := by rw [h]; rfl
  apply product_le_pointFellRank A hA
  intro sA
  let U := e ⁻¹' (sA.U ×ˢ sB.U)
  have hU : IsOpen U := (sA.data.2.1.prod sB.data.2.1).preimage e.continuous
  have hzU : z ∈ U := ⟨sA.data.2.2.1, sB.data.2.2.1⟩
  let c := tensor sA.element sB.element
  have hc : IsPositive C c := hpos _ _ sA.data.1.2.2 sB.data.1.2.2
  let r : PositiveLocalSection C z := productSectionOfOpen C hC c hc U hU hzU (by
    intro q hq
    dsimp [c]
    rw [hw sA.element sB.element sA.data.1.2.2 sB.data.1.2.2 q,
      hwB (e q).2 hq.2, mul_one]
    exact sA.data.2.2.2.1 (e q).1 hq.1)
  let E : r.U ≃ₜ sA.U × sB.U := productSectionDomainEquiv e sA.U sB.U
  let F : r.U → sA.U := fun x ↦ (E x).1
  have hF : Continuous F := continuous_fst.comp E.continuous
  have hFopen : IsOpenMap F := isOpenMap_fst.comp E.isOpenMap
  have hFsurj : Function.Surjective F := by
    intro x
    refine ⟨E.symm (x, ⟨(e z).2, sB.data.2.2.1⟩), ?_⟩
    exact congrArg Prod.fst (E.apply_symm_apply _)
  have hrw : r.weight = sA.weight ∘ F := by
    funext x
    change (positiveElementWeight C hC c hc x.1).toNat =
      (positiveElementWeight A sA.algebra_domain sA.element sA.data.1.2.2 (e x.1).1).toNat
    dsimp [c]
    rw [hw sA.element sB.element sA.data.1.2.2 sB.data.1.2.2 x.1,
      hwB (e x.1).2 x.2.2, mul_one]
  have hrank := spaceRank_openMap_comp F hF hFopen hFsurj sA.weight
  rw [← hrw] at hrank
  exact (product_pointFellRank_le_section C hC r).trans_eq (congrArg WithTop.some hrank)

end Papers.PedersenFellMooreRanks
