module

public import Papers.DixmierSpectra260926319v2.Certificate.QuasiStateWeakStarPolish
public import Mathlib.Topology.GDelta.Basic

/-!
# The weak-star pure-state space

In the compact quasi-state space, the nonextreme points form a countable
union of compact images of nontrivial convex combinations. Removing the
zero functional gives the actual pure states in the weak-star topology.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace
open Toolkit.Tricks.Analysis.Normed

universe u

private theorem polishSpace_subtype_of_isGDelta {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {s : Set X} (hs : IsGδ s) : PolishSpace s := by
  obtain ⟨U, hU, rfl⟩ := hs.eq_iInter_nat
  letI : ∀ n, PolishSpace (U n) := fun n => (hU n).polishSpace
  let embed (x : (⋂ n, U n : Set X)) (n : ℕ) : U n :=
    ⟨x.val, mem_iInter.mp x.property n⟩
  have hEmbedContinuous : Continuous embed :=
    continuous_pi fun n => continuous_subtype_val.subtype_mk (fun x => mem_iInter.mp x.property n)
  let project (y : ∀ n, U n) : X := (y 0).val
  have hProject : Continuous project := continuous_subtype_val.comp (continuous_apply 0)
  have hEmbedding : IsEmbedding embed :=
    IsEmbedding.of_comp hEmbedContinuous hProject
      (show IsEmbedding (Subtype.val : (⋂ n, U n : Set X) → X) from IsEmbedding.subtypeVal)
  have hRange : range embed = ⋂ n, {y : ∀ k, U k | (y n).val = (y 0).val} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_iInter.mpr fun _ => rfl
    · intro hy
      have hMember : ∀ n, y ∈ {z : ∀ k, U k | (z n).val = (z 0).val} :=
        mem_iInter.mp hy
      have hAgree : ∀ n, (y n).val = (y 0).val := fun n => hMember n
      let x : (⋂ n, U n : Set X) := ⟨(y 0).val, mem_iInter.mpr fun n =>
        (hAgree n) ▸ (y n).property⟩
      exact ⟨x, funext fun n => Subtype.ext (hAgree n).symm⟩
  have hClosed : IsClosed (range embed) := by
    rw [hRange]
    exact isClosed_iInter fun n =>
      isClosed_eq (continuous_subtype_val.comp (continuous_apply n)) hProject
  exact (show IsClosedEmbedding embed from ⟨hEmbedding, hClosed⟩).polishSpace

/-- The pure states form a Gδ in the weak-star compact quasi-state space.
The carrier uses the existing nonzero extreme-point predicate. -/
theorem isGDelta_pureState_in_quasiStateSpace (A : Type u)
    [NonUnitalCStarAlgebra A] [SeparableSpace A] :
    IsGδ ((Subtype.val : quasiStateSpace A → WeakDual ℂ A) ⁻¹' {f | IsPureState f}) := by
  classical
  let Q := quasiStateSpace A
  letI : PolishSpace Q := polishSpace_quasiStateSpace A
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp isCompact_quasiStateSpace
  letI := upgradeIsCompletelyMetrizable Q
  let gap (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hGap (n : ℕ) : 0 < gap n := by
    exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
  let parameters (n : ℕ) : Set (ℝ × Q × Q) :=
    Icc (gap n) (1 - gap n) ×ˢ {p : Q × Q | gap n ≤ dist p.1 p.2}
  have hCompact (n : ℕ) : IsCompact (parameters n) :=
    isCompact_Icc.prod ((isClosed_le continuous_const continuous_dist).isCompact)
  let combine (p : ℝ × Q × Q) : WeakDual ℂ A :=
    (1 - p.1) • p.2.1.val + p.1 • p.2.2.val
  have hContinuous : Continuous combine := by
    apply WeakDual.continuous_of_continuous_eval
    intro a
    change Continuous (fun p : ℝ × Q × Q =>
      (1 - p.1) • p.2.1.val a + p.1 • p.2.2.val a)
    have hEval : Continuous (fun f : Q => f.val a) :=
      (WeakDual.eval_continuous a).comp continuous_subtype_val
    exact ((continuous_const.sub continuous_fst).smul
      (hEval.comp (continuous_fst.comp continuous_snd))).add
        (continuous_fst.smul (hEval.comp (continuous_snd.comp continuous_snd)))
  let bad (n : ℕ) : Set Q := (Subtype.val : Q → WeakDual ℂ A) ⁻¹' (combine '' parameters n)
  have hBad (n : ℕ) : IsClosed (bad n) :=
    ((hCompact n).image hContinuous).isClosed.preimage continuous_subtype_val
  have hExtreme (f : Q) :
      f.val ∈ (quasiStateSpace A).extremePoints ℝ ↔ f ∈ ⋂ n, (bad n)ᶜ := by
    constructor
    · intro h
      apply mem_iInter.mpr
      intro n
      rintro ⟨⟨t, x, y⟩, hp, he⟩
      have ht : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨(hGap n).trans_le hp.1.1, hp.1.2.trans_lt (sub_lt_self 1 (hGap n))⟩
      have hSegment : f.val ∈ openSegment ℝ x.val y.val :=
        (openSegment_eq_image ℝ x.val y.val).symm ▸ ⟨t, ht, he⟩
      obtain ⟨hx, hy⟩ := (mem_extremePoints.mp h).2 _ x.property _ y.property hSegment
      have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      have hDistance : gap n ≤ dist x y := hp.2
      exact (not_le_of_gt (hGap n)) (by simpa only [hxy, dist_self] using hDistance)
    · intro h
      apply mem_extremePoints.mpr
      refine ⟨f.property, ?_⟩
      intro x hx y hy hSegment
      by_cases hxy : x = y
      · subst y
        have hf : f.val = x := by simpa only [openSegment_same, mem_singleton_iff] using hSegment
        exact ⟨hf.symm, hf.symm⟩
      · obtain ⟨t, ht, he⟩ : f.val ∈
            (fun a : ℝ => (1 - a) • x + a • y) '' Ioo 0 1 :=
          openSegment_eq_image ℝ x y ▸ hSegment
        let x' : Q := ⟨x, hx⟩
        let y' : Q := ⟨y, hy⟩
        have hd : 0 < dist x' y' := dist_pos.mpr fun e => hxy (congrArg Subtype.val e)
        have hSmall : 0 < min t (min (1 - t) (dist x' y')) :=
          lt_min ht.1 (lt_min (sub_pos.mpr ht.2) hd)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hSmall
        have hn' : gap n ≤ min t (min (1 - t) (dist x' y')) := hn.le
        have hl : gap n ≤ t := hn'.trans (min_le_left _ _)
        have hr : t ≤ 1 - gap n := le_sub_comm.mp
          ((hn'.trans (min_le_right _ _)).trans (min_le_left _ _))
        have hs : gap n ≤ dist x' y' := (hn'.trans (min_le_right _ _)).trans (min_le_right _ _)
        have hf : f ∈ bad n := ⟨(t, x', y'), ⟨⟨hl, hr⟩, hs⟩, he⟩
        exact ((mem_iInter.mp h n) hf).elim
  have hNonzero : IsOpen {f : Q | f.val ≠ 0} :=
    (isClosed_eq continuous_subtype_val continuous_const :
      IsClosed {f : Q | f.val = 0}).isOpen_compl
  have hEq : ((Subtype.val : Q → WeakDual ℂ A) ⁻¹' {f | IsPureState f}) =
      {f : Q | f.val ≠ 0} ∩ ⋂ n, (bad n)ᶜ := by
    ext f
    exact and_congr_right fun _ => hExtreme f
  rw [hEq]
  exact hNonzero.isGδ.inter (IsGδ.iInter_of_isOpen fun n => (hBad n).isOpen_compl)

/-- The original subtype of pure states of a separable C*-algebra is
Polish with its induced weak-star topology. -/
theorem polishSpace_pureStateWeakStar (A : Type u)
    [NonUnitalCStarAlgebra A] [SeparableSpace A] :
    PolishSpace {f : WeakDual ℂ A // IsPureState f} := by
  let Q := quasiStateSpace A
  let S : Set (WeakDual ℂ A) := {f | IsPureState f}
  let T : Set Q := (Subtype.val : Q → WeakDual ℂ A) ⁻¹' S
  letI : PolishSpace Q := polishSpace_quasiStateSpace A
  letI : PolishSpace T := polishSpace_subtype_of_isGDelta (isGDelta_pureState_in_quasiStateSpace A)
  let e : S ≃ₜ T :=
    { toFun := fun f => ⟨⟨f.val, extremePoints_subset f.property.2⟩, f.property⟩
      invFun := fun f => ⟨f.val.val, f.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      continuous_toFun :=
        (continuous_subtype_val.subtype_mk (fun f : S => extremePoints_subset f.property.2)).subtype_mk
          (fun f : S => f.property)
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun f : T => f.property) }
  exact e.isClosedEmbedding.polishSpace

end Papers.DixmierSpectra260926319v2.Certificate
