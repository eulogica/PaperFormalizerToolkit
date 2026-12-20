module

public import Papers.DixmierSpectra260926319v2.Certificate.ClasswiseCorePasting
public import Mathlib.Data.Set.UnionLift
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Unions of increasing classwise equivalent quotient pieces

Coherent quotient maps glue on the countable unions. On representatives
the lifts need only commute with the quotient maps, so they are glued
after restricting each lift to its disjointed piece.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

private theorem exists_coherent_iUnionMap
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {H : ℕ → Set A} {K : ℕ → Set B} (hMonoH : Monotone H) (hMonoK : Monotone K)
    (hMeasH : ∀ n, MeasurableSet (H n))
    (e : ∀ n, H n → K n) (hMeas : ∀ n, Measurable (e n))
    (hExt : ∀ m n (hmn : m ≤ n) (x : H m),
      e n (inclusion (hMonoH hmn) x) = inclusion (hMonoK hmn) (e m x)) :
    ∃ F : (⋃ n, H n : Set A) → (⋃ n, K n : Set B),
      Measurable F ∧ ∀ n (x : H n),
        F (inclusion (subset_iUnion H n) x) = inclusion (subset_iUnion K n) (e n x) := by
  let g (n : ℕ) (x : H n) : (⋃ n, K n : Set B) :=
    inclusion (subset_iUnion K n) (e n x)
  have hg (n : ℕ) : Measurable (g n) :=
    (measurable_inclusion (subset_iUnion K n)).comp (hMeas n)
  have hAgree (i j : ℕ) (x : A) (hxi : x ∈ H i) (hxj : x ∈ H j) :
      g i ⟨x, hxi⟩ = g j ⟨x, hxj⟩ := by
    apply Subtype.ext
    have hi := congrArg Subtype.val (hExt i (max i j) (le_max_left i j) ⟨x, hxi⟩)
    have hj := congrArg Subtype.val (hExt j (max i j) (le_max_right i j) ⟨x, hxj⟩)
    exact hi.symm.trans hj
  have hCover : (⋃ n, H n) ⊆ ⋃ n, H n := fun _ hx ↦ hx
  let F := iUnionLift H g hAgree (⋃ n, H n) hCover
  refine ⟨F, measurable_iUnionLift hAgree hCover hMeasH hg, ?_⟩
  intro n x
  exact iUnionLift_of_mem (inclusion (subset_iUnion H n) x) x.property

private theorem exists_disjointed_iUnionLift
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (S : ℕ → Set A) (hMeasS : ∀ n, MeasurableSet (S n))
    (f : ∀ n, S n → B) (hMeas : ∀ n, Measurable (f n))
    (U : Set A) (hU : U = ⋃ n, S n) :
    ∃ F : U → B, Measurable F ∧ ∀ x : U,
      ∃ (n : ℕ) (hx : x.val ∈ S n), F x = f n ⟨x.val, hx⟩ := by
  let D := disjointed S
  let g (n : ℕ) (x : D n) : B := f n (inclusion (disjointed_subset S n) x)
  have hg (n : ℕ) : Measurable (g n) :=
    (hMeas n).comp (measurable_inclusion (disjointed_subset S n))
  have hAgree (i j : ℕ) (x : A) (hi : x ∈ D i) (hj : x ∈ D j) :
      g i ⟨x, hi⟩ = g j ⟨x, hj⟩ := by
    by_cases he : i = j
    · subst j
      rfl
    · exact (Set.disjoint_left.mp (disjoint_disjointed S he) hi hj).elim
  have hUnion : (⋃ n, D n) = ⋃ n, S n := iUnion_disjointed
  have hCover : U ⊆ ⋃ n, D n := by
    intro x hx
    rw [hUnion]
    exact hU ▸ hx
  let F := iUnionLift D g hAgree U hCover
  refine ⟨F, measurable_iUnionLift hAgree hCover (MeasurableSet.disjointed hMeasS) hg, ?_⟩
  intro x
  obtain ⟨n, hx⟩ := mem_iUnion.mp (hCover x.property)
  exact ⟨n, disjointed_subset S n hx, iUnionLift_of_mem x hx⟩

namespace ClasswiseBorelPieceEquivalence

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {H : ℕ → Set (Quotient P.relation)} {K : ℕ → Set (Quotient R.relation)}

private theorem exists_iUnion_forwardLift
    (hMeasH : ∀ n, MeasurableSet (H n))
    (e : ∀ n, ClasswiseBorelPieceEquivalence P R (H n) (K n))
    (F : (⋃ n, H n : Set (Quotient P.relation)) → (⋃ n, K n : Set (Quotient R.relation)))
    (hExt : ∀ n (x : H n),
      F (inclusion (subset_iUnion H n) x) =
        inclusion (subset_iUnion K n) ((e n).quotientEquiv x)) :
    ∃ L : (P.quotientMap ⁻¹' (⋃ n, H n) : Set X) → (R.quotientMap ⁻¹' (⋃ n, K n) : Set Y),
      Measurable L ∧ ∀ x, pieceQuotientMap R (⋃ n, K n) (L x) =
        F (pieceQuotientMap P (⋃ n, H n) x) := by
  let S (n : ℕ) := P.quotientMap ⁻¹' H n
  let U := P.quotientMap ⁻¹' (⋃ n, H n)
  let f (n : ℕ) (x : S n) : (R.quotientMap ⁻¹' (⋃ n, K n) : Set Y) :=
    inclusion (preimage_mono (subset_iUnion K n)) ((e n).forwardLift x)
  have hf (n : ℕ) : Measurable (f n) :=
    (measurable_inclusion (preimage_mono (subset_iUnion K n))).comp (e n).measurable_forwardLift
  obtain ⟨L, hL, hLocal⟩ := exists_disjointed_iUnionLift S
    (fun n ↦ P.measurable_quotientMap (hMeasH n)) f hf U preimage_iUnion
  refine ⟨L, hL, ?_⟩
  intro x
  obtain ⟨n, hx, hApply⟩ := hLocal x
  let xₙ : S n := ⟨x.val, hx⟩
  calc
    _ = inclusion (subset_iUnion K n) (pieceQuotientMap R (K n) ((e n).forwardLift xₙ)) := by
      rw [hApply] <;> rfl
    _ = inclusion (subset_iUnion K n) ((e n).quotientEquiv (pieceQuotientMap P (H n) xₙ)) :=
      congrArg (inclusion (subset_iUnion K n)) ((e n).forward_commutes xₙ)
    _ = F (pieceQuotientMap P (⋃ n, H n) x) :=
      (hExt n (pieceQuotientMap P (H n) xₙ)).symm

/-- Glue a coherent sequence of classwise equivalences on increasing measurable
cores. The union equivalence and its inverse agree exactly on all quotient stages. -/
theorem exists_iUnion (hMonoH : Monotone H) (hMonoK : Monotone K)
    (hMeasH : ∀ n, MeasurableSet (H n)) (hMeasK : ∀ n, MeasurableSet (K n))
    (e : ∀ n, ClasswiseBorelPieceEquivalence P R (H n) (K n))
    (hExt : ∀ m n (hmn : m ≤ n) (x : H m),
      (e n).quotientEquiv (inclusion (hMonoH hmn) x) =
        inclusion (hMonoK hmn) ((e m).quotientEquiv x)) :
    ∃ E : ClasswiseBorelPieceEquivalence P R (⋃ n, H n) (⋃ n, K n),
      (∀ n (x : H n), E.quotientEquiv (inclusion (subset_iUnion H n) x) =
        inclusion (subset_iUnion K n) ((e n).quotientEquiv x)) ∧
      ∀ n (y : K n), E.quotientEquiv.symm (inclusion (subset_iUnion K n) y) =
        inclusion (subset_iUnion H n) ((e n).quotientEquiv.symm y) := by
  have hInvExt (m n : ℕ) (hmn : m ≤ n) (y : K m) :
      (e n).quotientEquiv.symm (inclusion (hMonoK hmn) y) =
        inclusion (hMonoH hmn) ((e m).quotientEquiv.symm y) := by
    apply (e n).quotientEquiv.injective
    calc
      _ = inclusion (hMonoK hmn) y := (e n).quotientEquiv.apply_symm_apply _
      _ = inclusion (hMonoK hmn) ((e m).quotientEquiv ((e m).quotientEquiv.symm y)) :=
        congrArg (inclusion (hMonoK hmn)) ((e m).quotientEquiv.apply_symm_apply y).symm
      _ = _ := (hExt m n hmn ((e m).quotientEquiv.symm y)).symm
  obtain ⟨F, hF, hFExt⟩ := exists_coherent_iUnionMap hMonoH hMonoK hMeasH
    (fun n ↦ (e n).quotientEquiv) (fun n ↦ (e n).quotientEquiv.measurable) hExt
  obtain ⟨G, hG, hGExt⟩ := exists_coherent_iUnionMap hMonoK hMonoH hMeasK
    (fun n ↦ (e n).quotientEquiv.symm) (fun n ↦ (e n).quotientEquiv.symm.measurable) hInvExt
  have hLeft : Function.LeftInverse G F := by
    intro x
    obtain ⟨n, hn⟩ := mem_iUnion.mp x.property
    let xₙ : H n := ⟨x.val, hn⟩
    have hEq : inclusion (subset_iUnion H n) xₙ = x := Subtype.ext rfl
    calc
      G (F x) = G (F (inclusion (subset_iUnion H n) xₙ)) := congrArg (G ∘ F) hEq.symm
      _ = G (inclusion (subset_iUnion K n) ((e n).quotientEquiv xₙ)) :=
        congrArg G (hFExt n xₙ)
      _ = inclusion (subset_iUnion H n) ((e n).quotientEquiv.symm ((e n).quotientEquiv xₙ)) :=
        hGExt n ((e n).quotientEquiv xₙ)
      _ = x := (congrArg (inclusion (subset_iUnion H n))
        ((e n).quotientEquiv.symm_apply_apply xₙ)).trans hEq
  have hRight : Function.RightInverse G F := by
    intro y
    obtain ⟨n, hn⟩ := mem_iUnion.mp y.property
    let yₙ : K n := ⟨y.val, hn⟩
    have hEq : inclusion (subset_iUnion K n) yₙ = y := Subtype.ext rfl
    calc
      F (G y) = F (G (inclusion (subset_iUnion K n) yₙ)) := congrArg (F ∘ G) hEq.symm
      _ = F (inclusion (subset_iUnion H n) ((e n).quotientEquiv.symm yₙ)) :=
        congrArg F (hGExt n yₙ)
      _ = inclusion (subset_iUnion K n) ((e n).quotientEquiv ((e n).quotientEquiv.symm yₙ)) :=
        hFExt n ((e n).quotientEquiv.symm yₙ)
      _ = y := (congrArg (inclusion (subset_iUnion K n))
        ((e n).quotientEquiv.apply_symm_apply yₙ)).trans hEq
  let E : (⋃ n, H n : Set (Quotient P.relation)) ≃ᵐ (⋃ n, K n : Set (Quotient R.relation)) :=
    ⟨⟨F, G, hLeft, hRight⟩, hF, hG⟩
  obtain ⟨L, hL, hCommL⟩ := exists_iUnion_forwardLift hMeasH e F hFExt
  obtain ⟨J, hJ, hCommJ⟩ := exists_iUnion_forwardLift hMeasK (fun n ↦ (e n).symm) G hGExt
  exact ⟨{ quotientEquiv := E
           forwardLift := L
           measurable_forwardLift := hL
           forward_commutes := hCommL
           inverseLift := J
           measurable_inverseLift := hJ
           inverse_commutes := hCommJ }, hFExt, hGExt⟩

end ClasswiseBorelPieceEquivalence
end Papers.DixmierSpectra260926319v2.Certificate
