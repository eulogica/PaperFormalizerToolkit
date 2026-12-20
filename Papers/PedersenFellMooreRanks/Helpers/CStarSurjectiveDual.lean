module
public import Papers.PedersenFellMooreRanks.Helpers.ProductSectionRanks
public import Papers.PedersenFellMooreRanks.Helpers.CitedHomogeneous

/-!
# Surjective Cstar maps and their duals
An actual surjective nonunital complex star homomorphism gives a closed dual embedding.
The same-carrier pullbacks preserve dimensions and positive-element weights exactly.
Pulling back local sections therefore decreases Fell rank. No quotient map is assumed to exist.
-/

@[expose] public section
noncomputable section

universe u
namespace Papers.PedersenFellMooreRanks
open Set
variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  (P : A →⋆ₙₐ[ℂ] B) (hP : Function.Surjective P)
include hP

/-- For a complex star homomorphism from A to B that is surjective,
[pulling back a nondegenerate Hilbert-space representation of B](hyp:π)
[gives operators whose ranges together have dense linear span](goal). -/
lemma surjectivePullback_nondegenerate (π : HilbertRepresentation.{u, u} B) :
    (⨆ a : A, LinearMap.range ((π.ρ.comp P) a).toLinearMap).topologicalClosure = ⊤ := by
  have heq : (⨆ a : A, LinearMap.range (π.ρ (P a)).toLinearMap) =
      ⨆ b : B, LinearMap.range (π.ρ b).toLinearMap := by
    apply le_antisymm
    · apply iSup_le
      intro a
      exact le_iSup_of_le (P a) le_rfl
    · apply iSup_le
      intro b
      obtain ⟨a, rfl⟩ := hP b
      exact le_iSup_of_le a le_rfl
  change (⨆ a : A, LinearMap.range (π.ρ (P a)).toLinearMap).topologicalClosure = ⊤
  rw [heq]
  exact π.nondegenerate

/-- Given [a complex star homomorphism from A to B](hyp:P) that [is surjective](hyp:hP)
and [a nondegenerate Hilbert-space representation of B](hyp:π), the
[pullback representation of A](goal) acts on the same Hilbert space by first applying
the homomorphism and then the original representation. -/
noncomputable def surjectivePullbackRepresentation (π : HilbertRepresentation.{u, u} B) :
    HilbertRepresentation.{u, u} A where
  H := π.H
  ρ := π.ρ.comp P
  nondegenerate := surjectivePullback_nondegenerate P hP π

/-- If a complex star homomorphism from A to B is surjective,
then [an irreducible Hilbert-space representation of B](hyp:π)
[remains irreducible after pullback to A](goal). -/
lemma surjectivePullback_irreducible (π : IrreducibleHilbertRepresentation.{u, u} B) :
    (surjectivePullbackRepresentation P hP π.1).IsIrreducible := by
  refine ⟨π.2.1, ?_⟩
  intro W hclosed hInv
  apply π.2.2 W hclosed
  intro b ξ hξ
  obtain ⟨a, rfl⟩ := hP b
  exact hInv a ξ hξ

/-- For [a complex star homomorphism from A to B](hyp:P) that [is surjective](hyp:hP),
the [map from the dual of B to the dual of A](goal) sends each unitary equivalence
class of irreducible representations to the class of its pullback. -/
noncomputable def surjectiveDualPullback : AlgebraDual.{u, u} B → AlgebraDual.{u, u} A :=
  Quotient.map (fun π : IrreducibleHilbertRepresentation.{u, u} B ↦
    ⟨surjectivePullbackRepresentation P hP π.1, surjectivePullback_irreducible P hP π⟩)
    (by
      rintro π σ ⟨U, hU⟩
      exact ⟨U, fun a ξ ↦ hU (P a) ξ⟩)

/-- For a complex star homomorphism from A to B that is surjective
and [an irreducible representation of B](hyp:π), [the dual pullback of its equivalence
class is the equivalence class of its pullback representation](goal). -/
lemma surjectiveDualPullback_mk (π : IrreducibleHilbertRepresentation.{u, u} B) :
    surjectiveDualPullback P hP (Quotient.mk _ π) =
      Quotient.mk _ ⟨surjectivePullbackRepresentation P hP π.1,
        surjectivePullback_irreducible P hP π⟩ := rfl

/-- If a complex star homomorphism from A to B is surjective,
then [its dual pullback is injective: distinct irreducible representation classes
of B remain distinct after pullback](goal). -/
lemma surjectiveDualPullback_injective : Function.Injective (surjectiveDualPullback P hP) := by
  intro q t hqt
  induction q using Quotient.inductionOn with
  | h π =>
    induction t using Quotient.inductionOn with
    | h σ =>
      obtain ⟨U, hU⟩ := Quotient.exact hqt
      apply Quotient.sound
      refine ⟨U, ?_⟩
      intro b ξ
      obtain ⟨a, rfl⟩ := hP b
      exact hU a ξ

/-- For a complex star homomorphism from A to B that is surjective
and [an element of A](hyp:a), [the inverse image under dual pullback of the classes
that do not annihilate this element consists exactly of the classes of B that do
not annihilate its image](goal). -/
lemma surjectiveDualPullback_preimage_kernelOpen (a : A) :
    surjectiveDualPullback P hP ⁻¹' kernelOpen a = kernelOpen (P a) := by
  ext q
  induction q using Quotient.inductionOn with
  | h π =>
    change a ∉ (surjectivePullbackRepresentation P hP π.1).kernel ↔ P a ∉ π.1.kernel
    rfl

/-- If a complex star homomorphism from A to B is surjective,
then [its pullback map on irreducible representation classes is continuous for
the kernel topologies](goal). -/
lemma surjectiveDualPullback_continuous : Continuous (surjectiveDualPullback P hP) := by
  rw [continuous_generateFrom_iff]
  rintro U ⟨a, rfl⟩
  rw [surjectiveDualPullback_preimage_kernelOpen]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨P a, rfl⟩

/-- For a complex star homomorphism from A to B that is surjective,
assume [A is separable and of type I](hyp:hA) and [B is separable and of type I](hyp:hB).
For [an element of A](hyp:a) that [is positive](hyp:ha) and [a dual point of B](hyp:q),
[the weight of its image at that point equals its original weight at the pulled-back
point](goal). -/
lemma surjectiveDualPullback_positive_weight
    (hA : Assumptions.pin_26 A) (hB : Assumptions.pin_26 B)
    (a : A) (ha : IsPositive A a) (q : AlgebraDual.{u, u} B) :
    positiveElementWeight B hB (P a) (product_isPositive_map P ha) q =
      positiveElementWeight A hA a ha (surjectiveDualPullback P hP q) := by
  induction q using Quotient.inductionOn with
  | h π =>
    rw [surjectiveDualPullback_mk]
    exact (positiveElementWeight_eq B hB (P a) (product_isPositive_map P ha) π).trans
      (positiveElementWeight_eq A hA a ha
        ⟨surjectivePullbackRepresentation P hP π.1, surjectivePullback_irreducible P hP π⟩).symm

/-- For a complex star homomorphism from A to B that is surjective,
assume [A is separable and of type I](hyp:hA) and [B is separable and of type I](hyp:hB).
At [a dual point of B](hyp:q), [the pointwise Fell rank is at most the pointwise Fell
rank at its pullback in the dual of A](goal). -/
lemma pointFellRank_surjectivePullback_le
    (hA : Assumptions.pin_26 A) (hB : Assumptions.pin_26 B) (q : AlgebraDual.{u, u} B) :
    pointFellRank B hB q ≤ pointFellRank A hA (surjectiveDualPullback P hP q) :=
  product_pointFellRank_pullback_le hB hA P (surjectiveDualPullback P hP)
    (surjectiveDualPullback_continuous P hP)
    (surjectiveDualPullback_positive_weight P hP hA hB) q

/-- If a complex star homomorphism from A to B is surjective,
[A is separable and of type I](hyp:hA), and [B is separable and of type I](hyp:hB),
then [the Fell rank of B is at most the Fell rank of A](goal). -/
lemma algebraFellRank_le_of_surjective
    (hA : Assumptions.pin_26 A) (hB : Assumptions.pin_26 B) :
    algebraFellRank B hB ≤ algebraFellRank A hA := by
  apply product_globalFellRank_le B hB
  intro q
  exact (pointFellRank_surjectivePullback_le P hP hA hB q).trans
    (product_pointFellRank_le_global A hA (surjectiveDualPullback P hP q))

/-- Given a complex star homomorphism from A onto B that
is surjective and [a complex star homomorphism from A to C](hyp:φ),
if [the latter annihilates every element annihilated by the former](hyp:hφ),
then [there is a complex star homomorphism from B to C whose composition with
the map from A to B is the original map to C](goal). -/
lemma factorStarHom_of_surjective {C : Type u} [NonUnitalCStarAlgebra C]
    (φ : A →⋆ₙₐ[ℂ] C) (hφ : ∀ a, P a = 0 → φ a = 0) :
    ∃ ψ : B →⋆ₙₐ[ℂ] C, ∀ a, ψ (P a) = φ a := by
  classical
  have hsame {a b : A} (hab : P a = P b) : φ a = φ b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hφ
    rw [map_sub, hab, sub_self]
  let s := Function.surjInv hP
  have hs (b : B) : P (s b) = b := Function.surjInv_eq hP b
  let ψ : B →⋆ₙₐ[ℂ] C := {
    toFun := fun b ↦ φ (s b)
    map_zero' := (hsame (by simp only [hs, map_zero])).trans (map_zero φ)
    map_add' := by
      intro x y
      exact (hsame (by simp only [hs, map_add])).trans (map_add φ _ _)
    map_mul' := by
      intro x y
      exact (hsame (by simp only [hs, map_mul])).trans (map_mul φ _ _)
    map_smul' := by
      intro c x
      exact (hsame (by simp only [hs, map_smul, MonoidHom.id_apply])).trans (map_smul φ _ _)
    map_star' := by
      intro x
      exact (hsame (by simp only [hs, map_star])).trans (map_star φ _) }
  exact ⟨ψ, fun a ↦ hsame (hs (P a))⟩

/-- For a complex star homomorphism from A to B that is surjective
and [an irreducible representation of A](hyp:π), if [the representation annihilates
the kernel of the homomorphism](hyp:hkill), then [it is unitarily equivalent to the
pullback of some irreducible representation of B](goal). -/
lemma surjectiveFactor_irreducible (π : IrreducibleHilbertRepresentation.{u, u} A)
    (hkill : ∀ a, P a = 0 → π.1.ρ a = 0) :
    ∃ τ : IrreducibleHilbertRepresentation.{u, u} B,
      (surjectivePullbackRepresentation P hP τ.1).UnitaryEquivalent π.1 := by
  obtain ⟨ψ, hψ⟩ := factorStarHom_of_surjective P hP π.1.ρ hkill
  let τ : HilbertRepresentation.{u, u} B := {
    H := π.1.H
    ρ := ψ
    nondegenerate := by
      have heq : (⨆ b : B, LinearMap.range (ψ b).toLinearMap) =
          ⨆ a : A, LinearMap.range (π.1.ρ a).toLinearMap := by
        apply le_antisymm
        · apply iSup_le
          intro b
          obtain ⟨a, rfl⟩ := hP b
          rw [hψ]
          exact le_iSup_of_le a le_rfl
        · apply iSup_le
          intro a
          rw [← hψ a]
          exact le_iSup_of_le (P a) le_rfl
      rw [heq]
      exact π.1.nondegenerate }
  have hτ : τ.IsIrreducible := by
    refine ⟨π.2.1, ?_⟩
    intro W hclosed hInv
    apply π.2.2 W hclosed
    intro a ξ hξ
    rw [← hψ a]
    exact hInv (P a) ξ hξ
  refine ⟨⟨τ, hτ⟩, LinearIsometryEquiv.refl ℂ π.1.H, ?_⟩
  intro a ξ
  exact congrArg (fun T : π.1.H →L[ℂ] π.1.H ↦ T ξ) (hψ a)

/-- For a complex star homomorphism from A to B that is surjective,
[the image of dual pullback consists exactly of the irreducible representation
classes of A whose kernels contain the kernel of the homomorphism](goal). -/
lemma surjectiveDualPullback_range :
    Set.range (surjectiveDualPullback P hP) =
      {q : AlgebraDual.{u, u} A | ∀ a, P a = 0 → a ∈ algebraKernel q} := by
  ext q
  constructor
  · rintro ⟨t, rfl⟩ a ha
    have heq := surjectiveDualPullback_preimage_kernelOpen P hP a
    have hnot : surjectiveDualPullback P hP t ∉ kernelOpen a := by
      intro ht
      have ht' : t ∈ kernelOpen (P a) := by
        rw [← heq]
        exact ht
      rw [ha] at ht'
      change (0 : B) ∉ algebraKernel t at ht'
      apply ht'
      rw [algebraKernel_eq_out_kernel]
      exact map_zero _
    exact not_not.mp hnot
  · intro hq
    have hkill : ∀ a, P a = 0 → (Quotient.out q).1.ρ a = 0 := by
      intro a ha
      have hmem := hq a ha
      rw [algebraKernel_eq_out_kernel] at hmem
      exact hmem
    obtain ⟨τ, hτ⟩ := surjectiveFactor_irreducible P hP (Quotient.out q) hkill
    refine ⟨Quotient.mk _ τ, ?_⟩
    rw [surjectiveDualPullback_mk]
    exact (Quotient.sound hτ).trans (Quotient.out_eq q)

/-- If a complex star homomorphism from A to B is surjective,
then [the image of the dual of B under pullback is closed in the dual of A](goal). -/
lemma surjectiveDualPullback_isClosed_range :
    IsClosed (Set.range (surjectiveDualPullback P hP)) := by
  rw [surjectiveDualPullback_range]
  have heq : {q : AlgebraDual.{u, u} A | ∀ a, P a = 0 → a ∈ algebraKernel q} =
      ⋂ a : A, ⋂ (_ : P a = 0), (kernelOpen a)ᶜ := by
    ext q
    simp only [Set.mem_iInter, Set.mem_compl_iff, kernelOpen,
      Set.mem_ofPred_eq, not_not]
  rw [heq]
  refine isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ ?_
  have ha : IsOpen (kernelOpen (A := A) a) :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩
  exact ha.isClosed_compl

/-- For [a complex star homomorphism from A to B](hyp:P) that [is surjective](hyp:hP),
the [homeomorphism from the dual of B onto the image of its dual pullback](goal)
identifies each irreducible representation class with its pulled-back class,
preserving the topology in both directions. It [forms the dual pullback map](step:1),
[regards its values as points of its image](step:2), and [uses the resulting bijection
as an equivalence between these two spaces](step:3). -/
noncomputable def surjectiveDualRangeHomeomorph :
    AlgebraDual.{u, u} B ≃ₜ Set.range (surjectiveDualPullback P hP) := by
  classical
  let f := surjectiveDualPullback P hP
  let F : AlgebraDual.{u, u} B → Set.range f := fun q ↦ ⟨f q, Set.mem_range_self q⟩
  have hF : Function.Bijective F := by
    constructor
    · intro q t hqt
      exact surjectiveDualPullback_injective P hP (congrArg Subtype.val hqt)
    · rintro ⟨q, p, hpq⟩
      exact ⟨p, Subtype.ext hpq⟩
  let e : AlgebraDual.{u, u} B ≃ Set.range f := Equiv.ofBijective F hF
  have hc : Continuous F := (surjectiveDualPullback_continuous P hP).subtype_mk _
  have hi : Continuous e.symm := by
    rw [continuous_generateFrom_iff]
    rintro U ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := hP b
    have heq : e.symm ⁻¹' kernelOpen b =
        (Subtype.val : Set.range f → AlgebraDual.{u, u} A) ⁻¹' kernelOpen a := by
      ext q
      have hq : surjectiveDualPullback P hP (e.symm q) = q.1 :=
        congrArg Subtype.val (e.apply_symm_apply q)
      have hh := Set.ext_iff.mp (surjectiveDualPullback_preimage_kernelOpen P hP a) (e.symm q)
      simpa only [Set.mem_preimage, hq, ha] using hh.symm
    rw [heq]
    have hopen : IsOpen (kernelOpen (A := A) a) :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩
    exact hopen.preimage continuous_subtype_val
  exact ⟨e, hc, hi⟩

-- keep: Preserve the verified public surjectiveDualPullback_isClosedEmbedding interface in CStarSurjectiveDual from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- If a complex star homomorphism from A to B is surjective,
then [its dual pullback is a closed embedding: it identifies the dual of B
homeomorphically with a closed subspace of the dual of A](goal). -/
lemma surjectiveDualPullback_isClosedEmbedding :
    Topology.IsClosedEmbedding (surjectiveDualPullback P hP) :=
  (surjectiveDualPullback_isClosed_range P hP).isClosedEmbedding_subtypeVal.comp
    (surjectiveDualRangeHomeomorph P hP).isClosedEmbedding

/-- For a complex star homomorphism from A to B that is surjective
and [an irreducible representation class of B](hyp:q), [pullback preserves its
Hilbert-space dimension, including infinite dimension](goal). -/
lemma surjectiveDualPullback_dimension (q : AlgebraDual.{u, u} B) :
    algebraDimension A (surjectiveDualPullback P hP q) = algebraDimension B q := by
  induction q using Quotient.inductionOn with
  | h π =>
    rw [surjectiveDualPullback_mk]
    exact (algebraDimension_eq A
      ⟨surjectivePullbackRepresentation P hP π.1, surjectivePullback_irreducible P hP π⟩).trans
      (algebraDimension_eq B π).symm

end Papers.PedersenFellMooreRanks







