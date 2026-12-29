module

public import Toolkit.Staging.NuclearCompressions.CuntzUniqueness
public import Toolkit.Staging.NuclearTensorPowers.CommutingSystem

/-!
# Simplicity and uniqueness of tensor powers of nuclear algebras

Let N be a simple nuclear unital C*-algebra and let E be the tensor product of a unital C*-algebra A
with the tensor power of N over a set I, as defined in `CommutingSystem`. We show that E is simple
if A is simple, that homomorphisms of A and of the copies of N with commuting ranges extend to E,
and that two such algebras with index sets of the same size are isomorphic. -/

@[expose] public section

noncomputable section

namespace Toolkit.Staging.NuclearTensorPowers

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
  Toolkit.Staging.NuclearCompressions Toolkit.Tricks.Analysis.Normed TopologicalSpace
open scoped CStarAlgebra

universe a n e f i j

/-! ### Simplicity -/

/-- [A proper two-sided ideal](hyp:hJ) of a unital C*-algebra [lies in the kernel of a unital
homomorphism to a nonzero C*-algebra](goal). -/
theorem exists_starAlgHom_of_ne_top {E : Type e} [CStarAlgebra E] {J : TwoSidedIdeal E}
    (hJ : J ≠ ⊤) : ∃ (F : Type e) (_ : CStarAlgebra F) (_ : Nontrivial F) (π : E →⋆ₐ[ℂ] F),
      ∀ x ∈ J, π x = 0 := by
  have : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hJ (le_antisymm le_top fun x _ ↦ by rw [Subsingleton.elim x 0]; exact J.zero_mem)
  obtain ⟨σ, hσ, h1, h0⟩ := exists_state_annihilator hJ
  obtain ⟨π, v, -, hv, hd⟩ := exists_cyclicRepresentation_of_quasiState σ hσ
  have hspan (T : π.H →L[ℂ] π.H) (h : ∀ x, T (π.hom x v) = 0) (y : π.H) : T y = 0 := by
    have h2 : Set.EqOn T (0 : π.H →L[ℂ] π.H)
        (Submodule.span ℂ (Set.range fun x : E ↦ π.hom x v) : Set π.H) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, rfl⟩ := hy
        exact h x
      | zero => rw [map_zero, map_zero]
      | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
      | smul c y _ hy => rw [map_smul, map_smul, hy]
    exact congrFun (T.continuous.ext_on hd (0 : π.H →L[ℂ] π.H).continuous h2) y
  have hone : π.hom 1 = 1 := by
    refine sub_eq_zero.mp (ContinuousLinearMap.ext fun y ↦ hspan _ (fun x ↦ ?_) y)
    change π.hom 1 (π.hom x v) - π.hom x v = 0
    rw [← mul_apply_eq_comp, ← map_mul, one_mul, sub_self]
  let ρ : E →⋆ₐ[ℂ] (π.H →L[ℂ] π.H) :=
    { π.hom with
      map_one' := hone
      commutes' := fun c ↦ by
        change π.hom (algebraMap ℂ E c) = algebraMap ℂ _ c
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hone, Algebra.algebraMap_eq_smul_one] }
  have hnt : Nontrivial (π.H →L[ℂ] π.H) := by
    refine ⟨1, 0, fun h ↦ ?_⟩
    have h2 := hv 1
    rw [hone, h, zero_apply, inner_zero_right, h1] at h2
    exact zero_ne_one h2
  refine ⟨_, inferInstance, hnt, ρ, fun x hx ↦ ContinuousLinearMap.ext fun y ↦ ?_⟩
  refine hspan (π.hom x) (fun z ↦ ?_) y
  rw [← inner_self_eq_zero (𝕜 := ℂ), ← mul_apply_eq_comp, ← map_mul,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    ← mul_apply_eq_comp, ← map_mul, hv]
  exact h0 _ (J.mul_mem_left _ _ (J.mul_mem_right _ _ hx))

/-- [A unital C*-algebra is a simple ring](goal) if [each unital homomorphism to a nonzero
C*-algebra is injective](hyp:h). -/
theorem isSimpleRing_of_injective {E : Type e} [CStarAlgebra E] [Nontrivial E]
    (h : ∀ (F : Type e) [CStarAlgebra F] [Nontrivial F] (π : E →⋆ₐ[ℂ] F),
      Function.Injective π) : IsSimpleRing E := by
  refine ⟨⟨fun J ↦ or_iff_not_imp_right.mpr fun hJ ↦ ?_⟩⟩
  obtain ⟨F, _, _, π, hπ⟩ := exists_starAlgHom_of_ne_top hJ
  exact le_bot_iff.mp fun x hx ↦ (TwoSidedIdeal.mem_bot E).mpr
    ((map_eq_zero_iff π (h F π)).mp (hπ x hx))

/-- [A unital homomorphism from a simple ring to a nonzero C*-algebra is injective](goal). -/
lemma injective_of_isSimpleRing {A : Type a} [CStarAlgebra A] (hA : IsSimpleRing A) {F : Type f}
    [CStarAlgebra F] [Nontrivial F] (π : A →⋆ₐ[ℂ] F) : Function.Injective π :=
  RingHom.injective (π : A →+* F)

variable {A : Type a} {N : Type n} {E : Type e} {I : Type i} [CStarAlgebra A] [CStarAlgebra N]
  [CStarAlgebra E] {α : A →⋆ₐ[ℂ] E} {σ : I → N →⋆ₐ[ℂ] E} [PartialOrder N] [StarOrderedRing N]

/-- **Simplicity**: [the tensor product of A and a tensor power of N](hyp:h) [is simple](goal) if [A
is simple](hyp:hA) and [N is simple with the completely positive approximation
property](hyp:hNs,hN). -/
theorem IsTensorPower.isSimpleRing [Nontrivial E] (hNs : IsSimpleRing N)
    (hN : CompletelyPositiveApproximationProperty N) (h : IsTensorPower α σ)
    (hA : IsSimpleRing A) : IsSimpleRing E := by
  refine isSimpleRing_of_injective fun F _ _ π ↦ ?_
  refine (injective_iff_map_eq_zero π).mpr fun x hx ↦ norm_eq_zero.mp ?_
  rw [← h.norm_map hNs hN (π := π) (injective_of_isSimpleRing hA (π.comp α)), hx, norm_zero]

/-! ### Uniqueness -/

/-- [A homomorphism between unital C*-algebras that is isometric](hyp:hπ) [is
surjective](goal) if [its image contains a generating set](hyp:hT,hs). -/
lemma surjective_of_isometric {D : Type f} [CStarAlgebra D] (π : D →⋆ₐ[ℂ] E)
    (hπ : ∀ x, ‖π x‖ = ‖x‖) {T : Set E} (hT : Generates T)
    (hs : T ⊆ Set.range π) : Function.Surjective π := by
  have h1 : IsClosed (Set.range π) :=
    (AddMonoidHomClass.isometry_of_norm π hπ).isClosedEmbedding.isClosed_range
  have h2 : (StarAlgebra.adjoin ℂ T : Set E) ⊆ Set.range π := by
    have h3 : StarAlgebra.adjoin ℂ T ≤ π.range := StarAlgebra.adjoin_le hs
    exact h3
  intro x
  have h3 : x ∈ closure (StarAlgebra.adjoin ℂ T : Set E) := by
    change x ∈ (StarAlgebra.adjoin ℂ T).topologicalClosure
    rw [show _ = _ from hT]
    trivial
  exact closure_minimal h2 h1 h3

variable {F : Type f} {J : Type j} [CStarAlgebra F] {β : A →⋆ₐ[ℂ] F}

/-- **The universal property of tensor powers**: let [E be the tensor product of A and a tensor
power of N](hyp:h), where [N is simple with the completely positive approximation
property](hyp:hNs,hN). [Homomorphisms of A and of the copies of N with commuting ranges](hyp:h')
[extend to a homomorphism of E](goal). -/
theorem IsTensorPower.exists_starAlgHom (hNs : IsSimpleRing N)
    (hN : CompletelyPositiveApproximationProperty N) (h : IsTensorPower α σ)
    {τ : I → N →⋆ₐ[ℂ] F} (h' : IsCommutingSystem β τ) :
    ∃ Ψ : E →⋆ₐ[ℂ] F, (∀ x, Ψ (α x) = β x) ∧ ∀ i m, Ψ (σ i m) = τ i m := by
  -- The algebra generated by the pairs of corresponding elements.
  let α' : A →⋆ₐ[ℂ] E × F := α.prod β
  let σ' (i : I) : N →⋆ₐ[ℂ] E × F := (σ i).prod (τ i)
  have hS : IsCommutingSystem α' σ' :=
    { left := fun i m x ↦ Prod.ext (h.left i m x) (h'.left i m x)
      pairwise := fun i k hik m l ↦ Prod.ext (h.pairwise i k hik m l) (h'.pairwise i k hik m l) }
  have hD := hS.isTensorPower fun x y hxy ↦ h.injective (congrArg Prod.fst hxy)
  let αD : A →⋆ₐ[ℂ] Generated (systemSet α' σ') := Generated.lift α' left_subset_systemSet
  let σD (i : I) : N →⋆ₐ[ℂ] Generated (systemSet α' σ') :=
    Generated.lift (σ' i) (right_subset_systemSet (α := α') i)
  let π₁ : Generated (systemSet α' σ') →⋆ₐ[ℂ] E := (StarAlgHom.fst ℂ E F).comp (Generated.val _)
  let π₂ : Generated (systemSet α' σ') →⋆ₐ[ℂ] F := (StarAlgHom.snd ℂ E F).comp (Generated.val _)
  have h₁ : ∀ x, ‖π₁ x‖ = ‖x‖ := hD.norm_map hNs hN (π := π₁) fun x y hxy ↦ h.injective hxy
  have hi₁ : Function.Injective π₁ := (AddMonoidHomClass.isometry_of_norm π₁ h₁).injective
  have hs₁ : Function.Surjective π₁ := by
    refine surjective_of_isometric π₁ h₁ h.generates ?_
    rintro _ (⟨x, rfl⟩ | hx)
    · exact ⟨αD x, rfl⟩
    · obtain ⟨i, m, rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨σD i m, rfl⟩
  let e₁ : Generated (systemSet α' σ') ≃⋆ₐ[ℂ] E := StarAlgEquiv.ofBijective π₁ ⟨hi₁, hs₁⟩
  refine ⟨π₂.comp (StarAlgHomClass.toStarAlgHom e₁.symm), fun x ↦ ?_, fun i m ↦ ?_⟩
  · have h3 : e₁.symm (α x) = αD x := (StarAlgEquiv.symm_apply_eq e₁).mpr rfl
    change π₂ (e₁.symm (α x)) = β x
    rw [h3]
    rfl
  · have h3 : e₁.symm (σ i m) = σD i m := (StarAlgEquiv.symm_apply_eq e₁).mpr rfl
    change π₂ (e₁.symm (σ i m)) = τ i m
    rw [h3]
    rfl

/-- **Uniqueness of tensor powers**: let [N be simple with the completely positive approximation
property](hyp:hNs,hN). [The tensor products of A with the tensor powers of N](hyp:h,h') over [two
index sets of the same size](hyp:t) [are isomorphic by an isomorphism that carries the copies of A
and N to each other](goal). -/
theorem IsTensorPower.exists_starAlgEquiv (hNs : IsSimpleRing N)
    (hN : CompletelyPositiveApproximationProperty N) (h : IsTensorPower α σ)
    {τ : J → N →⋆ₐ[ℂ] F} (h' : IsTensorPower β τ) (t : I ≃ J) :
    ∃ Ψ : E ≃⋆ₐ[ℂ] F, (∀ x, Ψ (α x) = β x) ∧ ∀ i m, Ψ (σ i m) = τ (t i) m := by
  obtain ⟨Ψ, hΨ, hΨ'⟩ := h.exists_starAlgHom hNs hN (β := β) (τ := fun i ↦ τ (t i))
    { left := fun i m x ↦ h'.left (t i) m x
      pairwise := fun i k hik m l ↦ h'.pairwise (t i) (t k) (t.injective.ne hik) m l }
  have h₁ : ∀ x, ‖Ψ x‖ = ‖x‖ := h.norm_map hNs hN (π := Ψ) fun x y hxy ↦
    h'.injective (((hΨ x).symm.trans hxy).trans (hΨ y))
  have hs : Function.Surjective Ψ := by
    refine surjective_of_isometric Ψ h₁ h'.generates ?_
    rintro _ (⟨x, rfl⟩ | hx)
    · exact ⟨α x, hΨ x⟩
    · obtain ⟨k, m, rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨σ (t.symm k) m, (hΨ' _ m).trans
        (congrArg (fun k ↦ τ k m) (t.apply_symm_apply k))⟩
  exact ⟨StarAlgEquiv.ofBijective Ψ
    ⟨(AddMonoidHomClass.isometry_of_norm Ψ h₁).injective, hs⟩, hΨ, hΨ'⟩

end Toolkit.Staging.NuclearTensorPowers
