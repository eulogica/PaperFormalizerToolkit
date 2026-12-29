module

public import Toolkit.Foundations.Operator.RegularAbsorption
public import Toolkit.Foundations.Operator.Intertwiners
public import Toolkit.Staging.CStarTensorNorms.LeastNorm

/-!
# Invariant states on nuclear C*-algebras and amenability

Let B be a unital C*-algebra and u a unitary representation of a discrete group Γ in B that comes
from a *-homomorphism of the reduced group C*-algebra, or of another algebra on which the regular
representation is faithful. If B has a state that is invariant under conjugation by the unitaries
u_g and the C*-norm on B ⊗ D is unique for each C*-algebra D, then the regular representation of Γ
has almost invariant vectors, so Γ is amenable.

This is the argument of E. C. Lance, *On nuclear C*-algebras* (1973), for the reduced group
C*-algebra. In the representation of the state with cyclic vector Ω, there are unitaries v_g in the
commutant of B with u_g v_g Ω = Ω. Uniqueness of the C*-norm shows that the norm of Σ u_g v_g over a
finite set S, which is the number of elements of S, is at most the norm of Σ λ_g ⊗ v_g, hence at
most the norm of Σ λ_g. -/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open Toolkit.Tricks.Analysis.Normed
open scoped TensorProduct CStarAlgebra InnerProductSpace ENNReal

universe u v w x

section Commuting

variable {B : Type u} {D : Type v} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- [The product of two representations of B and D on the same Hilbert space](goal), as a linear map
on B ⊗ D. -/
noncomputable def productAction (L : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (M : D →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    B ⊗[ℂ] D →ₗ[ℂ] (K →L[ℂ] K) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun b d ↦ L b * M d)
    (fun a b d ↦ by rw [map_add, add_mul])
    (fun c a d ↦ by rw [map_smul, smul_mul_assoc])
    (fun a d e ↦ by rw [map_add, mul_add])
    (fun c a d ↦ by rw [map_smul, mul_smul_comm]))

lemma productAction_tmul (L : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (M : D →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (b : B) (d : D) :
    productAction L M (b ⊗ₜ[ℂ] d) = L b * M d := rfl

/-- **Commuting representations of nuclear algebras**: let [the C*-norm on B ⊗ D be
unique](hyp:hunique) and [q the least C*-norm](hyp:hq). For [commuting representations of B and
D](hyp:hcomm), [the norm of the product representation is at most q](goal). -/
theorem norm_productAction_le (hunique : ∃! p : RingNorm (B ⊗[ℂ] D), IsCStarTensorNorm p)
    {q : RingNorm (B ⊗[ℂ] D)} (hq : IsLeastCStarTensorNorm q) (L : B →⋆ₙₐ[ℂ] (K →L[ℂ] K))
    (M : D →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (hcomm : ∀ b d, Commute (L b) (M d)) (z : B ⊗[ℂ] D) :
    ‖productAction L M z‖ ≤ q z := by
  let θ := productAction L M
  have hmul (x y : B ⊗[ℂ] D) : θ (x * y) = θ x * θ y := by
    induction x with
    | zero => simp only [zero_mul, map_zero]
    | add x x' h h' => simp only [add_mul, map_add, h, h']
    | tmul a d =>
      induction y with
      | zero => simp only [mul_zero, map_zero]
      | add y y' h h' => simp only [mul_add, map_add, h, h']
      | tmul b e =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        change L (a * b) * M (d * e) = L a * M d * (L b * M e)
        rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (L b), ← mul_assoc (M d),
          (hcomm b d).eq]
  have hstar (x : B ⊗[ℂ] D) : θ (star x) = star (θ x) := by
    induction x with
    | zero => simp only [star_zero, map_zero]
    | add x x' h h' => simp only [star_add, map_add, h, h']
    | tmul a d =>
      rw [TensorProduct.star_tmul]
      change L (star a) * M (star d) = star (L a * M d)
      rw [star_mul, map_star, map_star, ← map_star L, ← map_star M, (hcomm _ _).eq]
  let p : RingNorm (B ⊗[ℂ] D) :=
    { toFun := fun x ↦ max ‖θ x‖ (q x)
      map_zero' := by rw [map_zero, map_zero, norm_zero, max_self]
      add_le' := fun x y ↦ by
        rw [map_add]
        refine max_le ((norm_add_le _ _).trans ?_) ((map_add_le_add q _ _).trans ?_)
        · exact add_le_add (le_max_left _ _) (le_max_left _ _)
        · exact add_le_add (le_max_right _ _) (le_max_right _ _)
      neg' := fun x ↦ by rw [map_neg, norm_neg, map_neg_eq_map]
      mul_le' := fun x y ↦ by
        rw [hmul]
        refine max_le ((norm_mul_le _ _).trans ?_) ((map_mul_le_mul q _ _).trans ?_)
        · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _)
            ((norm_nonneg _).trans (le_max_left _ _))
        · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (apply_nonneg q _)
            ((apply_nonneg q _).trans (le_max_right _ _))
      eq_zero_of_map_eq_zero' := fun x hx ↦ q.eq_zero_of_map_eq_zero' x
        (le_antisymm ((le_max_right _ _).trans_eq hx) (apply_nonneg q x)) }
  have hp : IsCStarTensorNorm p := by
    refine ⟨fun c x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · change max ‖θ (c • x)‖ (q (c • x)) = ‖c‖ * max ‖θ x‖ (q x)
      rw [map_smul, norm_smul, hq.1.1, mul_max_of_nonneg _ _ (norm_nonneg c)]
    · change max ‖θ (star x)‖ (q (star x)) = max ‖θ x‖ (q x)
      rw [hstar, norm_star, hq.1.2.1]
    · change max ‖θ (star x * x)‖ (q (star x * x)) = max ‖θ x‖ (q x) * max ‖θ x‖ (q x)
      rw [hmul, hstar, CStarRing.norm_star_mul_self, hq.1.2.2]
      obtain h | h := le_total ‖θ x‖ (q x)
      · rw [max_eq_right h, max_eq_right (mul_le_mul h h (norm_nonneg _) (apply_nonneg q x))]
      · rw [max_eq_left h, max_eq_left (mul_le_mul h h (apply_nonneg q x) (norm_nonneg _))]
  have h1 : p = q := hunique.unique hp hq.1
  calc ‖θ z‖ ≤ p z := le_max_left _ _
    _ = q z := by rw [h1]

end Commuting

section Group

variable {Γ : Type w} [Group Γ] {B : Type u} [CStarAlgebra B] {R : Type x} [CStarAlgebra R]

/-- **Invariant states and amenability**: let [π be a faithful representation of R on ℓ²(Γ) in which
the elements l_g act as the regular representation](hyp:hπ,hl), let [ι be a *-homomorphism from R to
B that carries l_g to unitaries u_g](hyp:hu) and let [f be a state of B that is invariant under
conjugation by the elements u_g](hyp:hf,hf1,hinv). If [the C*-norms on the tensor products of B are
unique](hyp:hB), then [the regular representation of Γ has almost invariant vectors](goal). -/
theorem exists_almost_invariant_of_nuclear {π : R →⋆ₙₐ[ℂ]
      (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2)} (hπ : Function.Injective π) {l : Γ → R}
    (hl : ∀ g f, π (l g) f = lTwoRegular Γ g f) (ι : R →⋆ₙₐ[ℂ] B) {u : Γ →* unitary B}
    (hu : ∀ g, ι (l g) = u g) {f : WeakDual ℂ B} (hf : f ∈ quasiStateSpace B) (hf1 : f 1 = 1)
    (hinv : ∀ g b, f (u g * b * star (u g : B)) = f b) (hB : HasUniqueCStarTensorNorm.{u, u} B)
    (S : Finset Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : lp (fun _ : Γ ↦ ℂ) 2, ‖ξ‖ = 1 ∧ ∀ g ∈ S, ‖lTwoRegular Γ g ξ - ξ‖ < ε := by
  classical
  -- The representation of the state.
  obtain ⟨L, Ω, -, hΩ, hcyc⟩ := exists_cyclicRepresentation_of_quasiState f hf
  have hcyc' : Dense (Set.range fun b ↦ L.hom b Ω) := by
    let T : B →ₗ[ℂ] L.H :=
      { toFun := fun b ↦ L.hom b Ω
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    have h1 : Submodule.span ℂ (Set.range fun b ↦ L.hom b Ω) = LinearMap.range T :=
      Submodule.span_eq (LinearMap.range T)
    rw [h1] at hcyc
    exact hcyc
  -- The unit acts as the identity, because it does so on a dense subspace.
  have hone : L.hom 1 = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    refine hcyc'.induction (P := fun x ↦ L.hom 1 x = x) ?_
      (isClosed_eq (L.hom 1).continuous continuous_id) x
    rintro _ ⟨b, rfl⟩
    change L.hom 1 (L.hom b Ω) = L.hom b Ω
    rw [← mul_apply_eq_comp, ← map_mul, one_mul]
  have hΩ0 : Ω ≠ 0 := by
    rintro rfl
    have h1 := hΩ 1
    rw [inner_zero_left, hf1] at h1
    exact zero_ne_one h1
  have hu1 (g : Γ) : star (u g : B) * u g = 1 := (u g).2.1
  have hu2 (g : Γ) : (u g : B) * star (u g : B) = 1 := (u g).2.2
  -- The unitaries in the commutant.
  have hv (g : Γ) : ∃ V : L.H ≃ₗᵢ[ℂ] L.H, V Ω = L.hom (star (u g : B)) Ω ∧
      ∀ b x, V (L.hom b x) = L.hom b (V x) := by
    refine exists_unitary_of_cyclic L.hom L.hom hcyc' ?_ fun b ↦ ?_
    · refine hcyc'.mono ?_
      rintro _ ⟨b, rfl⟩
      refine ⟨b * u g, ?_⟩
      change L.hom (b * u g) (L.hom (star (u g : B)) Ω) = L.hom b Ω
      rw [← mul_apply_eq_comp, ← map_mul, mul_assoc, hu2, mul_one]
    · have h1 : L.hom (u g * b * star (u g : B)) Ω =
          L.hom (u g) (L.hom b (L.hom (star (u g : B)) Ω)) := by
        rw [map_mul, map_mul]
        rfl
      rw [hΩ, ← hinv g b, ← hΩ, h1, map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
  choose V hVΩ hV using hv
  -- The commutant, as a C*-algebra.
  let C : StarSubalgebra ℂ (L.H →L[ℂ] L.H) := StarSubalgebra.centralizer ℂ (Set.range L.hom)
  have hC : IsClosed (C : Set (L.H →L[ℂ] L.H)) := Set.isClosed_centralizer _
  let M : C →⋆ₙₐ[ℂ] (L.H →L[ℂ] L.H) := C.subtype.toNonUnitalStarAlgHom
  have hM : Function.Injective M := Subtype.val_injective
  let v : Γ → C := fun g ↦ ⟨((V g).toContinuousLinearEquiv : L.H →L[ℂ] L.H), by
    refine (StarSubalgebra.mem_centralizer_iff ℂ).mpr ?_
    have h1 (b : B) : L.hom b * ((V g).toContinuousLinearEquiv : L.H →L[ℂ] L.H) =
        ((V g).toContinuousLinearEquiv : L.H →L[ℂ] L.H) * L.hom b :=
      ContinuousLinearMap.ext fun x ↦ (hV g b x).symm
    rintro _ ⟨b, rfl⟩
    refine ⟨h1 b, ?_⟩
    rw [← map_star]
    exact h1 (star b)⟩
  have hvn (g : Γ) : ‖M (v g)‖ ≤ 1 := (V g).toLinearIsometry.norm_toContinuousLinearMap_le
  have hcomm (b : B) (d : C) : Commute (L.hom b) (M d) :=
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp d.2 _ ⟨b, rfl⟩).1
  -- The sum over the finite set.
  let S' := insert 1 S
  let zB : B ⊗[ℂ] C := ∑ g ∈ S', (u g : B) ⊗ₜ[ℂ] v g
  let zR : R ⊗[ℂ] C := ∑ g ∈ S', l g ⊗ₜ[ℂ] v g
  have h1 : productAction L.hom M zB Ω = (S'.card : ℂ) • Ω := by
    rw [map_sum, sum_apply, Finset.sum_congr rfl (g := fun _ ↦ Ω) fun g _ ↦ ?_]
    · rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
    · change L.hom (u g) (V g Ω) = Ω
      rw [hVΩ, ← mul_apply_eq_comp, ← map_mul, hu2, hone]
      rfl
  have h2 : (S'.card : ℝ) ≤ ‖productAction L.hom M zB‖ := by
    have h3 := (productAction L.hom M zB).le_opNorm Ω
    rw [h1, norm_smul, Complex.norm_natCast] at h3
    exact le_of_mul_le_mul_right h3 (norm_pos_iff.mpr hΩ0)
  have h3 : ‖productAction L.hom M zB‖ ≤ leastTensorNorm B C zB :=
    norm_productAction_le (hB C) isLeast_leastTensorNorm L.hom M hcomm zB
  have h4 : leastTensorNorm B C zB ≤ spatialNorm π M hπ hM zR := by
    have h5 := (isLeast_spatialNorm hπ hM).map_le (isLeast_leastTensorNorm (A := B) (D := C)) ι
      (NonUnitalStarAlgHom.id ℂ C) zR
    refine le_trans (le_of_eq (congrArg _ ?_)) h5
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [TensorProduct.map_tmul]
    exact congrArg (· ⊗ₜ[ℂ] v g) (hu g).symm
  have h5 : spatialNorm π M hπ hM zR ≤ _ :=
    spatialSeminorm_sum_regular_le π M S' (fun g _ f ↦ hl g f) fun g _ ↦ hvn g
  obtain ⟨ξ, hξ, h6⟩ := exists_almost_invariant_of_card_le_norm S' (Finset.mem_insert_self 1 S)
    (h2.trans (h3.trans (h4.trans h5))) hε
  exact ⟨ξ, hξ, fun g hg ↦ h6 g (Finset.mem_insert_of_mem hg)⟩

end Group

end Toolkit.Foundations.Operator.Nuclearity
