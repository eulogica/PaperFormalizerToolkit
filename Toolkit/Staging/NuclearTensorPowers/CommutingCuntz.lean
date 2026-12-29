module

public import Mathlib.Data.Finsupp.Encodable
public import Toolkit.Staging.NuclearCompressions.CuntzUniqueness
public import Toolkit.Staging.NuclearTensorPowers.CommutingSystem

/-!
# Infinitely many commuting copies of 𝒪₂

The functions f : ℕ → ℕ with finite support form a countable set. For each k the maps that replace
the value f(k) by 2 f(k) or by 2 f(k) + 1 are injective, and their images form a partition of this
set. They define a Cuntz pair on ℓ², and pairs with different k commute. So the Cuntz algebra 𝒪₂
acts on ℓ² by infinitely many homomorphisms with commuting ranges. -/

@[expose] public section

noncomputable section

namespace Toolkit.Staging.NuclearTensorPowers

open Toolkit.Staging.NuclearCompressions
open scoped InnerProductSpace

universe u v w

/-! ### Cuntz families from partitions -/

/-- [The isometries given by a partition of ℕ into the images of n injections](hyp:e) [form a Cuntz
family](goal). -/
theorem isCuntzFamily_basisIsometry {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → ℕ ↪ ℕ)
    (e : ℕ × ι ≃ ℕ) (he : ∀ k i, e (k, i) = g i k) : IsCuntzFamily fun i ↦ basisIsometry (g i) := by
  have hs (i j : ι) : star (basisIsometry (g i)) * basisIsometry (g j) =
      if i = j then 1 else 0 := by
    refine ext_ellTwoBasis fun k ↦ ellTwoBasis.repr.injective (lp.ext (funext fun m ↦ ?_))
    rw [ellTwoBasis.repr_apply_apply, ellTwoBasis.repr_apply_apply]
    refine (star_basisIsometry_mul _ _ k m).trans ?_
    have h1 : (g i m = g j k) ↔ m = k ∧ i = j := by
      rw [← he, ← he]
      exact e.injective.eq_iff.trans Prod.ext_iff
    by_cases hij : i = j
    · rw [if_pos hij]
      change _ = ⟪ellTwoBasis m, ellTwoBasis k⟫_ℂ
      rw [orthonormal_iff_ite.mp ellTwoBasis.orthonormal]
      exact if_congr (h1.trans (and_iff_left hij)) rfl rfl
    · rw [if_neg hij, if_neg fun h ↦ hij (h1.mp h).2]
      exact (inner_zero_right _).symm
  refine ⟨hs, ext_ellTwoBasis fun l ↦ ?_⟩
  obtain ⟨⟨k, j⟩, rfl⟩ := e.surjective l
  have h1 : ellTwoBasis (e (k, j)) = basisIsometry (g j) (ellTwoBasis k) := by
    rw [basisIsometry_apply, he]
  have h2 : (∑ i, basisIsometry (g i) * star (basisIsometry (g i))) * basisIsometry (g j) =
      basisIsometry (g j) := by
    rw [Finset.sum_mul, Finset.sum_eq_single j (fun i _ hi ↦ by
      rw [mul_assoc, hs, if_neg hi, mul_zero])
      fun h ↦ (h (Finset.mem_univ _)).elim, mul_assoc, hs, if_pos rfl, mul_one]
  rw [h1]
  exact DFunLike.congr_fun h2 (ellTwoBasis k)

/-! ### Commuting Cuntz families -/

section Commute

variable {ι κ : Type w} [Fintype ι] [DecidableEq ι] {E : Type u} [CStarAlgebra E]

/-- [An element that commutes with a Cuntz family](hyp:h,hx) [commutes with the adjoints](goal). -/
lemma commute_star_of_isCuntzFamily {T : ι → E} (h : IsCuntzFamily T) {x : E}
    (hx : ∀ i, Commute x (T i)) (i : ι) : Commute x (star (T i)) := by
  have h1 : star (T i) * x = x * star (T i) := by
    calc star (T i) * x = star (T i) * x * ∑ j, T j * star (T j) := by
          rw [h.sum_mul_star, mul_one]
      _ = ∑ j, star (T i) * T j * x * star (T j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, mul_assoc _ x, (hx j).eq, mul_assoc _ (T j) x]
      _ = x * star (T i) := by
          simp only [h.star_mul_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            if_true]
  exact h1.symm

/-- [An element that commutes with the images of generators and their adjoints](hyp:hx,hx')
[commutes with the image of the C*-algebra](goal) [they generate](hyp:hT). -/
lemma commute_of_generates {D : Type v} [CStarAlgebra D] {T : κ → D}
    (hT : GeneratesCStarAlgebra T) (φ : D →⋆ₐ[ℂ] E) {x : E} (hx : ∀ i, Commute x (φ (T i)))
    (hx' : ∀ i, Commute x (star (φ (T i)))) (y : D) : Commute x (φ y) := by
  have hφ : Continuous φ :=
    (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex (F := D →⋆ₐ[ℂ] E)).map_continuous φ
  have hy : y ∈ closure (StarAlgebra.adjoin ℂ (Set.range T) : Set D) := by
    change y ∈ (StarAlgebra.adjoin ℂ (Set.range T)).topologicalClosure
    rw [show _ = _ from hT]
    trivial
  refine (closure_minimal (t := {y | x * φ y = φ y * x ∧ x * star (φ y) = star (φ y) * x})
    (fun y hy ↦ ?_) ?_ hy).1
  · induction hy using StarAlgebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨hx i, hx' i⟩
    | algebraMap c =>
      have h1 : φ (algebraMap ℂ D c) = algebraMap ℂ E c := φ.commutes c
      refine ⟨?_, ?_⟩
      · rw [h1]
        exact (Algebra.commutes c x).symm
      · rw [h1, ← algebraMap_star_comm]
        exact (Algebra.commutes (star c) x).symm
    | add y z _ _ hy hz =>
      refine ⟨?_, ?_⟩
      · rw [map_add, mul_add, add_mul, hy.1, hz.1]
      · rw [map_add, star_add, mul_add, add_mul, hy.2, hz.2]
    | mul y z _ _ hy hz =>
      refine ⟨?_, ?_⟩
      · rw [map_mul]
        exact Commute.mul_right hy.1 hz.1
      · rw [map_mul, star_mul]
        exact Commute.mul_right hz.2 hy.2
    | star y _ hy =>
      refine ⟨?_, ?_⟩
      · rw [map_star]
        exact hy.2
      · rw [map_star, star_star]
        exact hy.1
  · exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

end Commute

/-! ### The commuting pairs -/

section Pairs

/-- [The map of ℕ that replaces m by 2 m + i](goal). -/
def digitEmbedding (i : Fin 2) : ℕ ↪ ℕ := residueEmbedding 2 i

/-- [The functions of finite support, numbered by ℕ](goal). -/
def codeEquiv : (ℕ →₀ ℕ) ≃ ℕ := (nonempty_equiv_of_countable (α := ℕ →₀ ℕ)).some

/-- [The bijection that inserts the digit i into the value of f at k](goal). -/
def insertDigit (k : ℕ) : (ℕ →₀ ℕ) × Fin 2 ≃ (ℕ →₀ ℕ) where
  toFun p := p.1.update k ((Nat.divModEquiv 2).symm (p.1 k, p.2))
  invFun f := (f.update k (Nat.divModEquiv 2 (f k)).1, (Nat.divModEquiv 2 (f k)).2)
  left_inv p := by
    refine Prod.ext (Finsupp.ext fun l ↦ ?_) ?_
    · by_cases hl : l = k
      · subst hl
        simp only [Finsupp.coe_update, Function.update_self, Equiv.apply_symm_apply]
      · simp only [Finsupp.coe_update, Function.update_of_ne hl]
    · simp only [Finsupp.coe_update, Function.update_self, Equiv.apply_symm_apply]
  right_inv f := by
    refine Finsupp.ext fun l ↦ ?_
    by_cases hl : l = k
    · subst hl
      simp only [Finsupp.coe_update, Function.update_self, Prod.mk.eta, Equiv.symm_apply_apply]
    · simp only [Finsupp.coe_update, Function.update_of_ne hl]

lemma insertDigit_comm {k l : ℕ} (h : k ≠ l) (i j : Fin 2) (f : ℕ →₀ ℕ) :
    insertDigit k (insertDigit l (f, j), i) = insertDigit l (insertDigit k (f, i), j) := by
  refine Finsupp.ext fun m ↦ ?_
  simp only [insertDigit, Equiv.coe_fn_mk, Finsupp.coe_update]
  rw [Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_comm h]

/-- [The injections of ℕ that belong to the digits at the place k](goal). -/
def placeEmbedding (k : ℕ) (i : Fin 2) : ℕ ↪ ℕ where
  toFun m := codeEquiv (insertDigit k (codeEquiv.symm m, i))
  inj' _ _ h := codeEquiv.symm.injective
    (Prod.ext_iff.mp ((insertDigit k).injective (codeEquiv.injective h))).1

/-- [The Cuntz pair on ℓ² that belongs to the place k](goal). -/
def placeOperator (k : ℕ) (i : Fin 2) : EllTwo →L[ℂ] EllTwo := basisIsometry (placeEmbedding k i)

lemma isCuntzFamily_placeOperator (k : ℕ) : IsCuntzFamily (placeOperator k) :=
  isCuntzFamily_basisIsometry (placeEmbedding k)
    (((codeEquiv.symm.prodCongr (Equiv.refl _)).trans (insertDigit k)).trans codeEquiv)
    fun _ _ ↦ rfl

/-- [Cuntz pairs at different places commute](goal). -/
lemma placeOperator_commute {k l : ℕ} (h : k ≠ l) (i j : Fin 2) :
    Commute (placeOperator k i) (placeOperator l j) := by
  refine ext_ellTwoBasis fun m ↦ ?_
  change basisIsometry _ (basisIsometry _ _) = basisIsometry _ (basisIsometry _ _)
  simp only [basisIsometry_apply]
  congr 1
  change codeEquiv (insertDigit k (codeEquiv.symm (codeEquiv (insertDigit l _)), i)) =
    codeEquiv (insertDigit l (codeEquiv.symm (codeEquiv (insertDigit k _)), j))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, insertDigit_comm h]

instance : Nontrivial (EllTwo →L[ℂ] EllTwo) := by
  refine ⟨1, 0, fun h ↦ ellTwoBasis.orthonormal.ne_zero 0 ?_⟩
  exact DFunLike.congr_fun h (ellTwoBasis 0)

/-- [The homomorphism of 𝒪₂ that belongs to the place k](goal). -/
def placeHom (k : ℕ) : CuntzAlgebra 2 →⋆ₐ[ℂ] (EllTwo →L[ℂ] EllTwo) :=
  ((CuntzAlgebra.isCuntzFamily 2).exists_starAlgHom (CuntzAlgebra.generates 2)
    (isCuntzFamily_placeOperator k)).choose

lemma placeHom_gen (k : ℕ) (i : Fin 2) : placeHom k (CuntzAlgebra.gen 2 i) = placeOperator k i :=
  ((CuntzAlgebra.isCuntzFamily 2).exists_starAlgHom (CuntzAlgebra.generates 2)
    (isCuntzFamily_placeOperator k)).choose_spec i

/-- **Commuting copies of 𝒪₂**: [the homomorphisms at different places have commuting
ranges](goal). -/
theorem placeHom_commute {k l : ℕ} (h : k ≠ l) (x y : CuntzAlgebra 2) :
    Commute (placeHom k x) (placeHom l y) := by
  have h1 {k l : ℕ} (h : k ≠ l) (i : Fin 2) (y : CuntzAlgebra 2) :
      Commute (placeOperator k i) (placeHom l y) := by
    refine commute_of_generates (CuntzAlgebra.generates 2) (placeHom l) (fun j ↦ ?_) (fun j ↦ ?_) y
    · rw [placeHom_gen]
      exact placeOperator_commute h i j
    · rw [placeHom_gen]
      exact commute_star_of_isCuntzFamily (isCuntzFamily_placeOperator l)
        (fun j ↦ placeOperator_commute h i j) j
  refine commute_of_generates (CuntzAlgebra.generates 2) (placeHom l) (fun j ↦ ?_) (fun j ↦ ?_) y
  · rw [placeHom_gen]
    exact (h1 h.symm j x).symm
  · rw [placeHom_gen]
    exact commute_star_of_isCuntzFamily (isCuntzFamily_placeOperator l)
      (fun j ↦ (h1 h.symm j x).symm) j

end Pairs

end Toolkit.Staging.NuclearTensorPowers
