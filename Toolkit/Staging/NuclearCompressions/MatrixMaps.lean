module

public import Toolkit.Staging.NuclearCompressions.UnitalApproximation

/-!
# Completely positive maps into and from matrix algebras

We give the completely positive maps from matrix algebras that belong to finite families of elements
of a C*-algebra, and those into matrix algebras that belong to finite families of vectors of a
representation. The unital approximation property may be tested with matrices over any finite index
sets.
-/

@[expose] public section

namespace Toolkit.Staging.NuclearCompressions

open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra ComplexOrder InnerProductSpace

universe u v

/-- Sums of matrices over an algebra are computed at the entries. -/
lemma cstarMatrix_sum_apply {k m : Type*} {B ι : Type*} [NonUnitalCStarAlgebra B] (s : Finset ι)
    (f : ι → CStarMatrix k m B) (i : k) (j : m) : (∑ r ∈ s, f r) i j = ∑ r ∈ s, f r i j :=
  Matrix.sum_apply i j s f

/-- [The matrix of the matrices of rank one of finitely many vectors](goal) is nonnegative. -/
lemma vector_nonneg {k n : Type*} [Fintype k] [Fintype n] (r : k → n → ℂ) :
    0 ≤ (CStarMatrix.ofMatrix fun i j ↦ CStarMatrix.ofMatrix fun a b ↦ star (r i a) * r j b :
      CStarMatrix k k (CStarMatrix n n ℂ)) := by
  classical
  rcases isEmpty_or_nonempty n with hn | ⟨⟨a₀⟩⟩
  · exact (CStarMatrix.ext fun i j ↦ CStarMatrix.ext fun a ↦ hn.elim a :
      (0 : CStarMatrix k k (CStarMatrix n n ℂ)) = _).le
  let s : k → CStarMatrix n n ℂ := fun i ↦
    CStarMatrix.ofMatrix fun a b ↦ if a = a₀ then r i b else 0
  have h1 := row_nonneg s
  convert h1 using 1
  ext i j a b
  change star (r i a) * r j b = (star (s i) * s j) a b
  rw [CStarMatrix.mul_apply]
  change _ = ∑ c, star (if c = a₀ then r i a else 0) * (if c = a₀ then r j b else 0)
  rw [Finset.sum_eq_single a₀ (fun c _ hc ↦ by rw [if_neg hc, if_neg hc, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h), if_pos rfl, if_pos rfl]

/-- [The map of a finite family of elements of a C*-algebra](goal), with values
∑ m s t (a s)* (a t). -/
noncomputable def cpOfFamily {n : Type*} [Fintype n] [DecidableEq n] {B : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (a : n → B) :
    CStarMatrix n n ℂ →CP B :=
  cpOfGram
    { toFun := fun m ↦ ∑ s, ∑ t, m s t • (star (a s) * a t)
      map_add' := fun m m' ↦ by
        simp only [CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c m ↦ by
        simp only [CStarMatrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
          RingHom.id_apply] }
    fun k m ↦ by
      have h1 := gram_nonneg (fun (c : n) (i : Fin k) ↦ ∑ s, m i c s • a s)
      convert h1 using 1
      ext i j
      change ∑ s, ∑ t, (star (m i) * m j) s t • (star (a s) * a t) =
        ∑ c, star (∑ s, m i c s • a s) * ∑ s, m j c s • a s
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, Finset.sum_smul, star_sum,
        star_smul, Finset.sum_mul_sum, smul_mul_smul_comm]
      calc _ = ∑ s, ∑ c, ∑ t, (star (m i c s) * m j c t) • (star (a s) * a t) :=
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm

lemma cpOfFamily_apply {n : Type*} [Fintype n] [DecidableEq n] {B : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (a : n → B)
    (m : CStarMatrix n n ℂ) : cpOfFamily a m = ∑ s, ∑ t, m s t • (star (a s) * a t) := rfl

/-- [The corner of a matrix](goal) given by a map of the index sets. -/
noncomputable def cpCorner {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (f : n → p) : CStarMatrix p p ℂ →CP CStarMatrix n n ℂ :=
  cpOfGram
    { toFun := fun m ↦ CStarMatrix.ofMatrix fun a b ↦ m (f a) (f b)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun k m ↦ by
      have h1 : 0 ≤ ∑ c : p, (CStarMatrix.ofMatrix fun i j ↦ CStarMatrix.ofMatrix fun a b ↦
          star (m i c (f a)) * m j c (f b) : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)) :=
        Finset.sum_nonneg fun c _ ↦ vector_nonneg fun i a ↦ m i c (f a)
      convert h1 using 1
      ext i j a b
      rw [cstarMatrix_sum_apply, cstarMatrix_sum_apply]
      exact CStarMatrix.mul_apply

lemma cpCorner_apply {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (f : n → p) (m : CStarMatrix p p ℂ) (a b : n) : cpCorner f m a b = m (f a) (f b) := rfl

/-- **Index sets**: [the unital approximation property may be tested with matrices over arbitrary
finite index sets](hyp:hD) and with completely positive maps [with values at most one at the
unit](goal). -/
theorem unitalApproximationProperty_of_index {D : Type u} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [Nontrivial D]
    (hD : ∀ (F : Finset D) (ε : ℝ), 0 < ε → ∃ (k : Type v) (_ : Fintype k) (_ : DecidableEq k)
      (φ : D →CP CStarMatrix k k ℂ) (ψ : CStarMatrix k k ℂ →CP D),
        φ 1 ≤ 1 ∧ ψ 1 ≤ 1 ∧ ∀ a ∈ F, ‖ψ (φ a) - a‖ ≤ ε) : UnitalApproximationProperty D := by
  refine unitalApproximationProperty_of_le_one fun F ε hε ↦ ?_
  obtain ⟨k, _, _, φ, ψ, hφ, hψ, happ⟩ := hD F ε hε
  let e := Fintype.equivFin k
  have h1 (x : D) : cpCorner e (cpCorner e.symm (φ x)) = φ x := by
    ext a b
    rw [cpCorner_apply, cpCorner_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h2 : cpCorner e.symm (1 : CStarMatrix k k ℂ) = 1 := by
    ext a b
    rw [cpCorner_apply, CStarMatrix.one_apply, CStarMatrix.one_apply]
    simp only [e.symm.injective.eq_iff]
  have h3 : cpCorner e (1 : CStarMatrix (Fin (Fintype.card k)) (Fin (Fintype.card k)) ℂ) = 1 := by
    ext a b
    rw [cpCorner_apply, CStarMatrix.one_apply, CStarMatrix.one_apply]
    simp only [e.injective.eq_iff]
  refine ⟨Fintype.card k, cpComp (cpCorner e.symm) φ, cpComp ψ (cpCorner e), ?_, ?_,
    fun a ha ↦ ?_⟩
  · exact (OrderHomClass.mono (cpCorner e.symm) hφ).trans_eq h2
  · refine (le_of_eq ?_).trans hψ
    exact congrArg ψ h3
  · refine (le_of_eq ?_).trans (happ a ha)
    exact congrArg (fun y ↦ ‖ψ y - a‖) (h1 a)

end Toolkit.Staging.NuclearCompressions
