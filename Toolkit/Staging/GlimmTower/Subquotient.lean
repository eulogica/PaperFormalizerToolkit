module

public import Toolkit.Foundations.Operator.StarHomLift
public import Toolkit.Staging.GlimmTower.MatrixUnits

/-!
# The CAR algebra as a subquotient

Let D be the limit of the matrix algebras of size 2ⁿ along the embeddings x ↦ x ⊗ 1. The elements of
an algebra A which act on the columns of Glimm's tower in A as matrices, together with the elements
of D which these matrices represent, generate a C*-algebra B, embedded in A and with D as a
quotient. For each element a of A and ε > 0 there is a self-adjoint contraction h in B over the unit
of D such that h a h is within ε of B. -/

@[expose] public section

namespace Toolkit.Staging.GlimmTower

open Toolkit.Foundations.Operator
open scoped Matrix.Norms.L2Operator

universe u w

/-- [The matrix x ⊗ 1](goal) of [a matrix x](hyp:x). -/
def stepMatrix {ι κ : Type*} (e : ι × Fin 2 ≃ κ) (x : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun i k ↦ if (e.symm i).2 = (e.symm k).2 then x (e.symm i).1 (e.symm k).1 else 0

lemma isStep_stepMatrix {ι κ : Type*} (e : ι × Fin 2 ≃ κ) (x : Matrix ι ι ℂ) :
    IsStep e x (stepMatrix e x) := fun s i t j ↦ by
  simp only [stepMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

lemma IsStep.star {ι κ : Type*} {e : ι × Fin 2 ≃ κ} {x : Matrix ι ι ℂ} {y : Matrix κ κ ℂ}
    (h : IsStep e x y) : IsStep e (star x) (star y) := fun s i t j ↦ by
  rw [Matrix.star_apply, h t j s i, Matrix.star_apply]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij.symm]
  · rw [if_neg hij, if_neg fun h ↦ hij h.symm, star_zero]

/-- [A unital C*-algebra D with homomorphisms jₙ of the matrix algebras of size 2ⁿ](hyp:D,j) [is
their limit along the embeddings x ↦ x ⊗ 1](goal): [the homomorphisms are
isometric](field:norm_map), [compatible with the embeddings](field:step), and [their ranges have a
dense union](field:dense). -/
structure IsMatrixLimit (e : ∀ n : ℕ, Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1))) {D : Type w}
    [CStarAlgebra D] (j : ∀ n, Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →⋆ₐ[ℂ] D) : Prop where
  norm_map : ∀ n x, ‖j n x‖ = ‖x‖
  step : ∀ n x y, IsStep (e n) x y → j (n + 1) y = j n x
  dense : Dense (⋃ n, Set.range (j n))

variable {A : Type u} [CStarAlgebra A] {D : Type w} [CStarAlgebra D]
  {e : ∀ n : ℕ, Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1))}
  {j : ∀ n, Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →⋆ₐ[ℂ] D}
  {a : ℕ → A} {ε : ℕ → ℝ} {c v : ℕ → A} {u : ∀ n, Fin (2 ^ n) → A}

/-- [The first component of a pair acts at the stage n as a matrix which represents the second
component](goal), and likewise for the adjoints. -/
def Rel (j : ∀ n, Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →⋆ₐ[ℂ] D) (c : ℕ → A)
    (u : ∀ n, Fin (2 ^ n) → A) (n : ℕ) (p : A × D) : Prop :=
  ∃ x, Acts (c n) (u n) p.1 x ∧ Acts (c n) (u n) (star p.1) (star x) ∧ j n x = p.2

lemma Rel.mono (hT : IsTower e a ε c v u) (hj : IsMatrixLimit e j) {n m : ℕ} (hnm : n ≤ m)
    {p : A × D} (h : Rel j c u n p) : Rel j c u m p := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    obtain ⟨x, h1, h2, h3⟩ := ih
    have hs := isStep_stepMatrix (e m) x
    exact ⟨stepMatrix (e m) x, h1.step (hT.under_c m) (hT.under_v m) (hT.u_succ m) hs,
      h2.step (hT.under_c m) (hT.under_v m) (hT.u_succ m) hs.star, by rw [hj.step m x _ hs, h3]⟩

/-- [The algebra of the pairs of an element which acts on the columns of a stage as a matrix, and
the element of the limit which this matrix represents](goal). -/
def relAlgebra (hT : IsTower e a ε c v u) (hj : IsMatrixLimit e j) : StarSubalgebra ℂ (A × D) where
  carrier := {p | ∃ n, Rel j c u n p}
  mul_mem' := by
    rintro p q ⟨n, hp⟩ ⟨m, hq⟩
    obtain ⟨x, h1, h2, h3⟩ := hp.mono hT hj (le_max_left n m)
    obtain ⟨y, k1, k2, k3⟩ := hq.mono hT hj (le_max_right n m)
    refine ⟨max n m, x * y, h1.mul k1, ?_, ?_⟩
    · rw [Prod.fst_mul, star_mul, star_mul]
      exact k2.mul h2
    · rw [map_mul, h3, k3, Prod.snd_mul]
  add_mem' := by
    rintro p q ⟨n, hp⟩ ⟨m, hq⟩
    obtain ⟨x, h1, h2, h3⟩ := hp.mono hT hj (le_max_left n m)
    obtain ⟨y, k1, k2, k3⟩ := hq.mono hT hj (le_max_right n m)
    refine ⟨max n m, x + y, h1.add k1, ?_, ?_⟩
    · rw [Prod.fst_add, star_add, star_add]
      exact h2.add k2
    · rw [map_add, h3, k3, Prod.snd_add]
  algebraMap_mem' r := by
    refine ⟨0, algebraMap ℂ _ r, ?_, ?_, ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact (acts_one _ _).smul r
    · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Prod.smul_fst,
        Prod.fst_one, star_smul, star_smul, star_one, star_one]
      exact (acts_one _ _).smul _
    · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        Prod.smul_snd, Prod.snd_one]
  star_mem' := by
    rintro p ⟨n, x, h1, h2, h3⟩
    exact ⟨n, star x, h2, by rwa [Prod.fst_star, star_star, star_star], by
      rw [map_star, h3, Prod.snd_star]⟩

/-- [In the pairs of the algebra](hyp:hp) [the second component is bounded by the first](goal). -/
lemma norm_snd_le (hT : IsTower e a ε c v u) (hj : IsMatrixLimit e j) {p : A × D}
    (hp : p ∈ (relAlgebra hT hj).topologicalClosure) : ‖p.2‖ ≤ ‖p.1‖ := by
  have h1 : IsClosed {p : A × D | ‖p.2‖ ≤ ‖p.1‖} :=
    isClosed_le continuous_snd.norm continuous_fst.norm
  refine h1.closure_subset_iff.mpr ?_ hp
  rintro p ⟨n, x, h2, -, h3⟩
  change ‖p.2‖ ≤ ‖p.1‖
  rw [← h3, hj.norm_map]
  exact h2.norm_le (hT.stage n).sa (hT.ne_zero n) (hT.stage n).orth

/-- [The pair of the element of a matrix x and the element which x represents in the limit](hyp:x)
[belongs to the algebra](goal). -/
lemma lift_mem (hT : IsTower e a ε c v u) (hj : IsMatrixLimit e j) (n k : ℕ)
    (x : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((lift (c n) (u n) k x, j n x) : A × D) ∈ relAlgebra hT hj := by
  have hs := isStep_stepMatrix (e n) x
  refine ⟨n + 1, stepMatrix (e n) x,
    acts_lift (hT.under_c n) (hT.under_v n) (hT.u_succ n) (hT.stage n).orth k hs, ?_,
    hj.step n x _ hs⟩
  rw [star_lift (hT.stage n).sa]
  exact acts_lift (hT.under_c n) (hT.under_v n) (hT.u_succ n) (hT.stage n).orth k hs.star

/-- **The limit of the matrix algebras as a subquotient**: for [a tower in A for a dense
sequence](hyp:hT,ha) with [errors εₙ such that 4ⁿ εₙ tends to zero](hyp:hε), there are [a C*-algebra
B, an isometric homomorphism i of B into A and a homomorphism π of B onto D](goal:1) such that [for
each a in A and δ > 0 there are elements h and b of B, h a self-adjoint contraction over the unit of
D, with i(h) a i(h) within δ of i(b)](goal:2); and [the square of the first element of the tower is
such an element h](goal:3). -/
theorem exists_subquotient (hT : IsTower e a ε c v u) (hj : IsMatrixLimit e j) (ha : DenseRange a)
    (hε : Filter.Tendsto (fun n ↦ (2 ^ n : ℝ) * (2 ^ n * ε n)) Filter.atTop (nhds 0)) :
    ∃ (B : Type (max u w)) (_ : CStarAlgebra B) (i : B →⋆ₐ[ℂ] A) (π : B →⋆ₐ[ℂ] D),
      (∀ b, ‖i b‖ = ‖b‖) ∧ Function.Surjective π ∧
      (∀ a, ∀ δ > 0, ∃ h b, IsSelfAdjoint h ∧ ‖h‖ ≤ 1 ∧ π h = 1 ∧
        ‖i h * a * i h - i b‖ ≤ δ) ∧
      ∃ h, i h = c 0 * c 0 ∧ IsSelfAdjoint h ∧ ‖h‖ ≤ 1 ∧ π h = 1 := by
  let G := (relAlgebra hT hj).topologicalClosure
  have hG : IsClosed (G : Set (A × D)) := StarSubalgebra.isClosed_topologicalClosure _
  let i : G →⋆ₐ[ℂ] A := (StarAlgHom.fst ℂ A D).comp G.subtype
  let π : G →⋆ₐ[ℂ] D := (StarAlgHom.snd ℂ A D).comp G.subtype
  have hi (b : G) : ‖i b‖ = ‖b‖ := by
    change ‖b.1.1‖ = max ‖b.1.1‖ ‖b.1.2‖
    exact (max_eq_left (norm_snd_le hT hj b.2)).symm
  have hsa (n : ℕ) : star (lift (c n) (u n) 1 (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) =
      lift (c n) (u n) 1 1 := by rw [star_lift (hT.stage n).sa, star_one]
  let h (n : ℕ) : G := ⟨(lift (c n) (u n) 1 1, j n 1),
    StarSubalgebra.le_topologicalClosure _ (lift_mem hT hj n 1 1)⟩
  have hh (n : ℕ) : IsSelfAdjoint (h n) ∧ ‖h n‖ ≤ 1 ∧ π (h n) = 1 := by
    refine ⟨Subtype.ext (Prod.ext (hsa n) ?_), ?_, map_one (j n)⟩
    · change star (j n 1) = j n 1
      rw [map_one, star_one]
    · rw [← hi]
      exact norm_lift_one_le (hT.stage n).sa (hT.stage n).norm_c (hT.stage n).orth
  refine ⟨G, inferInstance, i, π, hi, ?_, fun b δ hδ ↦ ?_, h 0, ?_, hh 0⟩
  · -- The range is closed and contains all matrix algebras.
    have h1 : IsClosed (Set.range π) := isClosed_range_starHom π.toNonUnitalStarAlgHom
    refine Set.range_eq_univ.mp (h1.closure_eq ▸ (hj.dense.mono ?_).closure_eq)
    refine Set.iUnion_subset fun n ↦ ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨(lift (c n) (u n) 0 x, j n x),
      StarSubalgebra.le_topologicalClosure _ (lift_mem hT hj n 0 x)⟩, rfl⟩
  · obtain ⟨k, hk⟩ := ha.exists_dist_lt b (half_pos hδ)
    rw [dist_eq_norm] at hk
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε) (δ / 2) (half_pos hδ)
    let n := max N (k + 1)
    have hn := hN n (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hn
    choose l hl using (hT.stage n).approx k (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))
    refine ⟨h n, ⟨(lift (c n) (u n) 3 (Matrix.of l), j n (Matrix.of l)),
      StarSubalgebra.le_topologicalClosure _ (lift_mem hT hj n 3 _)⟩, (hh n).1, (hh n).2.1,
      (hh n).2.2, ?_⟩
    have h1 : ‖i (h n) * a k * i (h n) - lift (c n) (u n) 3 (Matrix.of l)‖ ≤ δ / 2 := by
      refine (norm_compression_sub_le (hT.stage n).norm_c (hT.stage n).norm_u hl).trans ?_
      rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      exact (le_abs_self _).trans hn.le
    have h2 : ‖i (h n)‖ ≤ 1 := (hi _).trans_le (hh n).2.1
    have h3 : ‖i (h n) * (b - a k) * i (h n)‖ ≤ δ / 2 := by
      calc _ ≤ ‖i (h n)‖ * ‖b - a k‖ * ‖i (h n)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ‖b - a k‖ * 1 := by gcongr
        _ = ‖b - a k‖ := by ring
        _ ≤ δ / 2 := hk.le
    have h4 : i (h n) * b * i (h n) - lift (c n) (u n) 3 (Matrix.of l) =
        i (h n) * (b - a k) * i (h n) +
          (i (h n) * a k * i (h n) - lift (c n) (u n) 3 (Matrix.of l)) := by
      rw [mul_sub, sub_mul]; abel
    change ‖i (h n) * b * i (h n) - lift (c n) (u n) 3 (Matrix.of l)‖ ≤ δ
    rw [h4]
    exact (norm_add_le _ _).trans ((add_le_add h3 h1).trans_eq (add_halves δ))
  · change lift (c 0) (u 0) 1 1 = c 0 * c 0
    have h1 : Subsingleton (Fin (2 ^ 0)) := by rw [pow_zero]; infer_instance
    rw [lift]
    have h2 (s t : Fin (2 ^ 0)) : (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) s t •
        (u 0 s * c 0 ^ (1 + 1) * star (u 0 t)) = c 0 * c 0 := by
      rw [Subsingleton.elim s t, Matrix.one_apply_eq, one_smul, hT.u_zero, star_one, mul_one,
        one_mul, show (1 + 1 : ℕ) = 2 from rfl, sq]
    simp_rw [h2]
    simp

end Toolkit.Staging.GlimmTower
