module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Toolkit.Staging.CStarTensorNorms.FaithfulRepresentation
public import Toolkit.Staging.NuclearCompressions.UnitizationApproximation

/-!
# Maps which factor through matrix algebras

The compositions of completely positive maps from A into a matrix algebra and back form a convex
cone. It contains the maps a ↦ ∑ ⟨k_s, λ(a) k_t⟩ b_s* b_t given by finitely many vectors k_s of a
representation λ and elements b_s of A. If the identity of A is approximated by maps in this cone,
then it is approximated by compositions of contractive completely positive maps. -/

@[expose] public section

namespace Toolkit.Staging.NuclearCompressions

open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator.Nuclearity Filter Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace WithCStarModule MatrixOrder

universe u v w

section Maps

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- [The sum of two completely positive maps](goal). -/
noncomputable def cpAdd (φ ψ : A →CP B) : A →CP B where
  toLinearMap := φ.toLinearMap + ψ.toLinearMap
  map_cstarMatrix_nonneg' k M hM :=
    add_nonneg (φ.map_cstarMatrix_nonneg' k M hM) (ψ.map_cstarMatrix_nonneg' k M hM)

lemma cpAdd_apply (φ ψ : A →CP B) (a : A) : cpAdd φ ψ a = φ a + ψ a := rfl

/-- [The conjugation x ↦ T* x T](goal) by an element T of a C*-algebra. -/
noncomputable def cpConj (T : B) : B →CP B :=
  cpOfGram
    { toFun := fun x ↦ star T * x * T
      map_add' := fun x y ↦ by rw [mul_add, add_mul]
      map_smul' := fun c x ↦ by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
    fun k s ↦ by
      have h1 := row_nonneg fun i : Fin k ↦ s i * T
      convert h1 using 1
      refine CStarMatrix.ext fun i j ↦ ?_
      change star T * (star (s i) * s j) * T = star (s i * T) * (s j * T)
      rw [star_mul]
      simp only [mul_assoc]

lemma cpConj_apply (T x : B) : cpConj T x = star T * x * T := rfl

/-- [The inclusion of A in its unitization](goal), as a completely positive map. -/
noncomputable def cpInr (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : A →CP Unitization ℂ A :=
  cpOfGram (Unitization.inrHom ℂ ℂ A) fun k s ↦ by
    have h1 := row_nonneg fun i : Fin k ↦ ((s i : A) : Unitization ℂ A)
    convert h1 using 1
    refine CStarMatrix.ext fun i j ↦ ?_
    change ((star (s i) * s j : A) : Unitization ℂ A) = star (s i : Unitization ℂ A) * s j
    rw [← Unitization.inr_star, ← Unitization.inr_mul]

lemma cpInr_apply (a : A) : cpInr A a = (a : Unitization ℂ A) := rfl

/-- [The matrix of the Gram matrices of finitely many families of vectors](goal) is nonnegative. -/
lemma gramMatrix_nonneg {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k n : Type*}
    [Fintype k] [Fintype n] (x : k → n → K) :
    0 ≤ (CStarMatrix.ofMatrix fun i j ↦ CStarMatrix.ofMatrix fun a b ↦ ⟪x i a, x j b⟫_ℂ :
      CStarMatrix k k (CStarMatrix n n ℂ)) := by
  classical
  obtain ⟨V, hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.posSemidef_gram ℂ fun p : k × n ↦ x p.1 p.2).nonneg
  have h1 : 0 ≤ ∑ c : k × n, (CStarMatrix.ofMatrix fun i j ↦ CStarMatrix.ofMatrix fun a b ↦
      star (V c (i, a)) * V c (j, b) : CStarMatrix k k (CStarMatrix n n ℂ)) :=
    Finset.sum_nonneg fun c _ ↦ vector_nonneg fun i a ↦ V c (i, a)
  convert h1 using 1
  ext i j a b
  rw [cstarMatrix_sum_apply, cstarMatrix_sum_apply]
  exact (congrFun (congrFun hV (i, a)) (j, b)).trans (Matrix.mul_apply ..)

/-- [The completely positive map a ↦ (⟨k_s, λ(a) k_t⟩) into the matrices](goal), for finitely many
vectors k_s of a representation λ. -/
noncomputable def cpCoefficient {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (l : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) {n : ℕ} (x : Fin n → K) :
    A →CP CStarMatrix (Fin n) (Fin n) ℂ :=
  cpOfGram
    { toFun := fun a ↦ CStarMatrix.ofMatrix fun s t ↦ ⟪x s, l a (x t)⟫_ℂ
      map_add' := fun a b ↦ CStarMatrix.ext fun s t ↦ by
        change ⟪x s, l (a + b) (x t)⟫_ℂ = ⟪x s, l a (x t)⟫_ℂ + ⟪x s, l b (x t)⟫_ℂ
        rw [map_add, add_apply, inner_add_right]
      map_smul' := fun c a ↦ CStarMatrix.ext fun s t ↦ by
        change ⟪x s, l (c • a) (x t)⟫_ℂ = c * ⟪x s, l a (x t)⟫_ℂ
        rw [map_smul, smul_apply, inner_smul_right] }
    fun k s ↦ by
      have h1 := gramMatrix_nonneg fun (i : Fin k) (a : Fin n) ↦ l (s i) (x a)
      convert h1 using 1
      ext i j a b
      change ⟪x a, l (star (s i) * s j) (x b)⟫_ℂ = ⟪l (s i) (x a), l (s j) (x b)⟫_ℂ
      rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]

lemma cpCoefficient_apply {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (l : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) {n : ℕ} (x : Fin n → K) (a : A) (s t : Fin n) :
    cpCoefficient l x a s t = ⟪x s, l a (x t)⟫_ℂ := rfl

end Maps

section Cone

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- [A map of A factors through a matrix algebra](goal) if it is the composition of completely
positive maps into and from some matrix algebra. -/
def FactorsThroughMatrices (S : A → A) : Prop :=
  ∃ (n : ℕ) (φ : A →CP CStarMatrix (Fin n) (Fin n) ℂ) (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A),
    ∀ a, S a = ψ (φ a)

/-- [The maps given by vectors and elements of A](goal) factor through a matrix algebra. -/
lemma factorsThroughMatrices_coefficient {K : Type w} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (l : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) {n : ℕ} (x : Fin n → K)
    (b : Fin n → A) :
    FactorsThroughMatrices fun a ↦ ∑ s, ∑ t, ⟪x s, l a (x t)⟫_ℂ • (star (b s) * b t) :=
  ⟨n, cpCoefficient l x, cpOfFamily b, fun _ ↦ rfl⟩

lemma factorsThroughMatrices_zero : FactorsThroughMatrices fun _ : A ↦ (0 : A) := by
  refine ⟨0, cpCoefficient (K := ℂ) 0 (fun _ ↦ 0), cpOfFamily (fun _ ↦ 0), fun a ↦ ?_⟩
  rw [cpOfFamily_apply]
  simp

/-- [Nonnegative multiples](hyp:hr) [of maps which factor through matrix algebras](hyp:h) [factor
through matrix algebras](goal). -/
lemma FactorsThroughMatrices.smul {S : A → A} (h : FactorsThroughMatrices S) {r : ℝ}
    (hr : 0 ≤ r) : FactorsThroughMatrices fun a ↦ (r : ℂ) • S a := by
  obtain ⟨n, φ, ψ, h⟩ := h
  refine ⟨n, cpComp (cpConj (((√r : ℝ) : ℂ) • 1)) φ, ψ, fun a ↦ ?_⟩
  change (r : ℂ) • S a = ψ (star (((√r : ℝ) : ℂ) • 1) * φ a * (((√r : ℝ) : ℂ) • 1))
  rw [star_smul, star_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr, map_smul, h]

/-- [The matrices of size n as matrices supported in the first block](goal). -/
noncomputable def cpBlock (n m : ℕ) : CStarMatrix (Fin n) (Fin n) ℂ →CP
    CStarMatrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ :=
  cpOfGram
    { toFun := fun x ↦ CStarMatrix.ofMatrix fun a b ↦ Sum.elim (fun a ↦ Sum.elim (x a) 0 b) 0 a
      map_add' := fun x y ↦ by
        ext (a | a) (b | b)
        · rfl
        all_goals exact (add_zero (0 : ℂ)).symm
      map_smul' := fun c x ↦ by
        ext (a | a) (b | b)
        · rfl
        all_goals exact (mul_zero c).symm }
    fun k s ↦ by
      let v (c : Fin n) (i : Fin k) : Fin n ⊕ Fin m → ℂ := Sum.elim (s i c) 0
      let M : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) :=
        ∑ c : Fin n, CStarMatrix.ofMatrix fun i j ↦ CStarMatrix.ofMatrix fun a b ↦
          star (v c i a) * v c j b
      have h1 : 0 ≤ M := Finset.sum_nonneg fun c _ ↦ vector_nonneg (v c)
      have h2 (i j : Fin k) (a b : Fin n ⊕ Fin m) : M i j a b = ∑ c, star (v c i a) * v c j b := by
        simp only [M]
        rw [cstarMatrix_sum_apply, cstarMatrix_sum_apply]
        rfl
      refine h1.trans_eq (CStarMatrix.ext fun i j ↦ CStarMatrix.ext fun a b ↦ ?_)
      rw [h2]
      rcases a with a | a
      · rcases b with b | b
        · have h3 : (star (s i) * s j) a b = ∑ c, star (s i) a c * s j c b := CStarMatrix.mul_apply
          exact h3.symm
        · have h3 : ∑ c, star (v c i (Sum.inl a)) * v c j (Sum.inr b) = 0 :=
            Finset.sum_eq_zero fun c _ ↦ mul_zero (star (s i c a))
          exact h3
      · have h3 : ∑ c, star (v c i (Sum.inr a)) * v c j b = 0 :=
          Finset.sum_eq_zero fun c _ ↦
            (congrArg (· * v c j b) (star_zero ℂ)).trans (zero_mul (v c j b))
        rw [h3]
        rcases b with b | b <;> rfl

/-- [Sums](goal) [of maps which factor through matrix algebras](hyp:h,h') factor through matrix
algebras. -/
theorem FactorsThroughMatrices.add {S S' : A → A} (h : FactorsThroughMatrices S)
    (h' : FactorsThroughMatrices S') : FactorsThroughMatrices fun a ↦ S a + S' a := by
  obtain ⟨n, φ, ψ, h⟩ := h
  obtain ⟨m, φ', ψ', h'⟩ := h'
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  let Φ : A →CP CStarMatrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ :=
    cpAdd (cpComp (cpBlock n m) φ) (cpComp (cpCorner Sum.swap) (cpComp (cpBlock m n) φ'))
  let Ψ : CStarMatrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ →CP A :=
    cpAdd (cpComp ψ (cpCorner Sum.inl)) (cpComp ψ' (cpCorner Sum.inr))
  refine ⟨n + m, cpComp (cpCorner e.symm) Φ, cpComp Ψ (cpCorner e), fun a ↦ ?_⟩
  have h1 : cpCorner e (cpCorner e.symm (Φ a)) = Φ a := by
    ext s t
    rw [cpCorner_apply, cpCorner_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h2 : cpCorner Sum.inl (Φ a) = φ a := by
    ext s t
    exact add_zero (φ a s t)
  have h3 : cpCorner Sum.inr (Φ a) = φ' a := by
    ext s t
    exact zero_add (φ' a s t)
  change S a + S' a = Ψ (cpCorner e (cpCorner e.symm (Φ a)))
  rw [h1]
  change S a + S' a = ψ (cpCorner Sum.inl (Φ a)) + ψ' (cpCorner Sum.inr (Φ a))
  rw [h2, h3, h, h']

end Cone

section Normalisation

/-- **The inequality of Cauchy and Schwarz** for [two columns over a C*-algebra](hyp:s,t): [‖∑ s_r*
t_r‖² ≤ ‖∑ s_r* s_r‖ ‖∑ t_r* t_r‖](goal). -/
lemma norm_sum_star_mul_sq_le {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {ι : Type*} [Fintype ι] (s t : ι → B) :
    ‖∑ r, star (s r) * t r‖ ^ 2 ≤ ‖∑ r, star (s r) * s r‖ * ‖∑ r, star (t r) * t r‖ := by
  let X : C⋆ᵐᵒᵈ(B, ι → B) := (WithCStarModule.equiv B (ι → B)).symm fun r ↦ star (t r)
  let Y : C⋆ᵐᵒᵈ(B, ι → B) := (WithCStarModule.equiv B (ι → B)).symm fun r ↦ star (s r)
  have h1 := CStarModule.norm_inner_le (A := B) (C⋆ᵐᵒᵈ(B, ι → B)) (x := X) (y := Y)
  have hX : inner B X X = ∑ r, star (t r) * t r :=
    Finset.sum_congr rfl fun r _ ↦ congrArg (star (t r) * ·) (star_star (t r))
  have hY : inner B Y Y = ∑ r, star (s r) * s r :=
    Finset.sum_congr rfl fun r _ ↦ congrArg (star (s r) * ·) (star_star (s r))
  have hXY : inner B X Y = ∑ r, star (s r) * t r :=
    Finset.sum_congr rfl fun r _ ↦ congrArg (star (s r) * ·) (star_star (t r))
  rw [hXY, CStarModule.norm_eq_sqrt_norm_inner_self (A := B) (x := X),
    CStarModule.norm_eq_sqrt_norm_inner_self (A := B) (x := Y), hX, hY] at h1
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _), mul_comm]

/-- [The norm of a completely positive map on a unital C*-algebra is attained at the unit](goal). -/
theorem norm_cp_le {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {B : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (φ : A →CP B) (z : A) :
    ‖φ z‖ ≤ ‖φ 1‖ * ‖z‖ := by
  let X : Fin 2 → Fin 2 → A := fun r j ↦ if r = 0 then ![1, z] j else 0
  obtain ⟨S, hS⟩ := exists_gram (φ.map_cstarMatrix_nonneg _ (gram_nonneg X))
  have h3 (i j : Fin 2) : φ (star (![1, z] i) * ![1, z] j) = ∑ r, star (S r i) * S r j := by
    rw [← hS]
    change _ = φ (∑ r, star (X r i) * X r j)
    rw [Fin.sum_univ_two]
    simp [X]
  have h00 : φ 1 = ∑ r, star (S r 0) * S r 0 := by
    rw [← h3]
    simp
  have h01 : φ z = ∑ r, star (S r 0) * S r 1 := by
    rw [← h3]
    simp
  have h11 : φ (star z * z) = ∑ r, star (S r 1) * S r 1 := by
    rw [← h3]
    simp
  have h4 : ‖φ (star z * z)‖ ≤ ‖z‖ ^ 2 * ‖φ 1‖ := by
    have h5 : star z * z ≤ ((‖z‖ ^ 2 : ℝ) : ℂ) • 1 := by
      have h6 := CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := z)
      rwa [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul] at h6
    have h7 : 0 ≤ φ (star z * z) := map_nonneg φ (star_mul_self_nonneg z)
    refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le h7 (OrderHomClass.mono φ h5)).trans_eq ?_
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have h8 := norm_sum_star_mul_sq_le (fun r ↦ S r 0) (fun r ↦ S r 1)
  rw [← h00, ← h01, ← h11] at h8
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc ‖φ z‖ ^ 2 ≤ ‖φ 1‖ * ‖φ (star z * z)‖ := h8
    _ ≤ ‖φ 1‖ * (‖z‖ ^ 2 * ‖φ 1‖) := by gcongr
    _ = (‖φ 1‖ * ‖z‖) ^ 2 := by ring

/-- For [a nonnegative element q of a unital C*-algebra and a number δ > 0](hyp:hq,hδ) there are
[self-adjoint elements T and R, inverse to each other, with T² = q + δ](goal). -/
lemma exists_sqrt_pair {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {q : B}
    (hq : 0 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T R : B, star T = T ∧ star R = R ∧ T * T = q + (δ : ℂ) • 1 ∧ T * R = 1 ∧ R * T = 1 := by
  let x : B := q + (δ : ℂ) • 1
  have h1 : (0 : B) ≤ (δ : ℂ) • 1 := by
    rw [Complex.coe_smul]
    exact smul_nonneg hδ.le zero_le_one
  have hx : 0 ≤ x := add_nonneg hq h1
  have hu : IsUnit x := by
    refine CStarAlgebra.isUnit_of_le ((δ : ℂ) • 1) (le_add_of_nonneg_left hq) ?_
    refine ⟨h1, ?_⟩
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (IsUnit.mk0 (δ : ℂ) (Complex.ofReal_ne_zero.mpr hδ.ne')).map (algebraMap ℂ B)
  obtain ⟨T, hT⟩ := (CFC.isUnit_sqrt_iff x hx).mpr hu
  have h2 : star (T : B) = T := by
    rw [hT]
    exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg x)).star_eq
  refine ⟨T, (T⁻¹ : Bˣ), h2, ?_, ?_, T.mul_inv, T.inv_mul⟩
  · have h3 : star T = T := Units.ext h2
    rw [← Units.coe_star, star_inv, h3]
  · rw [hT]
    exact CFC.sqrt_mul_sqrt_self x hx

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- [An element e of an approximate unit](goal) with e a e near a on a finite set. -/
lemma exists_unit_conj (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : A, 0 ≤ e ∧ ‖e‖ ≤ 1 ∧ ∀ a ∈ F, ‖e * a * e - a‖ < ε := by
  have hu := CStarAlgebra.increasingApproximateUnit A
  let u := CStarAlgebra.approximateUnit A
  have hne := hu.neBot
  suffices h : ∃ e : A, (0 ≤ e ∧ ‖e‖ ≤ 1) ∧ ∀ a ∈ F, ‖e * a * e - a‖ < ε by
    obtain ⟨e, ⟨h1, h2⟩, h3⟩ := h
    exact ⟨e, h1, h2, h3⟩
  refine ((hu.eventually_nonneg.and hu.eventually_norm).and
    ((Finset.eventually_all F).mpr fun a _ ↦ ?_)).exists
  have h1 : Tendsto (fun h ↦ h * a * h) u (𝓝 a) := by
    have h3 : Tendsto (fun h ↦ (h * a - a) * h) u (𝓝 0) := by
      have h4 := (tendsto_iff_norm_sub_tendsto_zero.mp (hu.tendsto_mul_right a))
      refine squeeze_zero_norm' (hu.eventually_norm.mono fun h hh ↦ ?_) h4
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hh)
    have h5 := h3.add (hu.tendsto_mul_left a)
    rw [zero_add] at h5
    exact h5.congr fun h ↦ by rw [sub_mul, sub_add_cancel]
  exact (tendsto_iff_norm_sub_tendsto_zero.mp h1).eventually (gt_mem_nhds hε)

/-- **Normalisation**: [if the identity of A is approximated on finite sets by maps which factor
through matrix algebras](hyp:hA), then [A has the completely positive approximation
property](goal). -/
theorem completelyPositiveApproximation_of_factorization
    (hA : ∀ (F : Finset A) (ε : ℝ), 0 < ε →
      ∃ S : A → A, FactorsThroughMatrices S ∧ ∀ a ∈ F, ‖S a - a‖ < ε) :
    CompletelyPositiveApproximationProperty A := by
  classical
  intro F ε hε
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ F, ‖a‖ ≤ M :=
    ⟨∑ a ∈ F, ‖a‖, Finset.sum_nonneg fun a _ ↦ norm_nonneg a,
      fun a ha ↦ Finset.single_le_sum (fun b _ ↦ norm_nonneg b) ha⟩
  let η : ℝ := ε / (4 * (1 + M))
  have hη : 0 < η := by positivity
  obtain ⟨e, he0, he1, heF⟩ := exists_unit_conj F hη
  have hes : star e = e := (IsSelfAdjoint.of_nonneg he0).star_eq
  obtain ⟨S, ⟨n, φ, ψ, hS⟩, hSF⟩ := hA (insert (e * e) (F.image fun a ↦ e * a * e)) η hη
  -- The value at the square of e, and its square root.
  let q := φ (e * e)
  have hq : 0 ≤ q := by
    refine map_nonneg φ ?_
    have h1 := star_mul_self_nonneg e
    rwa [hes] at h1
  let δ : ℝ := η / (‖ψ 1‖ + 1)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ * ‖ψ 1‖ ≤ η := by
    change η / (‖ψ 1‖ + 1) * ‖ψ 1‖ ≤ η
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (ψ 1)]
  obtain ⟨T, R, hTs, hRs, hTT, hTR, hRT⟩ := exists_sqrt_pair hq hδ
  -- The map into the matrices.
  let Φ : Unitization ℂ A →CP CStarMatrix (Fin n) (Fin n) ℂ :=
    cpComp (cpConj R) (cpComp φ (cpCut hes))
  have hΦ : ‖Φ 1‖ ≤ 1 := by
    have h1 : Φ 1 = star R * q * R := by
      change star R * φ (cpCut hes 1) * R = star R * q * R
      rw [cpCut_apply, Unitization.fst_one, Unitization.snd_one, one_smul, mul_zero, zero_mul,
        add_zero]
    have h2 : star R * q * R ≤ 1 := by
      have h3 : star R * q * R ≤ star R * (T * T) * R := by
        refine star_left_conjugate_le_conjugate ?_ R
        rw [hTT, Complex.coe_smul]
        exact le_add_of_nonneg_right (smul_nonneg hδ.le zero_le_one)
      refine h3.trans_eq ?_
      rw [hRs, ← mul_assoc, hRT, one_mul, hTR]
    rw [h1]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_left_conjugate_nonneg hq R)).mpr h2
  -- The map from the matrices.
  let κ : ℝ := 1 + 2 * η
  have hκ : 0 < κ := by positivity
  let c : ℝ := √κ⁻¹
  have hcc : c * c = κ⁻¹ := Real.mul_self_sqrt (by positivity)
  let Ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A := cpComp ψ (cpConj ((c : ℂ) • T))
  have hΨa (x : CStarMatrix (Fin n) (Fin n) ℂ) : Ψ x = ((κ⁻¹ : ℝ) : ℂ) • ψ (T * x * T) := by
    change ψ (star ((c : ℂ) • T) * x * ((c : ℂ) • T)) = _
    rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, hcc, map_smul, hTs]
  have hκn : ‖((κ⁻¹ : ℝ) : ℂ)‖ = κ⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hΨ : ‖Ψ 1‖ ≤ 1 := by
    rw [hΨa, mul_one, hTT, norm_smul, hκn, inv_mul_le_iff₀ hκ, mul_one, map_add, map_smul]
    have h1 : ‖ψ q‖ ≤ η + 1 := by
      have h2 := hSF _ (Finset.mem_insert_self _ _)
      rw [hS] at h2
      have h3 : ‖e * e‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ he1 (norm_nonneg _) he1)
      calc ‖ψ q‖ = ‖(ψ q - e * e) + e * e‖ := by rw [sub_add_cancel]
        _ ≤ η + 1 := (norm_add_le _ _).trans (add_le_add h2.le h3)
    have h4 : ‖(δ : ℂ) • ψ 1‖ ≤ η := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact hδ1
    refine (norm_add_le _ _).trans ((add_le_add h1 h4).trans_eq ?_)
    simp only [κ]
    ring
  refine ⟨n, cpComp Φ (cpInr A), Ψ, fun a ↦ ?_, fun x ↦ ?_, fun a ha ↦ ?_⟩
  · refine (norm_cp_le Φ (a : Unitization ℂ A)).trans ?_
    rw [Unitization.norm_inr]
    exact mul_le_of_le_one_left (norm_nonneg a) hΦ
  · exact (norm_cp_le Ψ x).trans (mul_le_of_le_one_left (norm_nonneg x) hΨ)
  · have h1 : cpComp Φ (cpInr A) a = R * φ (e * a * e) * R := by
      change star R * φ (cpCut hes (a : Unitization ℂ A)) * R = _
      rw [cpCut_apply, Unitization.fst_inr, Unitization.snd_inr, zero_smul, zero_add, hRs]
    have h2 : Ψ (cpComp Φ (cpInr A) a) = ((κ⁻¹ : ℝ) : ℂ) • S (e * a * e) := by
      rw [h1, hΨa, hS]
      congr 2
      calc T * (R * φ (e * a * e) * R) * T = (T * R) * φ (e * a * e) * (R * T) := by
            simp only [mul_assoc]
        _ = φ (e * a * e) := by rw [hTR, hRT, one_mul, mul_one]
    have h3 := hSF _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun a ↦ e * a * e) ha))
    have h4 : ((κ⁻¹ : ℝ) : ℂ) • S (e * a * e) - a =
        ((κ⁻¹ : ℝ) : ℂ) • ((S (e * a * e) - e * a * e) + (e * a * e - a)) -
          ((1 - κ⁻¹ : ℝ) : ℂ) • a := by
      rw [sub_add_sub_cancel, smul_sub, Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
      abel
    have hκ1 : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp only [κ]; linarith)
    have hκ2 : 1 - κ⁻¹ ≤ 2 * η := by
      have h5 : 1 - κ⁻¹ = (κ - 1) * κ⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hκ.ne', one_mul]
      rw [h5]
      calc (κ - 1) * κ⁻¹ ≤ (κ - 1) * 1 := by
            refine mul_le_mul_of_nonneg_left hκ1 ?_
            simp only [κ]
            linarith
        _ = 2 * η := by simp only [κ]; ring
    rw [h2, h4]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, hκn, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h6 : ‖(S (e * a * e) - e * a * e) + (e * a * e - a)‖ ≤ 2 * η :=
      (norm_add_le _ _).trans (by linarith [heF a ha])
    calc κ⁻¹ * ‖(S (e * a * e) - e * a * e) + (e * a * e - a)‖ + (1 - κ⁻¹) * ‖a‖
        ≤ 1 * (2 * η) + 2 * η * M := by
          refine add_le_add (mul_le_mul hκ1 h6 (norm_nonneg _) zero_le_one) ?_
          exact mul_le_mul hκ2 (hM a ha) (norm_nonneg _) (by positivity)
      _ = ε / 2 := by
          simp only [η]
          field_simp
          ring
      _ < ε := half_lt_self hε

end Normalisation

end Toolkit.Staging.NuclearCompressions
