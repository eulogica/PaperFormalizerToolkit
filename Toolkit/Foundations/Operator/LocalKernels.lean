module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic

/-!
# Kernels of positive type with bounded support

Let G be a group with a size function ℓ such that products of elements of bounded size have bounded
size. A subset N of G has local kernels if for each r and ε there is a real kernel k of positive
type on N with k(p, p) = 1, with k(p, q) ≥ 1 - ε if p⁻¹q has size at most r, and such that p⁻¹q has
bounded size if k(p, q) ≠ 0. This is a form of property A. It passes from the kernel of a
homomorphism to ℝ with a bounded section to the whole set. -/

@[expose] public section

namespace Toolkit.Foundations.Operator

variable {X G : Type*}

/-- [A real kernel is of positive type on a set](goal) if its finite matrices at points of the set
are positive semidefinite. -/
def IsPositiveKernelOn (k : X → X → ℝ) (N : Set X) : Prop :=
  ∀ (n : ℕ) (p : Fin n → X), (∀ i, p i ∈ N) →
    (Matrix.of fun i j ↦ k (p i) (p j) : Matrix (Fin n) (Fin n) ℝ).PosSemidef

namespace IsPositiveKernelOn

variable {k : X → X → ℝ} {N : Set X}

/-- [The finite matrices are positive semidefinite for each finite index type](goal). -/
lemma posSemidef (hk : IsPositiveKernelOn k N) {n : Type*} [Fintype n] (p : n → X)
    (hp : ∀ i, p i ∈ N) : (Matrix.of fun i j ↦ k (p i) (p j) : Matrix n n ℝ).PosSemidef := by
  have h1 := (hk _ (p ∘ (Fintype.equivFin n).symm) fun i ↦ hp _).submatrix (Fintype.equivFin n)
  refine cast (congrArg Matrix.PosSemidef ?_) h1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply,
    Equiv.symm_apply_apply]

/-- For [a kernel of positive type](hyp:hk) which is [one on the diagonal](hyp:h1), [the values have
absolute value at most one](goal). -/
lemma abs_le_one (hk : IsPositiveKernelOn k N) (h1 : ∀ p ∈ N, k p p = 1) {p q : X} (hp : p ∈ N)
    (hq : q ∈ N) : |k p q| ≤ 1 := by
  have h2 := hk.posSemidef ![p, q] (by simp [Fin.forall_fin_two, hp, hq])
  have h3 : k q p = k p q := by
    have := congrFun (congrFun h2.1 0) 1
    simpa [Matrix.conjTranspose_apply] using this
  have h4 := h2.dotProduct_mulVec_nonneg ![1, -1]
  have h5 := h2.dotProduct_mulVec_nonneg ![1, 1]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1 p hp, h1 q hq, h3] at h4 h5
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end IsPositiveKernelOn

variable [Group G]

/-- [A set in a group with a size function has local kernels](goal) if for each r and ε it has a
kernel of positive type which is 1 on the diagonal, at least 1 - ε at pairs for which the size of
p⁻¹q is at most r, and zero at pairs for which this size is large. -/
def HasLocalKernels (ℓ : G → ℝ) (N : Set G) : Prop :=
  ∀ r ε : ℝ, 0 < ε → ∃ (k : G → G → ℝ) (R : ℝ), IsPositiveKernelOn k N ∧ (∀ p ∈ N, k p p = 1) ∧
    (∀ p ∈ N, ∀ q ∈ N, ℓ (p⁻¹ * q) ≤ r → 1 - ε ≤ k p q) ∧
    ∀ p ∈ N, ∀ q ∈ N, k p q ≠ 0 → ℓ (p⁻¹ * q) ≤ R

/-- [The trivial subgroup has local kernels](goal). -/
lemma hasLocalKernels_one (ℓ : G → ℝ) : HasLocalKernels ℓ {1} := by
  refine fun r ε hε ↦ ⟨fun _ _ ↦ 1, ℓ 1, fun n p _ ↦ ?_, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ by linarith,
    ?_⟩
  · have h1 := Matrix.posSemidef_vecMulVec_self_star (R := ℝ) (fun _ : Fin n ↦ (1 : ℝ))
    refine cast (congrArg Matrix.PosSemidef ?_) h1
    ext i j
    simp [Matrix.vecMulVec_apply]
  · rintro p rfl q rfl -
    rw [inv_one, mul_one]

lemma HasLocalKernels.mono {ℓ : G → ℝ} {N N' : Set G} (h : HasLocalKernels ℓ N) (hN : N' ⊆ N) :
    HasLocalKernels ℓ N' := by
  intro r ε hε
  obtain ⟨k, R, h1, h2, h3, h4⟩ := h r ε hε
  exact ⟨k, R, fun n p hp ↦ h1 n p fun i ↦ hN (hp i), fun p hp ↦ h2 p (hN hp),
    fun p hp q hq ↦ h3 p (hN hp) q (hN hq), fun p hp q hq ↦ h4 p (hN hp) q (hN hq)⟩

section Step

variable {ℓ : G → ℝ} {N N' : Set G} {t : G → ℝ} {σ : ℝ → G}

/-- [The point of the fibre over i](goal) near a point p with t(p) close to i. -/
def fibrePoint (t : G → ℝ) (σ : ℝ → G) (i : ℤ) (p : G) : G := (σ i)⁻¹ * p * σ (i - t p)

/-- [The integers from the integral part of x on, in number L](goal). -/
noncomputable def window (L : ℕ) (x : ℝ) : Finset ℤ := Finset.Ico ⌊x⌋ (⌊x⌋ + L)

lemma abs_sub_le_of_mem_window {L : ℕ} (hL : 1 ≤ L) {x : ℝ} {i : ℤ} (hi : i ∈ window L x) :
    |(i : ℝ) - x| ≤ L := by
  rw [window, Finset.mem_Ico] at hi
  have h1 : ((⌊x⌋ : ℤ) : ℝ) ≤ i := by exact_mod_cast hi.1
  have h2 : (i : ℝ) + 1 ≤ ⌊x⌋ + L := by exact_mod_cast hi.2
  have h3 := Int.floor_le x
  have h4 := Int.lt_floor_add_one x
  have h5 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma card_window (L : ℕ) (x : ℝ) : (window L x).card = L := by
  rw [window, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

/-- [The windows of nearby points](hyp:h) [have a large intersection](goal). -/
lemma sub_le_card_window_inter {L : ℕ} {x y c : ℝ} (h : |x - y| ≤ c) :
    (L : ℝ) - (c + 1) ≤ ((window L x ∩ window L y).card : ℝ) := by
  have h1 : window L x ∩ window L y =
      Finset.Ico (max ⌊x⌋ ⌊y⌋) (min (⌊x⌋ + L) (⌊y⌋ + L)) := Finset.Ico_inter_Ico
  rw [h1, Int.card_Ico]
  have h2 : min (⌊x⌋ + L : ℤ) (⌊y⌋ + L) - max ⌊x⌋ ⌊y⌋ ≤
      ((min (⌊x⌋ + L : ℤ) (⌊y⌋ + L) - max ⌊x⌋ ⌊y⌋).toNat : ℤ) := Int.self_le_toNat _
  have h3 : ((min (⌊x⌋ + L : ℤ) (⌊y⌋ + L) - max ⌊x⌋ ⌊y⌋ : ℤ) : ℝ) ≤
      ((min (⌊x⌋ + L : ℤ) (⌊y⌋ + L) - max ⌊x⌋ ⌊y⌋).toNat : ℝ) := by exact_mod_cast h2
  refine le_trans ?_ h3
  have h4 := abs_le.mp h
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  have hy := Int.floor_le y
  have hy' := Int.lt_floor_add_one y
  push_cast
  rcases le_total ⌊x⌋ ⌊y⌋ with hxy | hxy
  · have hxy' : ((⌊x⌋ : ℤ) : ℝ) ≤ ⌊y⌋ := by exact_mod_cast hxy
    rw [min_eq_left (by linarith), max_eq_right hxy']
    linarith
  · have hxy' : ((⌊y⌋ : ℤ) : ℝ) ≤ ⌊x⌋ := by exact_mod_cast hxy
    rw [min_eq_right (by linarith), max_eq_left hxy']
    linarith

/-- [The kernel obtained from a kernel k' on the fibres](goal), averaged over the common window. -/
noncomputable def fibredKernel (t : G → ℝ) (σ : ℝ → G) (L : ℕ) (k' : G → G → ℝ) (p q : G) : ℝ :=
  (L : ℝ)⁻¹ * ∑ i ∈ window L (t p) ∩ window L (t q),
    k' (fibrePoint t σ i p) (fibrePoint t σ i q)

/-- Averages of kernels of positive type on the fibres are [of positive type](goal). -/
lemma isPositiveKernelOn_fibredKernel (L : ℕ) {k' : G → G → ℝ} (hk' : IsPositiveKernelOn k' N')
    (hN' : ∀ (i : ℤ), ∀ p ∈ N, fibrePoint t σ i p ∈ N') :
    IsPositiveKernelOn (fibredKernel t σ L k') N := by
  classical
  intro n p hp
  let I : Finset ℤ := Finset.univ.biUnion fun a ↦ window L (t (p a))
  let d (i : ℤ) (a : Fin n) : ℝ := if i ∈ window L (t (p a)) then 1 else 0
  let M (i : ℤ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun a b ↦ k' (fibrePoint t σ i (p a)) (fibrePoint t σ i (p b))
  have h1 : (Matrix.of fun a b ↦ fibredKernel t σ L k' (p a) (p b) : Matrix (Fin n) (Fin n) ℝ) =
      (L : ℝ)⁻¹ • ∑ i ∈ I, (Matrix.diagonal (d i)).conjTranspose * M i * Matrix.diagonal (d i) := by
    ext a b
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, fibredKernel]
    congr 1
    have h2 : window L (t (p a)) ∩ window L (t (p b)) =
        I.filter fun i ↦ i ∈ window L (t (p a)) ∧ i ∈ window L (t (p b)) := by
      ext i
      simp only [I, Finset.mem_inter, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      exact ⟨fun h ↦ ⟨⟨a, h.1⟩, h⟩, fun h ↦ h.2⟩
    rw [h2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul]
    simp only [d, M, Matrix.of_apply, Pi.star_apply]
    by_cases ha : i ∈ window L (t (p a)) <;> by_cases hb : i ∈ window L (t (p b)) <;>
      simp [ha, hb]
  rw [h1]
  refine Matrix.PosSemidef.smul (Matrix.posSemidef_sum _ fun i _ ↦ ?_)
    (inv_nonneg.mpr L.cast_nonneg)
  exact (hk' n _ fun a ↦ hN' i _ (hp a)).conjTranspose_mul_mul_same _

/-- **Local kernels along a homomorphism to ℝ**: let ℓ be a size function for which [products of
elements of bounded size have bounded size](hyp:hmul). Let [N be closed under products](hyp:hN), let
[t be additive on N](hyp:ht), [with bounded differences at pairs for which p⁻¹q has bounded
size](hyp:htb), and let σ be [a one-parameter group in N](hyp:hσN,hσ) which is [a section of
t](hyp:htσ) and [bounded on bounded sets](hyp:hσb). If [the elements of N with t = 0 lie in a
set N'](hyp:hN') [with local kernels](hyp:h), then [N has local kernels](goal). -/
theorem HasLocalKernels.of_fibration
    (hmul : ∀ r s : ℝ, ∃ u : ℝ, ∀ g h, ℓ g ≤ r → ℓ h ≤ s → ℓ (g * h) ≤ u)
    (hN : ∀ g ∈ N, ∀ h ∈ N, g * h ∈ N) (ht : ∀ g ∈ N, ∀ h ∈ N, t (g * h) = t g + t h)
    (htb : ∀ r : ℝ, ∃ c : ℝ, ∀ p ∈ N, ∀ q ∈ N, ℓ (p⁻¹ * q) ≤ r → |t p - t q| ≤ c)
    (hσN : ∀ x, σ x ∈ N) (hσ : ∀ x y, σ (x + y) = σ x * σ y) (htσ : ∀ x, t (σ x) = x)
    (hσb : ∀ c : ℝ, ∃ u : ℝ, ∀ x, |x| ≤ c → ℓ (σ x) ≤ u) (hN' : ∀ g ∈ N, t g = 0 → g ∈ N')
    (h : HasLocalKernels ℓ N') : HasLocalKernels ℓ N := by
  have hσ0 : σ 0 = 1 := by simpa using hσ 0 0
  have hσi (x : ℝ) : (σ x)⁻¹ = σ (-x) := by
    rw [inv_eq_iff_mul_eq_one, ← hσ, add_neg_cancel, hσ0]
  have hfib (i : ℤ) (p : G) (hp : p ∈ N) : fibrePoint t σ i p ∈ N' := by
    have h1 : (σ i)⁻¹ * p ∈ N := hN _ (hσi i ▸ hσN _) _ hp
    refine hN' _ (hN _ h1 _ (hσN _)) ?_
    rw [fibrePoint, ht _ h1 _ (hσN _), hσi, ht _ (hσN _) _ hp, htσ, htσ]
    ring
  have hdiff (i : ℤ) (p q : G) : (fibrePoint t σ i p)⁻¹ * fibrePoint t σ i q =
      σ (t p - i) * (p⁻¹ * q) * σ (i - t q) := by
    rw [fibrePoint, fibrePoint, mul_inv_rev, mul_inv_rev, inv_inv, hσi (i - t p), neg_sub]
    group
  have hdiff' (i : ℤ) (p q : G) : p⁻¹ * q = σ (i - t p) *
      ((fibrePoint t σ i p)⁻¹ * fibrePoint t σ i q) * σ (t q - i) := by
    have h1 : σ (i - t p) * σ (t p - i) = 1 := by rw [← hσ, sub_add_sub_cancel, sub_self, hσ0]
    have h2 : σ (i - t q) * σ (t q - i) = 1 := by rw [← hσ, sub_add_sub_cancel, sub_self, hσ0]
    calc p⁻¹ * q = (σ (i - t p) * σ (t p - i)) * (p⁻¹ * q) * (σ (i - t q) * σ (t q - i)) := by
          rw [h1, h2, one_mul, mul_one]
      _ = _ := by
          rw [hdiff]
          group
  intro r ε hε
  obtain ⟨c, hc⟩ := htb r
  set ε' := min ε 1 / 2 with hε'
  have hε0 : 0 < ε' := by positivity
  have hε1 : ε' ≤ 1 / 2 := by
    rw [hε']
    linarith [min_le_right ε 1]
  have hεε : 2 * ε' ≤ ε := by
    rw [hε']
    linarith [min_le_left ε 1]
  obtain ⟨L, hL⟩ := exists_nat_gt (max 1 ((c + 1) / ε'))
  have hL1 : (1 : ℝ) < L := (le_max_left _ _).trans_lt hL
  have hL1' : 1 ≤ L := by exact_mod_cast hL1.le
  have hL0 : (0 : ℝ) < L := by linarith
  have hLc : c + 1 ≤ ε' * L := by
    have h1 := (le_max_right _ _).trans_lt hL
    rw [div_lt_iff₀ hε0] at h1
    linarith
  obtain ⟨u, hu⟩ := hσb L
  obtain ⟨u₁, hu₁⟩ := hmul u r
  obtain ⟨r', hr'⟩ := hmul u₁ u
  obtain ⟨k', R', h1, h2, h3, h4⟩ := h r' ε' hε0
  obtain ⟨u₂, hu₂⟩ := hmul u R'
  obtain ⟨R, hR⟩ := hmul u₂ u
  refine ⟨fibredKernel t σ L k', R, isPositiveKernelOn_fibredKernel L h1 fun i p hp ↦ hfib i p hp,
    fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
  · rw [fibredKernel, Finset.inter_self, Finset.sum_congr rfl fun i _ ↦ h2 _ (hfib i p hp),
      Finset.sum_const, card_window, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hL0.ne']
  · have h5 : ∀ i ∈ window L (t p) ∩ window L (t q),
        1 - ε' ≤ k' (fibrePoint t σ i p) (fibrePoint t σ i q) := by
      intro i hi
      rw [Finset.mem_inter] at hi
      refine h3 _ (hfib i p hp) _ (hfib i q hq) ?_
      rw [hdiff]
      refine hr' _ _ (hu₁ _ _ (hu _ ?_) hpq) (hu _ (abs_sub_le_of_mem_window hL1' hi.2))
      rw [abs_sub_comm]
      exact abs_sub_le_of_mem_window hL1' hi.1
    have h6 := Finset.card_nsmul_le_sum _ _ _ h5
    rw [nsmul_eq_mul] at h6
    have h7 := sub_le_card_window_inter (L := L) (hc p hp q hq hpq)
    rw [fibredKernel, ← div_eq_inv_mul, le_div_iff₀ hL0]
    refine le_trans ?_ h6
    calc (1 - ε) * L ≤ ((1 - ε') * (1 - ε')) * L := by
          gcongr
          nlinarith
      _ = (L - ε' * L) * (1 - ε') := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          linarith
  · rw [fibredKernel] at hpq
    obtain ⟨i, hi, hik⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hpq)
    rw [Finset.mem_inter] at hi
    have h5 := h4 _ (hfib i p hp) _ (hfib i q hq) hik
    rw [hdiff' i]
    refine hR _ _ (hu₂ _ _ (hu _ (abs_sub_le_of_mem_window hL1' hi.1)) h5) (hu _ ?_)
    rw [abs_sub_comm]
    exact abs_sub_le_of_mem_window hL1' hi.2

/-- **Local kernels along finitely many homomorphisms to ℝ**: the statement for one homomorphism
holds for [a finite family of homomorphisms](hyp:ht,htb) with [sections](hyp:hσN,hσ,htσ,hσb) such
that each homomorphism vanishes on the sections of the others. -/
theorem HasLocalKernels.of_fibrations {κ : Type*} [Fintype κ] [DecidableEq κ] {t : κ → G → ℝ}
    {σ : κ → ℝ → G} (hmul : ∀ r s : ℝ, ∃ u : ℝ, ∀ g h, ℓ g ≤ r → ℓ h ≤ s → ℓ (g * h) ≤ u)
    (hN : ∀ g ∈ N, ∀ h ∈ N, g * h ∈ N)
    (ht : ∀ j, ∀ g ∈ N, ∀ h ∈ N, t j (g * h) = t j g + t j h)
    (htb : ∀ j, ∀ r : ℝ, ∃ c : ℝ, ∀ p ∈ N, ∀ q ∈ N, ℓ (p⁻¹ * q) ≤ r → |t j p - t j q| ≤ c)
    (hσN : ∀ j x, σ j x ∈ N) (hσ : ∀ j x y, σ j (x + y) = σ j x * σ j y)
    (htσ : ∀ j i x, t i (σ j x) = if i = j then x else 0)
    (hσb : ∀ j, ∀ c : ℝ, ∃ u : ℝ, ∀ x, |x| ≤ c → ℓ (σ j x) ≤ u)
    (h : HasLocalKernels ℓ {g ∈ N | ∀ j, t j g = 0}) : HasLocalKernels ℓ N := by
  have h1 : ∀ J : Finset κ, HasLocalKernels ℓ {g ∈ N | ∀ j ∈ J, t j g = 0} →
      HasLocalKernels ℓ N := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact fun h ↦ h.mono fun g hg ↦ ⟨hg, by simp⟩
    | insert a J ha ih =>
      refine fun h ↦ ih (h.of_fibration (t := t a) (σ := σ a) hmul ?_ ?_ ?_ ?_ (hσ a) ?_ (hσb a) ?_)
      · exact fun g hg h hh ↦ ⟨hN _ hg.1 _ hh.1, fun j hj ↦ by
          rw [ht j _ hg.1 _ hh.1, hg.2 j hj, hh.2 j hj, add_zero]⟩
      · exact fun g hg h hh ↦ ht a _ hg.1 _ hh.1
      · intro r
        obtain ⟨c, hc⟩ := htb a r
        exact ⟨c, fun p hp q hq ↦ hc p hp.1 q hq.1⟩
      · exact fun x ↦ ⟨hσN a x, fun j hj ↦ by rw [htσ]; exact if_neg fun h : j = a ↦ ha (h ▸ hj)⟩
      · exact fun x ↦ by rw [htσ, if_pos rfl]
      · exact fun g hg hga ↦ ⟨hg.1, fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with rfl | hj
          exacts [hga, hg.2 j hj]⟩
  exact h1 Finset.univ (h.mono fun g hg ↦ ⟨hg.1, fun j ↦ hg.2 j (Finset.mem_univ j)⟩)

end Step

/-- [A discrete group has finite kernels](goal) if for each finite set E and ε there is a kernel of
positive type which is 1 on the diagonal, at least 1 - ε at the pairs (s, g⁻¹s) with g in E, and
zero at the pairs (s, g⁻¹s) with g outside a finite set. -/
def HasFiniteKernels (Γ : Type*) [Group Γ] : Prop :=
  ∀ (E : Finset Γ) (ε : ℝ), 0 < ε → ∃ (k : Γ → Γ → ℝ) (F : Finset Γ),
    IsPositiveKernelOn k Set.univ ∧ (∀ s, k s s = 1) ∧
    (∀ s, ∀ g ∈ E, 1 - ε ≤ k s (g⁻¹ * s)) ∧ ∀ s g, k s (g⁻¹ * s) ≠ 0 → g ∈ F

/-- Let [f map a group G to a set N with local kernels](hyp:hf,h), so that [f(p)⁻¹f(q) has bounded
size if p⁻¹q has bounded size](hyp:h1) and [conversely](hyp:h2). Then [G has local kernels](goal).
-/
theorem HasLocalKernels.of_map {G' : Type*} [Group G'] {ℓ : G → ℝ} {ℓ' : G' → ℝ} {N : Set G'}
    {f : G → G'} (hf : ∀ g, f g ∈ N)
    (h1 : ∀ r : ℝ, ∃ u : ℝ, ∀ p q, ℓ (p⁻¹ * q) ≤ r → ℓ' ((f p)⁻¹ * f q) ≤ u)
    (h2 : ∀ r : ℝ, ∃ u : ℝ, ∀ p q, ℓ' ((f p)⁻¹ * f q) ≤ r → ℓ (p⁻¹ * q) ≤ u)
    (h : HasLocalKernels ℓ' N) : HasLocalKernels ℓ Set.univ := by
  intro r ε hε
  obtain ⟨u, hu⟩ := h1 r
  obtain ⟨k, R, hk, hk1, hkε, hkR⟩ := h u ε hε
  obtain ⟨R', hR'⟩ := h2 R
  exact ⟨fun p q ↦ k (f p) (f q), R', fun n p _ ↦ hk n (f ∘ p) fun i ↦ hf _, fun p _ ↦ hk1 _ (hf p),
    fun p _ q _ hpq ↦ hkε _ (hf p) _ (hf q) (hu p q hpq),
    fun p _ q _ hpq ↦ hR' p q (hkR _ (hf p) _ (hf q) hpq)⟩

/-- Let [G have local kernels](hyp:h). If [a homomorphism φ from Γ to G has only finitely many
values of bounded size, counted with multiplicity](hyp:hφ), then [Γ has finite kernels](goal). -/
theorem HasLocalKernels.hasFiniteKernels {Γ : Type*} [Group Γ] {ℓ : G → ℝ}
    (h : HasLocalKernels ℓ Set.univ) (φ : Γ →* G) (hφ : ∀ r : ℝ, {γ | ℓ (φ γ) ≤ r}.Finite) :
    HasFiniteKernels Γ := by
  intro E ε hε
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ g ∈ E, ℓ (φ g) ≤ r := by
    obtain ⟨r, hr⟩ := (E.image fun g ↦ ℓ (φ g)).bddAbove
    exact ⟨r, fun g hg ↦ hr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))⟩
  obtain ⟨k, R, hk, hk1, hkε, hkR⟩ := h r ε hε
  have h1 (s g : Γ) : (φ s⁻¹)⁻¹ * φ (g⁻¹ * s)⁻¹ = φ g := by
    rw [← map_inv, ← map_mul]
    group
  refine ⟨fun s t ↦ k (φ s⁻¹) (φ t⁻¹), (hφ R).toFinset, fun n p _ ↦ hk n _ fun _ ↦ Set.mem_univ _,
    fun s ↦ hk1 _ (Set.mem_univ _), fun s g hg ↦ ?_, fun s g hsg ↦ ?_⟩
  · refine hkε _ (Set.mem_univ _) _ (Set.mem_univ _) ?_
    rw [h1]
    exact hr g hg
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← h1 s g]
    exact hkR _ (Set.mem_univ _) _ (Set.mem_univ _) hsg

end Toolkit.Foundations.Operator
