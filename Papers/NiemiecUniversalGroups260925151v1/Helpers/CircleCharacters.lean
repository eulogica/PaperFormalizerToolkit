module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.GroupTheory.CosetCover
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Algebra
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.AlgebraFacts
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.FiniteExtensionProperty

/-! Homomorphisms of a countable abelian group into the circle that are small on a given finite set
and independent of a given homomorphism into a torus. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open Finset
open scoped Pointwise

section Circle

/-- [The class of a real number has norm at most its absolute value](goal). -/
lemma norm_unitAddCircle_coe_le (r : ℝ) : ‖(r : UnitAddCircle)‖ ≤ |r| :=
  QuotientAddGroup.norm_mk_le_norm

/-- For [a positive integer](hyp:hB) and points x and y of the circle, [y is the multiple by the
integer of some point whose distance from x is at most the inverse of the integer](goal). -/
lemma exists_nsmul_eq_near {B : ℕ} (hB : 0 < B) (x y : UnitAddCircle) :
    ∃ z, B • z = y ∧ ‖z - x‖ ≤ 1 / (B : ℝ) := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (y - B • x)
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hr0 : (((r - round r) : ℝ) : UnitAddCircle) = y - B • x := by
    rw [AddCircle.coe_sub, ← hr]
    have h : ((round r : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨round r, by simp⟩
    rw [h, sub_zero]
  refine ⟨x + (((r - round r) / B : ℝ) : UnitAddCircle), ?_, ?_⟩
  · rw [smul_add, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hB'.ne', hr0]
    abel
  · rw [add_sub_cancel_left]
    refine (norm_unitAddCircle_coe_le _).trans ?_
    rw [abs_div, abs_of_pos hB']
    gcongr
    exact (abs_sub_round r).trans (by norm_num)

/-- For [a positive integer B](hyp:hB) and finitely many points of the circle, [some point has
its multiples by the successive powers of B within the inverse of B of the given points](goal). -/
lemma exists_powers_near {B : ℕ} (hB : 0 < B) :
    ∀ (M : ℕ) (s : Fin M → UnitAddCircle), ∃ x, ∀ q : Fin M, ‖B ^ (q : ℕ) • x - s q‖ ≤ 1 / (B : ℝ)
  | 0, _ => ⟨0, fun q ↦ q.elim0⟩
  | M + 1, s => by
    obtain ⟨y, hy⟩ := exists_powers_near hB M fun q ↦ s q.succ
    obtain ⟨x, hx, hxs⟩ := exists_nsmul_eq_near hB (s 0) y
    refine ⟨x, fun q ↦ ?_⟩
    induction q using Fin.cases with
    | zero => simpa using hxs
    | succ q =>
      rw [Fin.val_succ, pow_succ, mul_smul, hx]
      exact hy q

end Circle

section Extension

variable {G : Type u} [AddCommGroup G]

/-- Let [Q be a divisible abelian group](hyp:Q). [An element g of an abelian group and an element θ
of Q, each integer that annihilates g also annihilating θ](hyp:h), [admit a homomorphism that sends
g to θ](goal). -/
lemma exists_hom_apply_eq {Q : Type*} [AddCommGroup Q] [DivisibleBy Q ℤ] (g : G) (θ : Q)
    (h : ∀ k : ℤ, k • g = 0 → k • θ = 0) : ∃ χ : G →+ Q, χ g = θ := by
  let f : ℤ →+ AddSubgroup.zmultiples g := (zmultiplesHom G g).codRestrict _ fun k ↦ ⟨k, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, k, rfl⟩
    exact ⟨k, rfl⟩
  have hker : f.ker ≤ (zmultiplesHom Q θ).ker := fun k hk ↦ h k (congrArg Subtype.val hk)
  let χ₀ : AddSubgroup.zmultiples g →+ Q := f.liftOfSurjective hf ⟨_, hker⟩
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_divisible Q).extension_property_addMonoidHom
    (AddSubgroup.zmultiples g).subtype Subtype.val_injective χ₀
  refine ⟨χ, ?_⟩
  have h1 : χ₀ (f 1) = zmultiplesHom Q θ 1 :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨zmultiplesHom Q θ, hker⟩ 1
  have h2 : ((f 1 : AddSubgroup.zmultiples g) : G) = g := one_zsmul g
  have h3 := DFunLike.congr_fun hχ (f 1)
  rw [h1, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, h2, zmultiplesHom_apply,
    one_smul] at h3
  exact h3

/-- Let [Q be a divisible abelian group](hyp:Q). If [each integer multiple of g in a
subgroup is by an integer that annihilates the element θ of Q](hyp:h), then [some homomorphism
vanishes on the subgroup and sends g to θ](goal). -/
lemma exists_hom_apply_eq_of_subgroup {Q : Type*} [AddCommGroup Q] [DivisibleBy Q ℤ]
    (Δ : AddSubgroup G) (g : G) (θ : Q) (h : ∀ k : ℤ, k • g ∈ Δ → k • θ = 0) :
    ∃ χ : G →+ Q, (∀ a ∈ Δ, χ a = 0) ∧ χ g = θ := by
  obtain ⟨χ, hχ⟩ := exists_hom_apply_eq (QuotientAddGroup.mk g : G ⧸ Δ) θ fun k hk ↦
    h k ((QuotientAddGroup.eq_zero_iff _).mp hk)
  refine ⟨χ.comp (QuotientAddGroup.mk' Δ), fun a ha ↦ ?_, hχ⟩
  have h1 : (QuotientAddGroup.mk' Δ) a = 0 := (QuotientAddGroup.eq_zero_iff a).mpr ha
  rw [AddMonoidHom.comp_apply, h1, map_zero]

/-- If [the integer n is positive](hyp:hn), [an integer divisible by n annihilates the class of the
inverse of n in the circle](goal). -/
lemma zsmul_inv_eq_zero {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : (n : ℤ) ∣ k) (l : ℕ) :
    k • (((l : ℝ) / n : ℝ) : UnitAddCircle) = 0 := by
  obtain ⟨j, rfl⟩ := hk
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
  refine ⟨j * l, ?_⟩
  simp only [zsmul_eq_mul, mul_one]
  push_cast
  field_simp

/-- For [a nonzero element of an abelian group](hyp:hx), [some homomorphism into the circle is
nonzero at it](goal). -/
lemma exists_circle_character_ne_zero {x : G} (hx : x ≠ 0) :
    ∃ χ : G →+ UnitAddCircle, χ x ≠ 0 := by
  have hne {o : ℕ} (ho : 2 ≤ o) : ((((1 : ℕ) : ℝ) / o : ℝ) : UnitAddCircle) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    have h1 : (2 : ℝ) ≤ o := by exact_mod_cast ho
    have h2 : (n : ℝ) * o = 1 := by
      rw [zsmul_eq_mul, mul_one] at hn
      rw [hn]
      push_cast
      field_simp
    have h3 : n * (o : ℤ) = 1 := by exact_mod_cast h2
    have h4 := Int.eq_one_or_neg_one_of_mul_eq_one' h3
    omega
  by_cases ho : addOrderOf x = 0
  · obtain ⟨χ, hχ⟩ := exists_hom_apply_eq x ((((1 : ℕ) : ℝ) / (2 : ℕ) : ℝ) : UnitAddCircle)
      fun k hk ↦ by
        have h1 := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk
        rw [ho] at h1
        have h2 : k = 0 := by simpa using h1
        rw [h2, zero_smul]
    exact ⟨χ, hχ ▸ hne le_rfl⟩
  · have ho1 : addOrderOf x ≠ 1 := fun h ↦ hx (AddMonoid.addOrderOf_eq_one_iff.mp h)
    obtain ⟨χ, hχ⟩ := exists_hom_apply_eq x ((((1 : ℕ) : ℝ) / addOrderOf x : ℝ) : UnitAddCircle)
      fun k hk ↦ zsmul_inv_eq_zero (Nat.pos_of_ne_zero ho)
        (addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk) 1
    exact ⟨χ, hχ ▸ hne (by omega)⟩

end Extension

section Unbounded

variable {G : Type u} [AddCommGroup G] {R : Type*} [Fintype R]

/-- For [an element of infinite order](hyp:hz), a homomorphism ρ into a torus, a finite set and
[a positive tolerance](hyp:hκ), [some homomorphism into the circle is small on the finite set and
has values close to every point at elements at which ρ is small](goal). -/
lemma exists_dense_character_of_not_torsion (ρ : G →+ (R → UnitAddCircle)) (A : Finset G) {z : G}
    (hz : ¬ IsOfFinAddOrder z) {κ : ℝ} (hκ : 0 < κ) :
    ∃ χ : G →+ UnitAddCircle, (∀ a ∈ A, ‖χ a‖ ≤ κ) ∧
      ∀ x, ∃ c, ‖ρ c‖ ≤ κ ∧ ‖χ c - x‖ ≤ κ := by
  classical
  obtain ⟨h, hhz⟩ := exists_hom_apply_eq z (1 : ℝ) fun k hk ↦ by
    by_contra hne
    refine hz (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, fun h0 ↦ hne ?_, hk⟩)
    rw [h0, zero_smul]
  let y := ρ z
  obtain ⟨t, hts, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    ((isCompact_univ (X := R → UnitAddCircle)).totallyBounded.subset
      (Set.subset_univ (Set.range fun l : ℤ ↦ l • y))) κ hκ
  obtain ⟨F, hF⟩ := htf.exists_finset_coe
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ l : ℤ, ∃ j : ℤ, |j| ≤ N ∧ ‖l • y - j • y‖ < κ := by
    have hj (p : t) : ∃ j : ℤ, j • y = p := hts p.property
    choose j hj using hj
    have := htf.fintype
    refine ⟨∑ p : t, (j p).natAbs, fun l ↦ ?_⟩
    obtain ⟨p, hp, hlp⟩ := Set.mem_iUnion₂.mp (hcov ⟨l, rfl⟩)
    refine ⟨j ⟨p, hp⟩, ?_, ?_⟩
    · have h1 : (j ⟨p, hp⟩).natAbs ≤ ∑ p : t, (j p).natAbs :=
        single_le_sum (f := fun p ↦ (j p).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    · rw [hj, ← dist_eq_norm]
      exact hlp
  let T : ℝ := N + 1 + ∑ a ∈ A, |h a|
  have hsum : 0 ≤ ∑ a ∈ A, |h a| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hT : 0 < T := by positivity
  let θ : ℝ := κ / T
  have hθ : 0 < θ := div_pos hκ hT
  have hθT : θ * T = κ := div_mul_cancel₀ _ hT.ne'
  let χ : G →+ UnitAddCircle := (QuotientAddGroup.mk' _).comp ((AddMonoidHom.mulLeft θ).comp h)
  have hχ (g : G) : χ g = ((θ * h g : ℝ) : UnitAddCircle) := rfl
  refine ⟨χ, fun a ha ↦ ?_, fun x ↦ ?_⟩
  · rw [hχ]
    refine (norm_unitAddCircle_coe_le _).trans ?_
    rw [abs_mul, abs_of_pos hθ, ← hθT]
    gcongr
    have h1 : |h a| ≤ ∑ a ∈ A, |h a| :=
      single_le_sum (f := fun a ↦ |h a|) (fun _ _ ↦ abs_nonneg _) ha
    have h2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  · obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨j, hj, hjy⟩ := hN ⌊r / θ⌋
    refine ⟨(⌊r / θ⌋ - j) • z, ?_, ?_⟩
    · rw [map_zsmul, sub_smul]
      exact hjy.le
    · have h1 : χ ((⌊r / θ⌋ - j) • z) - (QuotientAddGroup.mk r : UnitAddCircle) =
          ((θ * (⌊r / θ⌋ - j : ℤ) - r : ℝ) : UnitAddCircle) := by
        rw [hχ, map_zsmul, hhz, zsmul_eq_mul, mul_one]
        rfl
      rw [h1]
      refine (norm_unitAddCircle_coe_le _).trans ?_
      have h2 : θ * ⌊r / θ⌋ ≤ r := by
        have := mul_le_mul_of_nonneg_left (Int.floor_le (r / θ)) hθ.le
        rwa [mul_div_cancel₀ _ hθ.ne'] at this
      have h3 : r ≤ θ * ⌊r / θ⌋ + θ := by
        have := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (r / θ)).le hθ.le
        rwa [mul_div_cancel₀ _ hθ.ne', mul_add, mul_one] at this
      have h4 : |θ * (j : ℝ)| ≤ θ * N := by
        rw [abs_mul, abs_of_pos hθ]
        gcongr
        exact_mod_cast hj
      have h5 : θ * N + θ ≤ κ := by
        rw [← hθT]
        have : (N : ℝ) + 1 ≤ T := by linarith
        nlinarith
      push_cast
      rw [abs_le] at h4 ⊢
      constructor <;> nlinarith [h4.1, h4.2]

/-- In a torus, for [a positive tolerance](hyp:hε), [there is a bound such that every point has a
positive multiple below the bound that is close to zero](goal). -/
lemma exists_recurrence_bound (R : Type*) [Fintype R] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ y : R → UnitAddCircle, ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ ‖j • y‖ < ε := by
  classical
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_univ (X := R → UnitAddCircle)) (half_pos hε)
  have := htf.fintype
  refine ⟨Fintype.card t, fun y ↦ ?_⟩
  have h1 (n : ℕ) : ∃ p : t, dist (n • y) p < ε / 2 := by
    obtain ⟨p, hp, h⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ (n • y)))
    exact ⟨⟨p, hp⟩, h⟩
  choose p hp using h1
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun n : Fin (Fintype.card t + 1) ↦ p n) (by simp)
  have key {a b : ℕ} (hlt : a < b) (hb : b < Fintype.card t + 1) (heq : p a = p b) :
      ∃ j : ℕ, 0 < j ∧ j ≤ Fintype.card t ∧ ‖j • y‖ < ε := by
    refine ⟨b - a, by omega, by omega, ?_⟩
    have h2 : (b - a) • y = b • y - a • y := by
      rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hlt.le]
    rw [h2, ← dist_eq_norm]
    have h3 := hp a
    rw [heq] at h3
    have h4 := dist_triangle_right (b • y) (a • y) (p b : R → UnitAddCircle)
    linarith [hp b]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact key h b.isLt heq
  · exact key h a.isLt heq.symm

/-- For [a torsion abelian group](hyp:htor) [with no finite exponent](hyp:hexp), a homomorphism ρ
into a torus, a finite set and [a positive tolerance](hyp:hκ), [some homomorphism into the circle
vanishes on the finite set and has values close to every point at elements at which ρ is
small](goal). -/
lemma exists_dense_character_of_torsion (htor : ∀ g : G, IsOfFinAddOrder g)
    (hexp : ¬ AddMonoid.ExponentExists G) (ρ : G →+ (R → UnitAddCircle)) (A : Finset G) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ χ : G →+ UnitAddCircle, (∀ a ∈ A, ‖χ a‖ ≤ κ) ∧
      ∀ x, ∃ c, ‖ρ c‖ ≤ κ ∧ ‖χ c - x‖ ≤ κ := by
  classical
  let Δ := AddSubgroup.closure (A : Set G)
  have hΔ : Finite Δ := finite_closure_of_torsion A.finite_toSet fun a _ ↦ htor a
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / κ)
  have hJ0 : (0 : ℝ) < J := (by positivity : (0 : ℝ) < 1 / κ).trans hJ
  have hJ0' : 0 < J := by exact_mod_cast hJ0
  have hJκ : 1 / (J : ℝ) ≤ κ := by
    rw [div_le_iff₀ hJ0]
    rw [div_lt_iff₀ hκ] at hJ
    linarith
  obtain ⟨N, hN⟩ := exists_recurrence_bound R (ε := κ / (2 * J)) (by positivity)
  -- An element of large order modulo the finite subgroup.
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, ∀ n : ℕ, 0 < n → n ≤ J * N → n • g₀ ∉ Δ := by
    by_contra hcon
    push Not at hcon
    refine hexp ⟨(J * N).factorial * Nat.card Δ, by
      have := Nat.card_pos (α := Δ)
      positivity, fun g ↦ ?_⟩
    obtain ⟨n, hn, hnJ, hng⟩ := hcon g
    obtain ⟨m, hm⟩ := Nat.dvd_factorial hn hnJ
    have h1 : Nat.card Δ • (⟨n • g, hng⟩ : Δ) = 0 := card_nsmul_eq_zero'
    have h2 : Nat.card Δ • n • g = 0 := congrArg Subtype.val h1
    rw [hm, mul_comm n m, mul_assoc, mul_smul, mul_comm n, mul_smul, h2, smul_zero]
  obtain ⟨j, hj0, hjN, hj⟩ := hN (ρ g₀)
  let g := j • g₀
  have hρg : ‖ρ g‖ < κ / (2 * J) := by rwa [map_nsmul]
  let o := addOrderOf (QuotientAddGroup.mk g : G ⧸ Δ)
  have hoiff (k : ℤ) : k • g ∈ Δ ↔ (o : ℤ) ∣ k := by
    rw [addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul,
      QuotientAddGroup.eq_zero_iff]
  have ho0 : 0 < o := by
    obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (htor g)
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have h1 := (hoiff n).mp (by rw [natCast_zsmul, h]; exact zero_mem _)
    rw [h0] at h1
    have h2 : (n : ℤ) = 0 := by simpa using h1
    omega
  have hoJ : J < o := by
    by_contra hle
    refine hg₀ (o * j) (by positivity) (Nat.mul_le_mul (not_lt.mp hle) hjN) ?_
    have h1 := (hoiff o).mpr dvd_rfl
    rwa [natCast_zsmul, smul_smul] at h1
  let k := o / J
  have hk1 : 1 ≤ k := (Nat.one_le_div_iff hJ0').mpr hoJ.le
  have hkJ : k * J ≤ o := Nat.div_mul_le_self o J
  have hkJ' : o ≤ 2 * k * J := by
    have h1 : o < J * k + J := Nat.lt_mul_div_succ o hJ0'
    nlinarith
  let θ : ℝ := (k : ℝ) / o
  have ho0' : (0 : ℝ) < o := by exact_mod_cast ho0
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk1
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / J := by
    rw [div_le_div_iff₀ ho0' hJ0, one_mul]
    exact_mod_cast hkJ
  have hθ2 : 1 / θ ≤ 2 * J := by
    rw [one_div_div, div_le_iff₀ hk0']
    have h1 : (o : ℝ) ≤ 2 * k * J := by exact_mod_cast hkJ'
    linarith
  obtain ⟨χ, hχΔ, hχg⟩ := exists_hom_apply_eq_of_subgroup Δ g (θ : UnitAddCircle) fun n hn ↦
    zsmul_inv_eq_zero ho0 ((hoiff n).mp hn) k
  refine ⟨χ, fun a ha ↦ ?_, fun x ↦ ?_⟩
  · rw [hχΔ a (AddSubgroup.subset_closure ha), norm_zero]
    exact hκ.le
  · obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective x
    let r := Int.fract r₀
    have hr : (r : UnitAddCircle) = x := by
      rw [← hr₀]
      exact AddCircle.coe_fract r₀
    have hr0 : 0 ≤ r := Int.fract_nonneg _
    have hr1 : r ≤ 1 := (Int.fract_lt_one _).le
    let l := ⌊r / θ⌋₊
    have hl : (l : ℝ) ≤ r / θ := Nat.floor_le (by positivity)
    have hl' : r / θ < l + 1 := Nat.lt_floor_add_one _
    refine ⟨l • g, ?_, ?_⟩
    · rw [map_nsmul]
      have h1 : (l : ℝ) ≤ 2 * J := by
        refine hl.trans (le_trans ?_ hθ2)
        gcongr
      calc ‖l • ρ g‖ ≤ l * ‖ρ g‖ := norm_nsmul_le
        _ ≤ 2 * J * (κ / (2 * J)) := by gcongr
        _ = κ := by field_simp
    · have h1 : χ (l • g) - x = ((l * θ - r : ℝ) : UnitAddCircle) := by
        rw [map_nsmul, hχg, ← hr, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_sub]
      rw [h1]
      refine (norm_unitAddCircle_coe_le _).trans ((abs_le.mpr ⟨?_, ?_⟩).trans (hθ1.trans hJκ))
      · rw [div_lt_iff₀ hθ] at hl'
        linarith
      · rw [le_div_iff₀ hθ] at hl
        linarith

/-- For [an abelian group with no finite exponent](hyp:hexp), a homomorphism ρ into a torus,
finitely many indices, a finite set and [a positive tolerance](hyp:hκ), [there are homomorphisms
into the circle which are small on the finite set and whose values are together close to every
family of points at elements at which ρ is small](goal). -/
lemma exists_independent_of_unbounded (hexp : ¬ AddMonoid.ExponentExists G)
    (ρ : G →+ (R → UnitAddCircle)) (Q : Type*) [Fintype Q] (A : Finset G) {κ : ℝ} (hκ : 0 < κ) :
    ∃ χ : Q → (G →+ UnitAddCircle), (∀ q, ∀ a ∈ A, ‖χ q a‖ ≤ κ) ∧
      ∀ x : Q → UnitAddCircle, ∃ c, ‖ρ c‖ ≤ κ ∧ ∀ q, ‖χ q c - x q‖ ≤ κ := by
  obtain ⟨B, hB⟩ := exists_nat_gt (2 / κ)
  have hB0 : (0 : ℝ) < B := (by positivity : (0 : ℝ) < 2 / κ).trans hB
  have hB0' : 0 < B := by exact_mod_cast hB0
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB0'
  have hBκ : 1 / (B : ℝ) ≤ κ / 2 := by
    rw [div_le_iff₀ hB0]
    rw [div_lt_iff₀ hκ] at hB
    linarith
  let M := Fintype.card Q
  let i : Q ≃ Fin M := Fintype.equivFin Q
  let κ' : ℝ := κ / 2 / (B : ℝ) ^ M
  have hκ' : 0 < κ' := by positivity
  have hpow (q : Q) : (B : ℝ) ^ (i q : ℕ) * κ' ≤ κ / 2 := by
    calc (B : ℝ) ^ (i q : ℕ) * κ' ≤ (B : ℝ) ^ M * κ' := by
          gcongr
          exact (i q).isLt.le
      _ = κ / 2 := by
          simp only [κ']
          field_simp
  have hκκ' : κ' ≤ κ := by
    have h1 : κ' ≤ κ / 2 := div_le_self (by positivity) (one_le_pow₀ hB1)
    linarith
  obtain ⟨χ, hχA, hχ⟩ : ∃ χ : G →+ UnitAddCircle, (∀ a ∈ A, ‖χ a‖ ≤ κ') ∧
      ∀ x, ∃ c, ‖ρ c‖ ≤ κ' ∧ ‖χ c - x‖ ≤ κ' := by
    by_cases htor : ∀ g : G, IsOfFinAddOrder g
    · exact exists_dense_character_of_torsion htor hexp ρ A hκ'
    · push Not at htor
      obtain ⟨z, hz⟩ := htor
      exact exists_dense_character_of_not_torsion ρ A hz hκ'
  have hbound (q : Q) (y : UnitAddCircle) (hy : ‖y‖ ≤ κ') : ‖B ^ (i q : ℕ) • y‖ ≤ κ / 2 := by
    refine norm_nsmul_le.trans (le_trans ?_ (hpow q))
    push_cast
    gcongr
  refine ⟨fun q ↦ (nsmulAddMonoidHom (B ^ (i q : ℕ))).comp χ, fun q a ha ↦ ?_, fun x ↦ ?_⟩
  · have h1 := hbound q _ (hχA a ha)
    change ‖B ^ (i q : ℕ) • χ a‖ ≤ κ
    linarith
  · obtain ⟨y, hy⟩ := exists_powers_near hB0' M (x ∘ i.symm)
    obtain ⟨c, hρc, hc⟩ := hχ y
    refine ⟨c, hρc.trans hκκ', fun q ↦ ?_⟩
    have h1 := hy (i q)
    rw [Function.comp_apply, i.symm_apply_apply] at h1
    have h2 := hbound q _ hc
    change ‖B ^ (i q : ℕ) • χ c - x q‖ ≤ κ
    calc ‖B ^ (i q : ℕ) • χ c - x q‖ = ‖B ^ (i q : ℕ) • (χ c - y) + (B ^ (i q : ℕ) • y - x q)‖ := by
          rw [smul_sub, sub_add_sub_cancel]
      _ ≤ κ / 2 + 1 / B := (norm_add_le _ _).trans (add_le_add h2 h1)
      _ ≤ κ := by linarith

end Unbounded

section Bounded

variable {G : Type u} [AddCommGroup G]

/-- Let an abelian group have [a finite exponent](hyp:hexp) and
[satisfy the condition on multiplicities](hyp:hcond). For [a prime](hyp:hp) which
[divides the exponent](hyp:hdvd), [the multiples of the group elements by the quotient of the
exponent by the prime form an infinite set](goal). -/
lemma infinite_range_nsmul_of_exponentCondition (hexp : AddMonoid.ExponentExists G)
    (hcond : exponentCondition G) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ AddMonoid.exponent G) :
    Infinite (nsmulAddMonoidHom (α := G) (AddMonoid.exponent G / p)).range := by
  let e := AddMonoid.exponent G
  have he0 : e ≠ 0 := AddMonoid.exponent_ne_zero.mpr hexp
  obtain ⟨n, u, hu, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd he0 p hp.ne_one
  have hn : 1 ≤ n := by
    by_contra hn
    have h0 : n = 0 := by omega
    rw [h0, pow_zero, one_mul] at heq
    exact hu (heq ▸ hdvd)
  have hdiv : e / p = p ^ (n - 1) * u := by
    refine Nat.div_eq_of_eq_mul_left hp.pos ?_
    rw [heq, mul_right_comm, ← pow_succ, Nat.sub_add_cancel hn]
  have hcop : Nat.Coprime p u := (Nat.Prime.coprime_iff_not_dvd hp).mpr hu
  -- The layer of the largest power of the prime is not trivial.
  obtain ⟨x, hx⟩ : ∃ x : G, (e / p) • x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : e ∣ e / p := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero hcon
    have h2 := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hdvd) hp.pos) h1
    exact absurd h2 (not_le.mpr (Nat.div_lt_self (Nat.pos_of_ne_zero he0) hp.one_lt))
  let y := (e / p) • x
  have hpy : p • y = 0 := by
    rw [smul_smul, Nat.mul_div_cancel' hdvd]
    exact AddMonoid.exponent_nsmul_eq_zero x
  have hy : y ∈ torsionLayer G p n :=
    (torsionLayer_mem_iff p n y).mpr ⟨hpy, u • x, by rw [smul_smul, ← hdiv]⟩
  have hy' : y ∉ torsionLayer G p (n + 1) := by
    intro h
    obtain ⟨-, z, hz⟩ := (torsionLayer_mem_iff p (n + 1) y).mp h
    have h1 : u • y = 0 := by
      rw [← hz, smul_smul, Nat.add_sub_cancel, mul_comm, ← heq]
      exact AddMonoid.exponent_nsmul_eq_zero z
    have h2 : addOrderOf y ∣ Nat.gcd p u :=
      Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hpy) (addOrderOf_dvd_of_nsmul_eq_zero h1)
    rw [hcop, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h2
    exact hx h2
  have hpos : 0 < pruferMultiplicity G p n := by
    rw [pruferMultiplicity, if_pos ⟨hp, hn⟩]
    split_ifs with hfin
    · let S := (torsionLayer G p (n + 1)).comap (torsionLayer G p n).subtype
      have : Fact p.Prime := ⟨hp⟩
      have : Finite (torsionLayer G p n ⧸ S) := hfin
      let y' : torsionLayer G p n ⧸ S := QuotientAddGroup.mk ⟨y, hy⟩
      have hy0 : y' ≠ 0 := fun h ↦ hy' ((QuotientAddGroup.eq_zero_iff (N := S) _).mp h)
      have hord : addOrderOf y' = p := by
        refine addOrderOf_eq_prime ?_ hy0
        have h1 : p • (⟨y, hy⟩ : torsionLayer G p n) = 0 := Subtype.ext hpy
        exact (QuotientAddGroup.mk_nsmul _ _ p).symm.trans (congrArg _ h1)
      have h1 : p ≤ Nat.card (torsionLayer G p n ⧸ S) :=
        Nat.le_of_dvd Nat.card_pos (hord.symm.dvd.trans (addOrderOf_dvd_natCard y'))
      exact Nat.cast_pos.mpr (Nat.log_pos hp.one_lt h1)
    · exact ENat.top_pos
  obtain ⟨k, hnk, hk⟩ := hcond p hp n hn hpos
  have hinf : Infinite (torsionLayer G p k ⧸
      (torsionLayer G p (k + 1)).comap (torsionLayer G p k).subtype) := by
    rw [pruferMultiplicity] at hk
    split_ifs at hk with h1 h2
    · exact absurd hk (ENat.natCast_ne_top _)
    · exact not_finite_iff_infinite.mp h2
    · exact absurd hk (by simp)
  have hinf' : Infinite (torsionLayer G p k) :=
    Infinite.of_surjective (QuotientAddGroup.mk (s := (torsionLayer G p (k + 1)).comap
      (torsionLayer G p k).subtype)) QuotientAddGroup.mk_surjective
  -- The layer is contained in the range.
  have hle : torsionLayer G p k ≤ (nsmulAddMonoidHom (α := G) (e / p)).range := by
    intro w hw
    obtain ⟨hpw, z, hz⟩ := (torsionLayer_mem_iff p k w).mp hw
    obtain ⟨v, hv⟩ : ∃ v : ℕ, (v * u) • w = w := by
      obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop.symm hp.one_lt
      refine ⟨v, ?_⟩
      rw [mul_comm]
      conv_lhs => rw [← Nat.mod_add_div (u * v) p, hv, add_smul, one_smul, mul_smul,
        smul_comm, hpw, smul_zero, add_zero]
    refine ⟨(v * p ^ (k - n)) • z, ?_⟩
    change (e / p) • (v * p ^ (k - n)) • z = w
    rw [smul_smul, hdiv]
    have h1 : p ^ (n - 1) * u * (v * p ^ (k - n)) = v * u * p ^ (k - 1) := by
      have h2 : k - 1 = (n - 1) + (k - n) := by omega
      rw [h2, pow_add]
      ring
    rw [h1, mul_smul, hz, hv]
  exact Infinite.of_injective _ (AddSubgroup.inclusion_injective hle)

/-- Let an abelian group have [a finite exponent](hyp:hexp) and
[satisfy the condition on multiplicities](hyp:hcond). [Every subgroup of finite index contains an
element whose multiples lie in a given finite subgroup only for the multiples of the
exponent](goal). -/
lemma exists_independent_element (hexp : AddMonoid.ExponentExists G) (hcond : exponentCondition G)
    (H : AddSubgroup G) [H.FiniteIndex] (Δ : AddSubgroup G) [Finite Δ] :
    ∃ c ∈ H, ∀ k : ℤ, k • c ∈ Δ → (AddMonoid.exponent G : ℤ) ∣ k := by
  classical
  let e := AddMonoid.exponent G
  have he0 : e ≠ 0 := AddMonoid.exponent_ne_zero.mpr hexp
  let K (p : ℕ) : AddSubgroup G := Δ.comap (nsmulAddMonoidHom (e / p))
  obtain ⟨c, hcH, hc⟩ : ∃ c ∈ H, ∀ p ∈ e.primeFactors, c ∉ K p := by
    by_contra hcon
    push Not at hcon
    have := Fintype.ofFinite (G ⧸ H)
    have hcover : ⋃ i ∈ (univ : Finset (G ⧸ H)) ×ˢ e.primeFactors,
        i.1.out +ᵥ ((K i.2 : AddSubgroup G) : Set G) = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      let r : G := (QuotientAddGroup.mk x : G ⧸ H).out
      have hr : -r + x ∈ H :=
        QuotientAddGroup.eq.mp (Quotient.out_eq (QuotientAddGroup.mk x : G ⧸ H))
      obtain ⟨p, hp, hpK⟩ := hcon _ hr
      refine Set.mem_iUnion₂.mpr ⟨(QuotientAddGroup.mk x, p), by simp [hp], ?_⟩
      exact ⟨-r + x, hpK, add_neg_cancel_left r x⟩
    obtain ⟨⟨q, p⟩, hqp, hfin⟩ := AddSubgroup.exists_finiteIndex_of_leftCoset_cover hcover
    have hp := (Finset.mem_product.mp hqp).2
    have hinf := infinite_range_nsmul_of_exponentCondition hexp hcond
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    let L := (nsmulAddMonoidHom (α := G) (e / p)).range
    have h1 : Δ.relIndex L ≠ 0 := by
      rw [← AddSubgroup.index_comap]
      exact hfin.index_ne_zero
    have h2 : Finite (Δ.addSubgroupOf L) :=
      Finite.of_injective (fun x : Δ.addSubgroupOf L ↦ (⟨x.val.val, x.property⟩ : Δ))
        fun x y h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    have h3 : Nat.card L ≠ 0 := by
      rw [← AddSubgroup.card_mul_index (Δ.addSubgroupOf L)]
      exact mul_ne_zero Nat.card_pos.ne' h1
    exact h3 (Nat.card_eq_zero_of_infinite (α := L))
  refine ⟨c, hcH, fun k hk ↦ ?_⟩
  let d := Int.gcd k e
  have hec : (e : ℤ) • c = 0 := by
    rw [natCast_zsmul]
    exact AddMonoid.exponent_nsmul_eq_zero c
  have hd : (d : ℤ) • c ∈ Δ := by
    rw [Int.gcd_eq_gcd_ab, add_smul, mul_comm, mul_smul, mul_comm (e : ℤ), mul_smul, hec, smul_zero,
      add_zero]
    exact zsmul_mem hk _
  have hde : d ∣ e := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right k e)
  by_cases hd1 : d = e
  · have h1 : (d : ℤ) ∣ k := Int.gcd_dvd_left k e
    rwa [hd1] at h1
  · exfalso
    obtain ⟨m, hm⟩ := hde
    have hm1 : m ≠ 1 := fun h ↦ hd1 (by rw [hm, h, mul_one])
    obtain ⟨p, hp, l, hl⟩ := Nat.exists_prime_and_dvd hm1
    have hpe : p ∈ e.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, ⟨d * l, by rw [hm, hl]; ring⟩, he0⟩
    refine hc p hpe ?_
    have h1 : e / p = l * d := Nat.div_eq_of_eq_mul_left hp.pos (by rw [hm, hl]; ring)
    change (e / p) • c ∈ Δ
    rw [h1, mul_smul]
    rw [natCast_zsmul] at hd
    exact nsmul_mem hd l

/-- Let an abelian group have [a finite exponent](hyp:hexp) and
[satisfy the condition on multiplicities](hyp:hcond). For a subgroup of finite index and a finite
set, [there are n homomorphisms into the circle that vanish on the finite set and n elements of the
subgroup such that the q-th homomorphism is the inverse of the exponent at the q-th element and
zero at the others](goal). -/
lemma exists_dual_family (hexp : AddMonoid.ExponentExists G) (hcond : exponentCondition G) :
    ∀ (n : ℕ) (H : AddSubgroup G) (_ : H.FiniteIndex) (A : Finset G),
      ∃ (χ : Fin n → (G →+ UnitAddCircle)) (c : Fin n → G), (∀ q, c q ∈ H) ∧
        (∀ q, ∀ a ∈ A, χ q a = 0) ∧ ∀ q q', χ q (c q') =
          if q = q' then ((((1 : ℕ) : ℝ) / AddMonoid.exponent G : ℝ) : UnitAddCircle) else 0
  | 0, _, _, _ => ⟨fun q ↦ q.elim0, fun q ↦ q.elim0, fun q ↦ q.elim0, fun q ↦ q.elim0,
      fun q ↦ q.elim0⟩
  | n + 1, H, hH, A => by
    classical
    have he0 : 0 < AddMonoid.exponent G := Nat.pos_of_ne_zero (AddMonoid.exponent_ne_zero.mpr hexp)
    have hfin : Finite (AddSubgroup.closure (A : Set G)) :=
      finite_closure_of_torsion A.finite_toSet fun a _ ↦ hexp.isOfFinAddOrder
    obtain ⟨c₀, hc₀, hind⟩ := exists_independent_element hexp hcond H
      (AddSubgroup.closure (A : Set G))
    obtain ⟨χ₀, hχ₀, hχc₀⟩ := exists_hom_apply_eq_of_subgroup _ c₀
      ((((1 : ℕ) : ℝ) / AddMonoid.exponent G : ℝ) : UnitAddCircle)
      fun k hk ↦ zsmul_inv_eq_zero he0 (hind k hk) 1
    have hrange : Finite χ₀.range := by
      refine ((AddCircle.finite_torsion (1 : ℝ) he0).subset ?_).to_subtype
      rintro _ ⟨g, rfl⟩
      change _ • χ₀ g = 0
      rw [← map_nsmul, AddMonoid.exponent_nsmul_eq_zero, map_zero]
    obtain ⟨χ, c, hcH, hχA, hχc⟩ := exists_dual_family hexp hcond n (H ⊓ χ₀.ker) inferInstance
      (insert c₀ A)
    refine ⟨Fin.cons χ₀ χ, Fin.cons c₀ c, fun q ↦ ?_, fun q a ha ↦ ?_, fun q q' ↦ ?_⟩
    · induction q using Fin.cases with
      | zero => exact hc₀
      | succ q => exact (hcH q).1
    · induction q using Fin.cases with
      | zero => exact hχ₀ a (AddSubgroup.subset_closure ha)
      | succ q => exact hχA q a (Finset.mem_insert_of_mem ha)
    · induction q using Fin.cases with
      | zero =>
        induction q' using Fin.cases with
        | zero => simpa using hχc₀
        | succ q' =>
          rw [if_neg (Fin.succ_ne_zero q').symm]
          exact (hcH q').2
      | succ q =>
        induction q' using Fin.cases with
        | zero =>
          rw [if_neg (Fin.succ_ne_zero q)]
          exact hχA q c₀ (Finset.mem_insert_self _ _)
        | succ q' => simpa using hχc q q'

/-- Let an abelian group have [a finite exponent](hyp:hexp) and
[satisfy the condition on multiplicities](hyp:hcond). For a homomorphism ρ into a torus, finitely
many indices and a finite set, [there are homomorphisms into the circle which vanish on the finite
set and take together every family of values annihilated by the exponent at elements at which ρ
vanishes](goal). -/
lemma exists_independent_of_bounded (hexp : AddMonoid.ExponentExists G)
    (hcond : exponentCondition G) {R : Type*} [Finite R] (ρ : G →+ (R → UnitAddCircle)) (Q : Type*)
    [Fintype Q] (A : Finset G) :
    ∃ χ : Q → (G →+ UnitAddCircle), (∀ q, ∀ a ∈ A, χ q a = 0) ∧
      ∀ x : Q → UnitAddCircle, (∀ q, AddMonoid.exponent G • x q = 0) →
        ∃ c, ρ c = 0 ∧ ∀ q, χ q c = x q := by
  classical
  have he0 : 0 < AddMonoid.exponent G := Nat.pos_of_ne_zero (AddMonoid.exponent_ne_zero.mpr hexp)
  have hrange : Finite ρ.range := by
    refine ((Set.Finite.pi' fun _ : R ↦ AddCircle.finite_torsion (1 : ℝ) he0).subset ?_).to_subtype
    rintro _ ⟨g, rfl⟩ r
    change (AddMonoid.exponent G • ρ g) r = 0
    rw [← map_nsmul, AddMonoid.exponent_nsmul_eq_zero, map_zero, Pi.zero_apply]
  let i : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  obtain ⟨χ, c, hcρ, hχA, hχc⟩ :=
    exists_dual_family hexp hcond (Fintype.card Q) ρ.ker inferInstance A
  refine ⟨fun q ↦ χ (i q), fun q a ha ↦ hχA _ a ha, fun x hx ↦ ?_⟩
  have hk (q : Q) : ∃ m : ℕ,
      m • ((((1 : ℕ) : ℝ) / AddMonoid.exponent G : ℝ) : UnitAddCircle) = x q := by
    obtain ⟨m, -, hm⟩ := (AddCircle.nsmul_eq_zero_iff he0).mp (hx q)
    refine ⟨m, ?_⟩
    rw [← hm, ← AddCircle.coe_nsmul]
    congr 1
    simp [div_eq_mul_inv]
  choose m hm using hk
  refine ⟨∑ q, m q • c (i q), ?_, fun q ↦ ?_⟩
  · rw [map_sum]
    refine sum_eq_zero fun q _ ↦ ?_
    rw [map_nsmul, show ρ (c (i q)) = 0 from hcρ _, smul_zero]
  · rw [map_sum, sum_eq_single q]
    · rw [map_nsmul, hχc, if_pos rfl, hm]
    · intro q' _ hne
      rw [map_nsmul, hχc, if_neg fun h ↦ hne (i.injective h).symm, smul_zero]
    · exact fun h ↦ absurd (mem_univ q) h

end Bounded

section Combined

variable {G : Type u} [AddCommGroup G]

/-- Let an abelian group [have no finite exponent or satisfy the condition on
multiplicities](hyp:hG). For a homomorphism ρ into a torus, finitely many indices, a finite set and
[a positive tolerance](hyp:hκ), [there are homomorphisms into the circle that are small on the
finite set and whose values are together close to every family of coordinates of values of ρ at
elements at which ρ is small](goal). -/
theorem exists_independent_characters (hG : CriterionExponentAlternative G) {R : Type*} [Fintype R]
    (ρ : G →+ (R → UnitAddCircle)) (Q : Type*) [Fintype Q] (A : Finset G) {κ : ℝ} (hκ : 0 < κ) :
    ∃ χ : Q → (G →+ UnitAddCircle), (∀ q, ∀ a ∈ A, ‖χ q a‖ ≤ κ) ∧
      ∀ x : Q → UnitAddCircle, (∀ q, ∃ g r, ρ g r = x q) →
        ∃ c, ‖ρ c‖ ≤ κ ∧ ∀ q, ‖χ q c - x q‖ ≤ κ := by
  rcases hG with hexp | ⟨hexp, hcond⟩
  · obtain ⟨χ, h1, h2⟩ := exists_independent_of_unbounded hexp ρ Q A hκ
    exact ⟨χ, h1, fun x _ ↦ h2 x⟩
  · obtain ⟨χ, h1, h2⟩ := exists_independent_of_bounded hexp hcond ρ Q A
    refine ⟨χ, fun q a ha ↦ ?_, fun x hx ↦ ?_⟩
    · rw [h1 q a ha, norm_zero]
      exact hκ.le
    · obtain ⟨c, hc, hcx⟩ := h2 x fun q ↦ by
        obtain ⟨g, r, h⟩ := hx q
        rw [← h]
        change (AddMonoid.exponent G • ρ g) r = 0
        rw [← map_nsmul, AddMonoid.exponent_nsmul_eq_zero, map_zero, Pi.zero_apply]
      refine ⟨c, ?_, fun q ↦ ?_⟩
      · rw [hc, norm_zero]
        exact hκ.le
      · rw [hcx, sub_self, norm_zero]
        exact hκ.le

end Combined

end Papers.NiemiecUniversalGroups260925151v1
