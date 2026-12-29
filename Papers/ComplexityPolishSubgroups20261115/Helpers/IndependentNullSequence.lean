module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Pi.Interval
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Fast decreasing independent sequences in uncountable Abelian groups

In an uncountable complete separable normed Abelian group there are a prime number `p` and a
sequence `g` that converges to zero so fast that `∑ x i • g i` converges for all integers `x i` of
at most exponential growth, and vanishes only if all of them are divisible by `p`. If the elements
of order `p` form an uncountable group for some `p`, the sequence is chosen among them. Otherwise
every equation `c • a = h` with `c ≠ 0` has only countably many solutions, and `p` is arbitrary.
-/

public section

namespace Papers.ComplexityPolishSubgroups20261115.Hjorth2006

open Set Filter Topology TopologicalSpace

variable {A : Type*} [NormedAddCommGroup A]

/-- A sequence can be chosen term by term when the condition on a term depends only on the terms
before it. -/
theorem exists_seq_of_forall_exists {X : Type*} [Inhabited X] (Q : ℕ → (ℕ → X) → X → Prop)
    (hQ : ∀ n f, ∃ a, Q n f a)
    (hloc : ∀ n f f' a, (∀ m < n, f m = f' m) → Q n f a → Q n f' a) : ∃ g, ∀ n, Q n g (g n) := by
  choose c hc using hQ
  let F : ℕ → ℕ → X := fun n ↦ Nat.rec (fun _ ↦ default) (fun n f ↦ Function.update f n (c n f)) n
  have hF (n : ℕ) : F (n + 1) = Function.update (F n) n (c n (F n)) := rfl
  have h (n : ℕ) : ∀ m < n, F n m = c m (F m) := by
    induction n with
    | zero => exact fun m hm ↦ absurd hm (Nat.not_lt_zero m)
    | succ n ih =>
      intro m hm
      rw [hF]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · rw [Function.update_of_ne hm.ne, ih m hm]
      · rw [Function.update_self]
  exact ⟨fun n ↦ c n (F n), fun n ↦ hloc n _ _ _ (h n) (hc n (F n))⟩

/-- [A subgroup](hyp:B) of a separable group with [only countably many small elements](hyp:h)
[is countable](goal). -/
theorem countable_of_countable_ball [SecondCountableTopology A] (B : AddSubgroup A) {ε : ℝ}
    (hε : 0 < ε) (h : {a | a ∈ B ∧ ‖a‖ < ε}.Countable) : (B : Set A).Countable := by
  obtain ⟨D, hDc, hDB⟩ := exists_countable_dense B
  refine ((hDc.image Subtype.val).image2 h (· + ·)).mono fun b hb ↦ ?_
  obtain ⟨d, hdD, hd⟩ := hDB.exists_dist_lt (⟨b, hb⟩ : B) hε
  refine ⟨d, ⟨d, hdD, rfl⟩, b - d, ⟨B.sub_mem hb d.2, ?_⟩, add_sub_cancel _ _⟩
  rw [← dist_eq_norm]
  exact hd

theorem countable_setOf_zsmul_eq {A : Type*} [AddCommGroup A] {c : ℤ}
    (h : {a : A | c • a = 0}.Countable) (b : A) : {a : A | c • a = b}.Countable := by
  rcases {a : A | c • a = b}.eq_empty_or_nonempty with he | ⟨a₀, ha₀⟩
  · rw [he]
    exact countable_empty
  · refine (h.image (a₀ + ·)).mono fun a ha ↦ (mem_image _ _ _).mpr
      ⟨a - a₀, ?_, add_sub_cancel a₀ a⟩
    change c • (a - a₀) = 0
    rw [zsmul_sub, show c • a = b from ha, show c • a₀ = b from ha₀, sub_self]

/-- If the group of the elements of order `p` is countable [for every prime number](hyp:h), then
[so is the group of the elements killed by a given nonzero integer](goal). -/
theorem countable_torsion {A : Type*} [AddCommGroup A]
    (h : ∀ p : ℕ, p.Prime → {a : A | (p : ℤ) • a = 0}.Countable) {c : ℤ} (hc : c ≠ 0) :
    {a : A | c • a = 0}.Countable := by
  have key (n : ℕ) (hn : n ≠ 0) : {a : A | (n : ℤ) • a = 0}.Countable := by
    induction n using Nat.recOnMul with
    | zero => exact absurd rfl hn
    | one =>
      refine (countable_singleton (0 : A)).mono fun a ha ↦ ?_
      simpa using ha
    | prime p hp => exact h p hp
    | mul m n hm hn' =>
      have hm0 : m ≠ 0 := fun e ↦ hn (by simp [e])
      have hn0 : n ≠ 0 := fun e ↦ hn (by simp [e])
      have hU : {a : A | ((m * n : ℕ) : ℤ) • a = 0} ⊆
          ⋃ b ∈ {b : A | (m : ℤ) • b = 0}, {a : A | (n : ℤ) • a = b} := by
        intro a ha
        refine mem_biUnion (x := (n : ℤ) • a) ?_ rfl
        change (m : ℤ) • (n : ℤ) • a = 0
        rw [← mul_smul]
        exact_mod_cast ha
      exact ((hm hm0).biUnion fun b _ ↦ countable_setOf_zsmul_eq (hn' hn0) b).mono hU
  rcases Int.natAbs_eq c with e | e
  · rw [e]
    exact key _ (Int.natAbs_ne_zero.mpr hc)
  · refine (key _ (Int.natAbs_ne_zero.mpr hc)).mono fun a ha ↦ ?_
    change c • a = 0 at ha
    rw [e, neg_smul, neg_eq_zero] at ha
    exact ha

/-- In [an uncountable group](hyp:hA) there are a prime number and a subgroup with uncountably many
small elements such that [the equations that have to be avoided have only countably many solutions
in the subgroup](goal). -/
theorem exists_prime_subgroup [SecondCountableTopology A] (hA : ¬Countable A) :
    ∃ (p : ℕ) (B : AddSubgroup A), p.Prime ∧
      (∀ ε > 0, ¬{a | a ∈ B ∧ ‖a‖ < ε}.Countable) ∧
      ∀ (c : ℤ) (b : A), (¬(p : ℤ) ∣ c ∨ b ≠ 0) → {a | a ∈ B ∧ c • a = b}.Countable := by
  by_cases h : ∀ p : ℕ, p.Prime → {a : A | (p : ℤ) • a = 0}.Countable
  · refine ⟨2, ⊤, Nat.prime_two, fun ε hε hc ↦ hA ?_, fun c b hcb ↦ ?_⟩
    · exact countable_univ_iff.mp (by simpa using countable_of_countable_ball ⊤ hε hc)
    · by_cases hc : c = 0
      · subst hc
        refine countable_empty.mono fun a ha ↦ ?_
        rcases hcb with h2 | hb
        · exact h2 (dvd_zero _)
        · exact hb (by simpa using ha.2.symm)
      · exact (countable_setOf_zsmul_eq (countable_torsion h hc) b).mono fun a ha ↦ ha.2
  · push Not at h
    obtain ⟨p, hp, hB⟩ := h
    let B : AddSubgroup A := (zsmulAddGroupHom (p : ℤ)).ker
    have hBmem (a : A) : a ∈ B ↔ (p : ℤ) • a = 0 := Iff.rfl
    refine ⟨p, B, hp, fun ε hε hc ↦ hB (countable_of_countable_ball B hε hc), fun c b hcb ↦ ?_⟩
    by_cases hpc : (p : ℤ) ∣ c
    · obtain ⟨k, rfl⟩ := hpc
      refine countable_empty.mono fun a ha ↦ ?_
      refine hcb.resolve_left (not_not.mpr (dvd_mul_right _ _)) ?_
      rw [← ha.2, mul_comm, mul_smul, (hBmem a).mp ha.1, smul_zero]
    · refine Set.Subsingleton.countable fun a ha a' ha' ↦ ?_
      obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpc
      have h1 : (p : ℤ) • (a - a') = 0 := (hBmem _).mp (B.sub_mem ha.1 ha'.1)
      have h2 : c • (a - a') = 0 := by rw [zsmul_sub, ha.2, ha'.2, sub_self]
      rw [← sub_eq_zero, ← one_smul ℤ (a - a'), ← huv, add_smul, mul_smul, mul_smul, h1, h2,
        smul_zero, smul_zero, add_zero]

/-- No combination of the first terms with integer coefficients that are not all divisible by `p`
is zero. -/
@[expose] def IndependentMod (p : ℕ) (n : ℕ) (f : ℕ → A) : Prop :=
  ∀ x : Fin n → ℤ, (∃ i, ¬(p : ℤ) ∣ x i) → ∑ i, x i • f i ≠ 0

/-- In [an uncountable complete separable normed Abelian group](hyp:hA) there are a prime number
and a sequence with [very small terms](goal.2.1) that are [independent modulo the prime
number](goal.2.2.1), each term being small compared with the combinations of the terms before
it. -/
theorem exists_independent_seq [SecondCountableTopology A] (hA : ¬Countable A) :
    ∃ (p : ℕ) (g : ℕ → A), p.Prime ∧ (∀ n, ‖g n‖ ≤ (1 / 4) ^ n) ∧ (∀ n, IndependentMod p n g) ∧
      ∀ n, ∀ j ≤ n, ∀ x : Fin j → ℤ, (∀ i, |x i| ≤ j * 2 ^ j) → ∑ i, x i • g i ≠ 0 →
        n * 2 ^ n * ‖g n‖ ≤ (1 / 2) ^ (n + 1) * ‖∑ i, x i • g i‖ := by
  obtain ⟨p, B, hp, hBall, hEq⟩ := exists_prime_subgroup hA
  let small (n : ℕ) (f : ℕ → A) (a : A) : Prop := ∀ j ≤ n, ∀ x : Fin j → ℤ,
    (∀ i, |x i| ≤ j * 2 ^ j) → ∑ i, x i • f i ≠ 0 →
      n * 2 ^ n * ‖a‖ ≤ (1 / 2) ^ (n + 1) * ‖∑ i, x i • f i‖
  have hsmall (n : ℕ) (f : ℕ → A) : ∃ ε > 0, ∀ a, ‖a‖ < ε → small n f a := by
    -- finitely many combinations are to be considered
    have hfin (j : ℕ) : {t : ℝ | ∃ x : Fin j → ℤ, (∀ i, |x i| ≤ j * 2 ^ j) ∧
        ∑ i, x i • f i ≠ 0 ∧ t = ‖∑ i, x i • f i‖}.Finite := by
      refine ((Set.finite_Icc (fun _ : Fin j ↦ -((j : ℤ) * 2 ^ j)) fun _ ↦ (j : ℤ) * 2 ^ j).image
        fun x ↦ ‖∑ i : Fin j, x i • f i‖).subset ?_
      rintro _ ⟨x, hx, -, rfl⟩
      exact ⟨x, ⟨fun i ↦ (abs_le.mp (hx i)).1, fun i ↦ (abs_le.mp (hx i)).2⟩, rfl⟩
    have hfin' := (Set.finite_Iic n).biUnion fun j _ ↦ hfin j
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ j ≤ n, ∀ x : Fin j → ℤ, (∀ i, |x i| ≤ j * 2 ^ j) →
        ∑ i, x i • f i ≠ 0 → δ ≤ ‖∑ i, x i • f i‖ := by
      rcases (hfin'.toFinset).eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun j hj x hx h0 ↦ ?_⟩
        have : ‖∑ i, x i • f i‖ ∈ hfin'.toFinset := by
          simp only [Finite.mem_toFinset, mem_iUnion]
          exact ⟨j, hj, x, hx, h0, rfl⟩
        rw [he] at this
        exact absurd this (Finset.notMem_empty _)
      · refine ⟨hfin'.toFinset.min' hne, ?_, fun j hj x hx h0 ↦ Finset.min'_le _ _ ?_⟩
        · have := hfin'.toFinset.min'_mem hne
          simp only [Finite.mem_toFinset, mem_iUnion] at this
          obtain ⟨j, -, x, -, h0, ht⟩ := this
          rw [ht]
          exact norm_pos_iff.mpr h0
        · simp only [Finite.mem_toFinset, mem_iUnion]
          exact ⟨j, hj, x, hx, h0, rfl⟩
    refine ⟨(1 / 2) ^ (n + 1) * δ / (n * 2 ^ n + 1), by positivity, fun a ha j hj x hx h0 ↦ ?_⟩
    rw [lt_div_iff₀ (by positivity)] at ha
    calc n * 2 ^ n * ‖a‖ ≤ ‖a‖ * (n * 2 ^ n + 1) := by nlinarith [norm_nonneg a]
      _ ≤ (1 / 2) ^ (n + 1) * δ := ha.le
      _ ≤ _ := by gcongr; exact hδ' j hj x hx h0
  let Q (n : ℕ) (f : ℕ → A) (a : A) : Prop := IndependentMod p n f →
    ‖a‖ ≤ (1 / 4) ^ n ∧ IndependentMod p (n + 1) (Function.update f n a) ∧ small n f a
  have hsum (n : ℕ) (f f' : ℕ → A) (hff : ∀ m < n, f m = f' m) (x : Fin n → ℤ) :
      ∑ i, x i • f i = ∑ i, x i • f' i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hff i i.2]
  have hInd (n : ℕ) (f f' : ℕ → A) (hff : ∀ m < n, f m = f' m) (h : IndependentMod p n f) :
      IndependentMod p n f' := fun x hx ↦ hsum n f f' hff x ▸ h x hx
  have : Inhabited A := ⟨0⟩
  have hex (n : ℕ) (f : ℕ → A) : ∃ a, Q n f a := by
    by_cases hI : IndependentMod p n f
    swap
    · exact ⟨0, fun h ↦ absurd h hI⟩
    obtain ⟨ε, hε, hs⟩ := hsmall n f
    -- the equations to be avoided
    let bad : Set A := ⋃ (q : (Fin n → ℤ) × ℤ) (_ : ¬(p : ℤ) ∣ q.2 ∨ -∑ i, q.1 i • f i ≠ 0),
      {a | a ∈ B ∧ q.2 • a = -∑ i, q.1 i • f i}
    have hbad : bad.Countable :=
      countable_iUnion fun q ↦ countable_iUnion fun hq ↦ hEq q.2 _ hq
    obtain ⟨a, ⟨haB, ha⟩, hab⟩ : ({a | a ∈ B ∧ ‖a‖ < min ε ((1 / 4) ^ n)} \ bad).Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at he
      exact hBall _ (lt_min hε (by positivity)) (hbad.mono he)
    refine ⟨a, fun _ ↦ ⟨(ha.trans_le (min_le_right _ _)).le, fun x hx h0 ↦ hab ?_,
      hs a (ha.trans_le (min_le_left _ _))⟩⟩
    rw [Fin.sum_univ_castSucc] at h0
    simp only [Fin.val_castSucc, Fin.val_last, Function.update_self] at h0
    have h1 : ∑ i : Fin n, x i.castSucc • Function.update f n a i =
        ∑ i : Fin n, x i.castSucc • f i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Function.update_of_ne i.2.ne]
    rw [h1] at h0
    refine mem_iUnion₂.mpr ⟨(fun i ↦ x i.castSucc, x (Fin.last n)), ?_, haB, ?_⟩
    · by_cases hl : (p : ℤ) ∣ x (Fin.last n)
      · right
        refine neg_ne_zero.mpr (hI _ ?_)
        obtain ⟨i, hi⟩ := hx
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        exacts [⟨j, hi⟩, absurd hl hi]
      · exact Or.inl hl
    · exact eq_neg_of_add_eq_zero_right h0
  have hloc (n : ℕ) (f f' : ℕ → A) (a : A) (hff : ∀ m < n, f m = f' m) (hQ : Q n f a) :
      Q n f' a := by
    intro h
    obtain ⟨h1, h2, h3⟩ := hQ (hInd n f' f (fun m hm ↦ (hff m hm).symm) h)
    refine ⟨h1, hInd _ _ _ (fun m hm ↦ ?_) h2, fun j hj x hx h0 ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · rw [Function.update_of_ne hm.ne, Function.update_of_ne hm.ne, hff m hm]
      · rw [Function.update_self, Function.update_self]
    · have := hsum j f f' (fun m hm ↦ hff m (hm.trans_le hj)) x
      rw [← this] at h0 ⊢
      exact h3 j hj x hx h0
  obtain ⟨g, hg⟩ := exists_seq_of_forall_exists Q hex hloc
  have hI (n : ℕ) : IndependentMod p n g := by
    induction n with
    | zero => exact fun x ⟨i, _⟩ ↦ i.elim0
    | succ n ih => simpa using (hg n ih).2.1
  exact ⟨p, g, hp, fun n ↦ (hg n (hI n)).1, hI, fun n ↦ (hg n (hI n)).2.2⟩

/-- In [an uncountable complete separable normed Abelian group](hyp:hA) there are a prime number
`p` and a sequence `g` such that [the combinations of the terms of the sequence with integer
coefficients of at most exponential growth converge, and vanish only if all coefficients are
divisible by `p`](goal). -/
theorem exists_fast_seq [CompleteSpace A] [SecondCountableTopology A] (hA : ¬Countable A) :
    ∃ (p : ℕ) (g : ℕ → A), p.Prime ∧ (∀ n, ‖g n‖ ≤ (1 / 4) ^ n) ∧
      ∀ (x : ℕ → ℤ) (C : ℝ), (∀ i, |(x i : ℝ)| ≤ C * 2 ^ i) →
        (∀ i, ‖x i • g i‖ ≤ C * (1 / 2) ^ i) ∧ (∑' i, x i • g i = 0 → ∀ i, (p : ℤ) ∣ x i) := by
  obtain ⟨p, g, hp, hg, hI, hs⟩ := exists_independent_seq hA
  refine ⟨p, g, hp, hg, fun x C hx ↦ ?_⟩
  have hterm (i : ℕ) : ‖x i • g i‖ ≤ |(x i : ℝ)| * ‖g i‖ := by
    simpa [← Int.norm_eq_abs] using norm_zsmul_le (x i) (g i)
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hx 0)
  have hbound (i : ℕ) : ‖x i • g i‖ ≤ C * (1 / 2) ^ i := by
    calc ‖x i • g i‖ ≤ C * 2 ^ i * (1 / 4) ^ i :=
          (hterm i).trans (mul_le_mul (hx i) (hg i) (norm_nonneg _) (by positivity))
      _ = C * (1 / 2) ^ i := by rw [mul_assoc, ← mul_pow]; norm_num
  refine ⟨hbound, fun h0 ↦ ?_⟩
  by_contra! hcon
  obtain ⟨i₀, hi₀⟩ := hcon
  obtain ⟨j, hj⟩ := exists_nat_ge (max C (i₀ + 1))
  have hjC : C ≤ j := (le_max_left _ _).trans hj
  have hji : i₀ + 1 ≤ j := by exact_mod_cast (le_max_right _ _).trans hj
  set S : A := ∑ i : Fin j, x i • g i with hS
  have hS0 : S ≠ 0 := hI j (fun i ↦ x i) ⟨⟨i₀, hji⟩, hi₀⟩
  have hbox (i : Fin j) : |x i| ≤ j * 2 ^ j := by
    have h1 : |(x i : ℝ)| ≤ j * 2 ^ j := (hx i).trans
      (mul_le_mul hjC (pow_le_pow_right₀ one_le_two i.2.le) (by positivity) (by positivity))
    exact_mod_cast h1
  have hSum : Summable fun i ↦ x i • g i :=
    .of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C) hbound
  have htail (i : ℕ) : ‖x (i + j) • g (i + j)‖ ≤ ‖S‖ / 4 * (1 / 2) ^ i := by
    calc ‖x (i + j) • g (i + j)‖ ≤ |(x (i + j) : ℝ)| * ‖g (i + j)‖ := hterm _
      _ ≤ ((i + j : ℕ) * 2 ^ (i + j)) * ‖g (i + j)‖ := by
          refine mul_le_mul_of_nonneg_right ((hx _).trans ?_) (norm_nonneg _)
          refine mul_le_mul_of_nonneg_right (hjC.trans ?_) (by positivity)
          exact_mod_cast Nat.le_add_left j i
      _ ≤ (1 / 2) ^ (i + j + 1) * ‖S‖ :=
          hs (i + j) j (Nat.le_add_left j i) (fun i ↦ x i) hbox hS0
      _ ≤ (1 / 2) ^ (i + 2) * ‖S‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = ‖S‖ / 4 * (1 / 2) ^ i := by ring
  have hT : ‖∑' i, x (i + j) • g (i + j)‖ ≤ ‖S‖ / 2 := by
    have := tsum_of_norm_bounded ((hasSum_geometric_two).mul_left (‖S‖ / 4)) htail
    linarith
  rw [← hSum.sum_add_tsum_nat_add j, Finset.sum_range, ← hS] at h0
  rw [eq_neg_of_add_eq_zero_right h0, norm_neg] at hT
  linarith [norm_pos_iff.mpr hS0]

end Papers.ComplexityPolishSubgroups20261115.Hjorth2006
