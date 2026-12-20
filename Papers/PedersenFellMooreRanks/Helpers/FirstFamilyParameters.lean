module
public import Papers.PedersenFellMooreRanks.Helpers.Semidirect
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.NumberTheory.PrimesCongruentOne
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Fixed first-family parameters and periodic functionals
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open scoped BigOperators

namespace Assumptions
-- @node: ass:first-family-parameters
/-- For [natural numbers m](hyp:m) and [k](hyp:k), the [first-family parameter condition](goal)
requires [m to be positive](step:1) and [m to be strictly less than k](step:2). -/
def first_family_parameters (m k : ℕ) : Prop :=
  0 < m ∧ m < k -- @realizes k(natural dimension parameter strictly greater than positive m)
end Assumptions

/-- If [the natural number k is positive](hyp:k,hk), [there are a prime p congruent to one
modulo k and an invertible residue modulo p of multiplicative order exactly k](goal). -/
lemma familyPrimeRoot_exists (k : ℕ) (hk : 0 < k) :
    ∃ p : ℕ, ∃ r : (ZMod p)ˣ, p.Prime ∧ Nat.ModEq k p 1 ∧ orderOf r = k := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hprimes : Set.Nonempty {p : ℕ | Nat.Prime p ∧ p ≡ 1 [MOD k]} :=
    (Nat.infinite_setOfPred_prime_modEq_one hk0).nonempty
  rcases hprimes with ⟨p, hp, hpk⟩
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hcyclic : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have horderG : orderOf g = p - 1 := by
    calc
      orderOf g = Nat.card (ZMod p)ˣ := hg
      _ = Fintype.card (ZMod p)ˣ := Nat.card_eq_fintype_card
      _ = p - 1 := ZMod.card_units p
  have hdiv : k ∣ p - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_of_lt hp.one_lt)).mp hpk.symm
  have hdivOrder : k ∣ orderOf g := by simpa [horderG] using hdiv
  refine ⟨p, g ^ ((p - 1) / k), hp, hpk, ?_⟩
  rw [← horderG]
  exact orderOf_pow_orderOf_div (Nat.ne_of_gt (orderOf_pos g)) hdivOrder

/-- Given [natural dimensions m and k](hyp:m,k) with [0 < m < k](hyp:_h),
[a prime p](hyp:p,hp) [congruent to one modulo k](hyp:hpk), and [an invertible residue r
modulo p](hyp:r) [of order k](hyp:hr), the [prime-and-root package](goal) records p and r
together with these three properties. -/
def firstFamilyPrimeRootParameters (m k : ℕ) (_h : Assumptions.first_family_parameters m k)
    (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1) -- @realizes p(prime p ≡ 1 mod k)
    (r : (ZMod p)ˣ) (hr : orderOf r = k) : -- @realizes r(arbitrary root of order k)
    Σ q : ℕ, {s : (ZMod q)ˣ // q.Prime ∧ Nat.ModEq k q 1 ∧ orderOf s = k} :=
  ⟨p, ⟨r, hp, hpk, hr⟩⟩

-- @env: S5
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), and [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), the [first-family prime](goal) is p. -/
noncomputable def firstFamilyPrime : ℕ :=
  (firstFamilyPrimeRootParameters m k h p hp hpk r hr).1
-- @realizes p(scope)
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), and [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), the [first-family root](goal) is r. -/
noncomputable def firstFamilyRoot : (ZMod (firstFamilyPrime m k h p hp hpk r hr))ˣ :=
  -- @realizes r(fixed root of exact order k)
  (firstFamilyPrimeRootParameters m k h p hp hpk r hr).2.1
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), and [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), this [certificate that the first-family prime is prime](goal)
records the primality of p. -/
instance firstFamilyPrimeFact : Fact (firstFamilyPrime m k h p hp hpk r hr).Prime :=
  ⟨(firstFamilyPrimeRootParameters m k h p hp hpk r hr).2.2.1⟩

/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), and [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), the [first-family vector group](goal) consists of m-coordinate
vectors over the field of residues modulo p. -/
abbrev FirstFamilyVectorGroup := Fin m → ZMod (firstFamilyPrime m k h p hp hpk r hr)
-- @realizes N(scope)

/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), and [an integer index j](hyp:j), the [linear functional v at j](goal)
sums coordinates numbered 1 through m with respective weights r raised to j times that number. -/
noncomputable def firstFamilyV (j : ℤ) :
    Module.Dual (ZMod (firstFamilyPrime m k h p hp hpk r hr)) (FirstFamilyVectorGroup m k h p hp
      hpk r hr) :=
  ∑ i : Fin m, ((firstFamilyRoot m k h p hp hpk r hr ^ ((i.1 + 1 : ℕ) * j : ℤ) :
    (ZMod (firstFamilyPrime m k h p hp hpk r hr))ˣ) : ZMod (firstFamilyPrime m k h p hp hpk r hr))
      • LinearMap.proj i
  -- @realizes v_j(integer-indexed finite-field linear functional)

/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), and [an integer index j](hyp:j), the [linear functional lambda at j](goal)
is v at j minus v at j + 1. -/
noncomputable def firstFamilyLambda (j : ℤ) :=
  firstFamilyV m k h p hp hpk r hr j - firstFamilyV m k h p hp hpk r hr (j + 1)
  -- @realizes \lambda_j(scope)

/-- With 0 < m < k, p prime, p congruent to one modulo k,
and r of multiplicative order k, [the functional v at j + k equals v at j](goal)
for every integer j. -/
lemma firstFamilyV_periodic (j : ℤ) :
    firstFamilyV m k h p hp hpk r hr (j + k) = firstFamilyV m k h p hp hpk r hr j := by
  have hrootpow (n : ℕ) :
      (firstFamilyRoot m k h p hp hpk r hr) ^ ((n : ℤ) * (k : ℤ)) = 1 := by
    apply orderOf_dvd_iff_zpow_eq_one.mp
    change (orderOf r : ℤ) ∣ (n : ℤ) * (k : ℤ)
    rw [hr]
    exact ⟨n, by ring⟩
  have hunitcoeff (i : Fin m) :
      (firstFamilyRoot m k h p hp hpk r hr) ^
          (((i.1 + 1 : ℕ) * (j + k) : ℤ)) =
        (firstFamilyRoot m k h p hp hpk r hr) ^ (((i.1 + 1 : ℕ) * j : ℤ)) := by
    have harg : ((i.1 + 1 : ℕ) * (j + k) : ℤ) =
        ((i.1 + 1 : ℕ) * j : ℤ) + ((i.1 + 1 : ℕ) * k : ℤ) := by
      push_cast
      ring
    rw [harg, zpow_add, hrootpow, mul_one]
  have hcoeff (i : Fin m) :
      ((firstFamilyRoot m k h p hp hpk r hr ^ ((i.1 + 1 : ℕ) * (j + k) : ℤ) :
        (ZMod (firstFamilyPrime m k h p hp hpk r hr))ˣ) :
        ZMod (firstFamilyPrime m k h p hp hpk r hr)) =
      ((firstFamilyRoot m k h p hp hpk r hr ^ ((i.1 + 1 : ℕ) * j : ℤ) :
        (ZMod (firstFamilyPrime m k h p hp hpk r hr))ˣ) :
        ZMod (firstFamilyPrime m k h p hp hpk r hr)) := by
    exact congrArg (fun z : (ZMod (firstFamilyPrime m k h p hp hpk r hr))ˣ =>
      (z : ZMod (firstFamilyPrime m k h p hp hpk r hr))) (hunitcoeff i)
  unfold firstFamilyV
  apply Finset.sum_congr rfl
  intro i hi
  rw [hcoeff i]
/-- With 0 < m < k, p prime, p congruent to one modulo k,
and r of multiplicative order k, [the functional lambda at j + k equals lambda
at j](goal) for every integer j. -/
lemma firstFamilyLambda_periodic (j : ℤ) :
    firstFamilyLambda m k h p hp hpk r hr (j + k) = firstFamilyLambda m k h p hp hpk r hr j := by
  unfold firstFamilyLambda
  have hshift : j + (k : ℤ) + 1 = (j + 1) + k := by ring
  rw [firstFamilyV_periodic m k h p hp hpk r hr j, hshift,
    firstFamilyV_periodic m k h p hp hpk r hr (j + 1)]

/-- With 0 < m < k, p prime, p congruent to one modulo k,
and r of multiplicative order k, [the cyclic group of order k squared acts by
automorphisms on the vector group, with an element represented by s multiplying coordinate
number i by r raised to i times s](goal), where coordinates are numbered 1 through m and
s is the least nonnegative representative. -/
lemma firstFamilyCyclicAction_exists :
    ∃ φ : Multiplicative (ZMod (k ^ 2)) →* MulAut (Multiplicative (FirstFamilyVectorGroup m k h p
      hp hpk r hr)),
      ∀ s n i, (φ s n).toAdd i =
        (firstFamilyRoot m k h p hp hpk r hr : ZMod (firstFamilyPrime m k h p hp hpk r hr)) ^
          ((i.1 + 1) * s.toAdd.val) *
          n.toAdd i := by
  let P := firstFamilyPrime m k h p hp hpk r hr

  let N := FirstFamilyVectorGroup m k h p hp hpk r hr
  have hk : 0 < k := Nat.lt_trans h.1 h.2
  letI : NeZero (k ^ 2) := ⟨Nat.ne_of_gt (pow_pos hk 2)⟩
  have hrootOrder : orderOf (firstFamilyRoot m k h p hp hpk r hr) = k := by
    change orderOf r = k
    exact hr
  have hroot : (firstFamilyRoot m k h p hp hpk r hr) ^ k = 1 := by
    have hdvd : orderOf (firstFamilyRoot m k h p hp hpk r hr) ∣ k := by
      simp [hrootOrder]
    exact (orderOf_dvd_iff_pow_eq_one).mp hdvd
  let β : MulAut (Multiplicative N) :=
    (AddEquiv.piCongrRight fun i =>
      (LinearEquiv.smulOfUnit (R := ZMod P) (M := ZMod P)
        (firstFamilyRoot m k h p hp hpk r hr ^ (i.1 + 1))).toAddEquiv).toMultiplicative
  have hβ (x : N) (i : Fin m) :
      (β (Multiplicative.ofAdd x)).toAdd i =
        (firstFamilyRoot m k h p hp hpk r hr ^ (i.1 + 1) : ZMod P) * x i := by
    simp [β, LinearEquiv.smulOfUnit, Units.smul_def]
  have hβpow : ∀ (q : ℕ) (x : N) (i : Fin m),
      ((β ^ q) (Multiplicative.ofAdd x)).toAdd i =
        (firstFamilyRoot m k h p hp hpk r hr ^ ((i.1 + 1) * q) : ZMod P) * x i := by
    intro q
    induction q with
    | zero =>
        intro x i
        simp
    | succ q ih =>
        intro x i
        rw [pow_succ]
        change ((β ^ q) (Multiplicative.ofAdd ((β (Multiplicative.ofAdd x)).toAdd))).toAdd i = _
        rw [ih ((β (Multiplicative.ofAdd x)).toAdd) i]
        rw [hβ x i]
        calc
          _ = (firstFamilyRoot m k h p hp hpk r hr ^
              ((i.1 + 1) * q + (i.1 + 1)) : ZMod P) * x i := by
                rw [← mul_assoc, ← pow_add]
          _ = (firstFamilyRoot m k h p hp hpk r hr ^
              ((i.1 + 1) * (q + 1)) : ZMod P) * x i := by
                congr 1

  have hβk : β ^ k = 1 := by
    ext x i
    have hscale :
        (firstFamilyRoot m k h p hp hpk r hr ^ ((i.1 + 1) * k) : ZMod P) = 1 := by
      have hdvd :
          orderOf (firstFamilyRoot m k h p hp hpk r hr) ∣ (i.1 + 1) * k := by
        rw [hrootOrder]
        exact ⟨i.1 + 1, Nat.mul_comm _ _⟩
      exact congrArg (fun z : (ZMod P)ˣ => (z : ZMod P))
        ((orderOf_dvd_iff_pow_eq_one).mp hdvd)
    simpa [hscale] using hβpow k x.toAdd i
  have hβq : β ^ (k ^ 2) = 1 := by
    calc
      β ^ (k ^ 2) = β ^ (k * k) := by rw [pow_two]
      _ = (β ^ k) ^ k := by rw [pow_mul]
      _ = 1 := by rw [hβk]; simp
  let f : ℤ →+ Additive (MulAut (Multiplicative N)) := {
    toFun := fun z => Additive.ofMul (β ^ z)
    map_zero' := by simp
    map_add' := by
      intro z w
      change β ^ (z + w) = β ^ z * β ^ w
      rw [zpow_add]
  }
  have hf : f (k ^ 2) = 0 := by
    change Additive.ofMul (β ^ ((k ^ 2 : ℕ) : ℤ)) = 0
    rw [zpow_natCast, hβq]
    rfl
  let ψ : ZMod (k ^ 2) →+ Additive (MulAut (Multiplicative N)) :=
    ZMod.lift (k ^ 2) ⟨f, hf⟩
  let a : Multiplicative (ZMod (k ^ 2)) →* MulAut (Multiplicative N) :=
    AddMonoidHom.toMultiplicativeLeft ψ
  have hψ (s : Multiplicative (ZMod (k ^ 2))) :
      ψ s.toAdd = Additive.ofMul (β ^ s.toAdd.val) := by
    have hs : s.toAdd = ((s.toAdd.val : ℤ) : ZMod (k ^ 2)) := by
      rw [Int.cast_natCast]
      exact (ZMod.natCast_zmod_val s.toAdd).symm
    rw [hs]
    change (ZMod.lift (k ^ 2) ⟨f, hf⟩)
      ((s.toAdd.val : ℤ) : ZMod (k ^ 2)) = _
    rw [ZMod.lift_coe]
    change Additive.ofMul (β ^ ((s.toAdd.val : ℕ) : ℤ)) =
      Additive.ofMul (β ^ ((((s.toAdd.val : ℕ) : ℤ) : ZMod (k ^ 2)).val))
    rw [zpow_natCast]
    simp
  refine ⟨a, ?_⟩
  intro s n i
  change ((ψ s.toAdd).toMul (Multiplicative.ofAdd n)).toAdd i = _
  rw [hψ s]
  change ((β ^ s.toAdd.val) (Multiplicative.ofAdd n)).toAdd i = _
  exact hβpow s.toAdd.val n i
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), and [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), the [chosen cyclic action](goal) makes a cyclic element represented
by s multiply coordinate number i by r raised to i times s, numbering coordinates from one. -/
noncomputable def firstFamilyCyclicAction := Classical.choose (firstFamilyCyclicAction_exists m k
  h p hp hpk r hr)

/-- With 0 < m < k, p prime, p congruent to one modulo k,
and r of multiplicative order k, [evaluating v at index j on the image of a vector
under a cyclic element s equals evaluating v on the original vector at j plus the least
nonnegative representative of s](goal). -/
lemma firstFamilyV_cyclicAction_shift (j : ℤ) (s : Multiplicative (ZMod (k ^ 2)))
    (n : FirstFamilyVectorGroup m k h p hp hpk r hr) :
    firstFamilyV m k h p hp hpk r hr j
      ((firstFamilyCyclicAction m k h p hp hpk r hr s (Multiplicative.ofAdd n)).toAdd) =
    firstFamilyV m k h p hp hpk r hr (j + (s.toAdd.val : ℤ)) n := by
  classical
  have hspec := Classical.choose_spec (firstFamilyCyclicAction_exists m k h p hp hpk r hr)
  have hcoeff (i : Fin m) :
      (firstFamilyRoot m k h p hp hpk r hr ^
        ((i.1 + 1 : ℕ) * (j + (s.toAdd.val : ℤ)) : ℤ) :
          (ZMod (firstFamilyPrime m k h p hp hpk r hr))ˣ) =
        (firstFamilyRoot m k h p hp hpk r hr ^
          ((i.1 + 1 : ℕ) * j : ℤ) :
            (ZMod (firstFamilyPrime m k h p hp hpk r hr))ˣ) *
          (firstFamilyRoot m k h p hp hpk r hr ^ ((i.1 + 1) * s.toAdd.val) :
            (ZMod (firstFamilyPrime m k h p hp hpk r hr))ˣ) := by
    have hexp : ((i.1 + 1 : ℕ) * (j + (s.toAdd.val : ℤ)) : ℤ) =
        ((i.1 + 1 : ℕ) * j : ℤ) + ((i.1 + 1 : ℕ) * s.toAdd.val : ℤ) := by
      push_cast
      ring
    rw [hexp, zpow_add]
    congr 1
  have hcoeffZ (i : Fin m) :
      (((firstFamilyRoot m k h p hp hpk r hr ^
        ((i.1 + 1 : ℕ) * (j + (s.toAdd.val : ℤ)) : ℤ) :
          (ZMod (firstFamilyPrime m k h p hp hpk r hr))ˣ)) :
          ZMod (firstFamilyPrime m k h p hp hpk r hr)) =
        (((firstFamilyRoot m k h p hp hpk r hr ^ ((i.1 + 1 : ℕ) * j : ℤ) :
          (ZMod (firstFamilyPrime m k h p hp hpk r hr))ˣ) :
            ZMod (firstFamilyPrime m k h p hp hpk r hr))) *
          ((firstFamilyRoot m k h p hp hpk r hr ^ ((i.1 + 1) * s.toAdd.val) :
            (ZMod (firstFamilyPrime m k h p hp hpk r hr))ˣ) :
              ZMod (firstFamilyPrime m k h p hp hpk r hr)) := by
    simpa [Units.val_mul, Units.val_zpow_eq_zpow_val] using
      congrArg (fun z : (ZMod (firstFamilyPrime m k h p hp hpk r hr))ˣ =>
        (z : ZMod (firstFamilyPrime m k h p hp hpk r hr))) (hcoeff i)
  unfold firstFamilyV
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hspec' :
      (firstFamilyCyclicAction m k h p hp hpk r hr s (Multiplicative.ofAdd n)).toAdd i =
        (firstFamilyRoot m k h p hp hpk r hr :
          ZMod (firstFamilyPrime m k h p hp hpk r hr)) ^ ((i.1 + 1) * s.toAdd.val) * n i := by
    simpa [firstFamilyCyclicAction] using hspec s (Multiplicative.ofAdd n) i
  rw [hspec', hcoeffZ i]
  simp [mul_comm, mul_left_comm]

/-- With 0 < m < k, p prime, p congruent to one modulo k,
and r of multiplicative order k, [evaluating lambda at index j on the image of a
vector under a cyclic element s equals evaluating lambda on the original vector at j plus
the least nonnegative representative of s](goal). -/
lemma firstFamilyLambda_cyclicAction_shift (j : ℤ) (s : Multiplicative (ZMod (k ^ 2)))
    (n : FirstFamilyVectorGroup m k h p hp hpk r hr) :
    firstFamilyLambda m k h p hp hpk r hr j
      ((firstFamilyCyclicAction m k h p hp hpk r hr s (Multiplicative.ofAdd n)).toAdd) =
    firstFamilyLambda m k h p hp hpk r hr (j + (s.toAdd.val : ℤ)) n := by
  unfold firstFamilyLambda
  change firstFamilyV m k h p hp hpk r hr j
      ((firstFamilyCyclicAction m k h p hp hpk r hr s (Multiplicative.ofAdd n)).toAdd) -
    firstFamilyV m k h p hp hpk r hr (j + 1)
      ((firstFamilyCyclicAction m k h p hp hpk r hr s (Multiplicative.ofAdd n)).toAdd) =
    firstFamilyV m k h p hp hpk r hr (j + (s.toAdd.val : ℤ)) n -
      firstFamilyV m k h p hp hpk r hr (j + (s.toAdd.val : ℤ) + 1) n
  rw [firstFamilyV_cyclicAction_shift m k h p hp hpk r hr j s n,
    firstFamilyV_cyclicAction_shift m k h p hp hpk r hr (j + 1) s n]
  congr 1 <;> ring

/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), and [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), the [first-family finite group](goal) is the semidirect product of
the m-coordinate vector group over residues modulo p by the cyclic group of order k squared,
using the diagonal action determined by r. -/
def FirstFamilyFiniteGroup := SemidirectProduct
  (Multiplicative (FirstFamilyVectorGroup m k h p hp hpk r hr)) (Multiplicative (ZMod (k ^ 2)))
  (firstFamilyCyclicAction m k h p hp hpk r hr) -- @realizes F(concrete finite semidirect group)
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), and [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), the [group structure on the first-family finite group](goal) is
its semidirect-product group structure. -/
noncomputable instance firstFamilyFiniteGroupGroup : Group (FirstFamilyFiniteGroup m k h p hp hpk
  r hr) :=
  inferInstanceAs (Group (SemidirectProduct _ _ (firstFamilyCyclicAction m k h p hp hpk r hr)))
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), and [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), the [topology on the first-family finite group](goal) is the discrete
topology, in which every subset is open. -/
instance firstFamilyFiniteGroupTopology : TopologicalSpace (FirstFamilyFiniteGroup m k h p hp hpk
  r hr) := ⊥
/-- With 0 < m < k, p prime, p congruent to one modulo k,
and r of multiplicative order k, [the first-family finite group has discrete
topology](goal). -/
lemma firstFamilyFiniteGroup_discrete : DiscreteTopology (FirstFamilyFiniteGroup m k h p hp hpk r
  hr) := by
  exact discreteTopology_bot _
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), and [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), this [certificate of discreteness](goal) records that every subset
of the first-family finite group is open. -/
instance firstFamilyFiniteGroupDiscrete : DiscreteTopology (FirstFamilyFiniteGroup m k h p hp hpk
  r hr) :=
  firstFamilyFiniteGroup_discrete m k h p hp hpk r hr
/-- With 0 < m < k, p prime, p congruent to one modulo k,
and r of multiplicative order k, [the first-family semidirect-product group has
finitely many elements](goal). -/
lemma firstFamilyFiniteGroup_finite : Finite (FirstFamilyFiniteGroup m k h p hp hpk r hr) := by
  classical
  have hk : 0 < k := Nat.lt_trans h.1 h.2
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hp' : (firstFamilyPrime m k h p hp hpk r hr).Prime :=
    (firstFamilyPrimeFact m k h p hp hpk r hr).out
  letI : NeZero (firstFamilyPrime m k h p hp hpk r hr) := ⟨Nat.ne_of_gt hp'.pos⟩
  letI : NeZero (k ^ 2) := ⟨Nat.ne_of_gt (pow_pos hk 2)⟩
  letI : Fintype (Multiplicative (FirstFamilyVectorGroup m k h p hp hpk r hr)) := inferInstance
  letI : Fintype (Multiplicative (ZMod (k ^ 2))) := inferInstance
  letI : Fintype (FirstFamilyFiniteGroup m k h p hp hpk r hr) :=
    Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  exact Finite.of_fintype (FirstFamilyFiniteGroup m k h p hp hpk r hr)
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), and [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), this [finiteness certificate](goal) records that the first-family
semidirect-product group has finitely many elements. -/
instance firstFamilyFiniteGroupFinite : Finite (FirstFamilyFiniteGroup m k h p hp hpk r hr) :=
  firstFamilyFiniteGroup_finite m k h p hp hpk r hr
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), and [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), the [distinguished cyclic generator](goal) is the element of the
semidirect product with zero vector component and cyclic component one modulo k squared. -/
noncomputable def firstFamilyGenerator : FirstFamilyFiniteGroup m k h p hp hpk r hr :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (k ^ 2))) -- @realizes b(cyclic generator)

section
local notation "N" => FirstFamilyVectorGroup m k h p hp hpk r hr
local notation "F" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "DualN" => Module.Dual (ZMod (firstFamilyPrime m k h p hp hpk r hr)) N

/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), [a group element b](hyp:b), and [integer-indexed linear functionals
v and lambda](hyp:v,lambda), the [first-family parameter laws](goal) use [conjugation by b
on the embedded vector group](step:1) and require [b to equal the distinguished cyclic
generator](step:2), [v to equal the prescribed weighted functionals](step:3), [lambda to
equal their successive differences](step:4), [conjugation to multiply coordinate number i
by r to the power i](step:5), [conjugation to shift the index of v by one](step:6), and
[conjugation to shift the index of lambda by one](step:7), numbering coordinates from one. -/
def FirstFamilyParameterLaws (b : F) (v lambda : ℤ → DualN) : Prop :=
  let conjugate (n : N) : N :=
    let nF : F := SemidirectProduct.inl (Multiplicative.ofAdd n)
    (b * nF * b⁻¹).left.toAdd
  -- The paper fixes the cyclic generator and defines these functionals explicitly; the
  -- return type must not admit unrelated functionals that happen to satisfy the shift laws.
  b = firstFamilyGenerator m k h p hp hpk r hr ∧
  v = firstFamilyV m k h p hp hpk r hr ∧
  lambda = firstFamilyLambda m k h p hp hpk r hr ∧
  (∀ (n : N) (i : Fin m), conjugate n i =
    (firstFamilyRoot m k h p hp hpk r hr : ZMod (firstFamilyPrime m k h p hp hpk r hr)) ^
      (i.1 + 1) * n i) ∧ -- @realizes b(diagonal conjugation action on N)
  (∀ j n, v j (conjugate n) = v (j + 1) n) ∧ -- @realizes v_j(shift under conjugation)
  (∀ j n, lambda j (conjugate n) = lambda (j + 1) n) -- @realizes \lambda_j(shift under conjugation)

/-- With 0 < m < k, p prime, p congruent to one modulo k,
and r of multiplicative order k, [the distinguished cyclic generator and the
prescribed functionals v and lambda satisfy the first-family parameter laws](goal):
conjugation acts diagonally and shifts both functional indices by one. -/
lemma firstFamilyParameterLaws :
    FirstFamilyParameterLaws m k h p hp hpk r hr (firstFamilyGenerator m k h p hp hpk r hr)
      (firstFamilyV m k h p hp hpk r hr) (firstFamilyLambda m k h p hp hpk r hr) := by
  classical

  let phi := firstFamilyCyclicAction m k h p hp hpk r hr
  let u : Multiplicative (ZMod (k ^ 2)) := Multiplicative.ofAdd (1 : ZMod (k ^ 2))
  have hk' : 1 < k := by
    have hm := h.1
    have hmk := h.2
    omega
  letI : Fact (1 < k ^ 2) := ⟨by nlinarith [hk']⟩
  have huval : u.toAdd.val = 1 := by
    change (1 : ZMod (k ^ 2)).val = 1
    exact ZMod.val_one _
  have hgroup (n : N) :
      (SemidirectProduct.inr (φ := phi) u :
          FirstFamilyFiniteGroup m k h p hp hpk r hr) *
          SemidirectProduct.inl (φ := phi) (Multiplicative.ofAdd n) *
          (SemidirectProduct.inr (φ := phi) u :
            FirstFamilyFiniteGroup m k h p hp hpk r hr)⁻¹ =
        SemidirectProduct.inl (φ := phi) (phi u (Multiplicative.ofAdd n)) := by
    rw [← map_inv (SemidirectProduct.inr (φ := phi))]
    ext <;>
      simp only [SemidirectProduct.mul_def, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, one_mul, mul_one, mul_inv_cancel]
  dsimp [FirstFamilyParameterLaws, firstFamilyGenerator]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro n i
    change ((SemidirectProduct.inr (φ := phi) u :
        FirstFamilyFiniteGroup m k h p hp hpk r hr) *
        SemidirectProduct.inl (φ := phi) (Multiplicative.ofAdd n) *
        (SemidirectProduct.inr (φ := phi) u :
          FirstFamilyFiniteGroup m k h p hp hpk r hr)⁻¹).left.toAdd i = _
    rw [hgroup n]
    change (phi u (Multiplicative.ofAdd n)).toAdd i = _
    have hspec := Classical.choose_spec
      (firstFamilyCyclicAction_exists m k h p hp hpk r hr)
    simpa [phi, firstFamilyCyclicAction, huval] using hspec u (Multiplicative.ofAdd n) i
  · intro j n
    change firstFamilyV m k h p hp hpk r hr j
      ((SemidirectProduct.inr (φ := phi) u :
        FirstFamilyFiniteGroup m k h p hp hpk r hr) *
        SemidirectProduct.inl (φ := phi) (Multiplicative.ofAdd n) *
        (SemidirectProduct.inr (φ := phi) u :
          FirstFamilyFiniteGroup m k h p hp hpk r hr)⁻¹).left.toAdd =
      firstFamilyV m k h p hp hpk r hr (j + 1) n
    rw [hgroup n]
    change firstFamilyV m k h p hp hpk r hr j
      ((phi u (Multiplicative.ofAdd n)).toAdd) =
      firstFamilyV m k h p hp hpk r hr (j + 1) n
    simpa [phi, firstFamilyCyclicAction, huval] using
      firstFamilyV_cyclicAction_shift m k h p hp hpk r hr j u n
  · intro j n
    change firstFamilyLambda m k h p hp hpk r hr j
      ((SemidirectProduct.inr (φ := phi) u :
        FirstFamilyFiniteGroup m k h p hp hpk r hr) *
        SemidirectProduct.inl (φ := phi) (Multiplicative.ofAdd n) *
        (SemidirectProduct.inr (φ := phi) u :
          FirstFamilyFiniteGroup m k h p hp hpk r hr)⁻¹).left.toAdd =
      firstFamilyLambda m k h p hp hpk r hr (j + 1) n
    rw [hgroup n]
    change firstFamilyLambda m k h p hp hpk r hr j
      ((phi u (Multiplicative.ofAdd n)).toAdd) =
      firstFamilyLambda m k h p hp hpk r hr (j + 1) n
    simpa [phi, firstFamilyCyclicAction, huval] using
      firstFamilyLambda_cyclicAction_shift m k h p hp hpk r hr j u n
-- @node: def:first-family
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), [a prime p](hyp:p,hp)
[congruent to one modulo k](hyp:hpk), and [an invertible residue r modulo p](hyp:r)
[of order k](hyp:hr), the [certified first-family parameters](goal) consist of the
distinguished cyclic generator and the pair of prescribed functional families v and lambda,
together with a proof that they satisfy the first-family parameter laws. -/
noncomputable def firstFamilyParameters :
    Σ b : F, {forms : (ℤ → DualN) × (ℤ → DualN) //
      FirstFamilyParameterLaws m k h p hp hpk r hr b forms.1 forms.2} :=
  ⟨firstFamilyGenerator m k h p hp hpk r hr,
    ⟨(firstFamilyV m k h p hp hpk r hr, firstFamilyLambda m k h p hp hpk r hr),
      firstFamilyParameterLaws m k h p hp hpk r hr⟩⟩

end

/-- For [a positive natural number p](hyp:p,hp), [the complex exponential of 2 pi times
the imaginary unit divided by p has p-th power one](goal). -/
lemma phaseRoot_pow (p : ℕ) (hp : 0 < p) :
    Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ p = 1 := by
  rw [← Complex.exp_nat_mul]
  have hpC : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hp)
  have harg : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    field_simp [hpC]
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I]
  simp

/-- For [a natural modulus p](hyp:p) [that is positive](hyp:hp), the [complex phase
character on residues modulo p](goal) is constructed by [certifying that p is nonzero](step:1)
and [sending one to the complex exponential of 2 pi times the imaginary unit divided by
p](step:2), so addition of residues becomes multiplication of phases. -/
noncomputable def finiteFieldPhase (p : ℕ) (hp : 0 < p) : AddChar (ZMod p) ℂ :=
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  AddChar.zmodChar p (phaseRoot_pow p hp)

namespace Assumptions
-- @node: helper:legacy-pin-20
/-- For [a natural modulus p](hyp:p) [that is positive](hyp:hp), the [integer-representative
phase identity](goal) asserts that whenever an integer a represents a residue u modulo p,
the phase character at u is the complex exponential of a times 2 pi times the imaginary
unit divided by p. -/
def pin_20 (p : ℕ) (hp : 0 < p) : Prop :=
  ∀ (u : ZMod p) (a : ℤ), (a : ZMod p) = u →
    finiteFieldPhase p hp u = Complex.exp ((a : ℂ) * 2 * Real.pi * Complex.I / (p : ℂ))

-- @node: ass:pin-35
/-- For [a natural modulus p](hyp:p) [that is positive](hyp:hp), the [canonical phase
identity](goal) asserts that the phase at a residue represented by an integer a is the
complex exponential of a times 2 pi times the imaginary unit divided by p. -/
def pin_35 (p : ℕ) (hp : 0 < p) : Prop := pin_20 p hp
end Assumptions


end Papers.PedersenFellMooreRanks
