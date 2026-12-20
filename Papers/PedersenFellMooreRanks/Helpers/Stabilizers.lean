module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyAction
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# First-family stabilizers and codimension
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


-- @env: S5
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
namespace Assumptions
-- @node: ass:lemma-16-nonzero
/-- For [a number of coordinates](hyp:k) and [a complex vector with that many
coordinates](hyp:x), [the nonzero-vector condition](goal) means that the vector is not zero. -/
def lemma_16_nonzero (x : Fin k → ℂ) : Prop := x ≠ 0
end Assumptions

private lemma scratch_finiteFieldPhase_eq_one_iff (p : ℕ) (hp : p.Prime)
    (u : ZMod p) : finiteFieldPhase p hp.pos u = 1 ↔ u = 0 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hroot : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) p := by
    convert Complex.isPrimitiveRoot_exp_of_coprime 1 p hp.ne_zero p.coprime_one_left using 1 <;>
      push_cast <;> ring
  have hprimitive : AddChar.IsPrimitive (finiteFieldPhase p hp.pos) := by
    change AddChar.IsPrimitive (AddChar.zmodChar p (phaseRoot_pow p hp.pos))
    exact AddChar.zmodChar_primitive_of_primitive_root p hroot
  exact AddChar.IsPrimitive.zmod_char_eq_one_iff p hprimitive u

private lemma scratch_phase_pow (p : ℕ) (hp : 0 < p) (u : ZMod p) :
    finiteFieldPhase p hp u ^ p = 1 := by
  have hsmul : p • u = 0 := by simp
  have h := AddChar.map_nsmul_eq_pow (finiteFieldPhase p hp) p u
  rw [hsmul, AddChar.map_zero_eq_one] at h
  exact h.symm
private lemma scratch_root_divisor (k n : ℕ) (hk : 0 < k)
    (hpow : Complex.exp (2 * Real.pi * Complex.I / (k ^ 2 : ℂ)) ^ n = 1) :
    k ^ 2 ∣ n := by
  rw [← Complex.exp_nat_mul] at hpow
  rcases Complex.exp_eq_one_iff.mp hpow with ⟨z, hz⟩
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hK : (k ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 hkC
  have hnum : (n : ℂ) = (k ^ 2 : ℂ) * (z : ℂ) := by
    have h := hz
    field_simp [hK] at h
    simpa [Nat.cast_pow] using h
  have hnC : (n : ℂ) = (z : ℂ) * (k ^ 2 : ℂ) := by
    simpa [mul_comm] using hnum
  have hnI : (n : ℤ) = z * (k ^ 2 : ℤ) := by exact_mod_cast hnC
  have hdivI : (k ^ 2 : ℤ) ∣ (n : ℤ) := by
    refine ⟨z, ?_⟩
    simpa [mul_comm] using hnI
  exact (Int.natCast_dvd_natCast).mp hdivI
private def scratchCoeff {α : Type*} (c : α → ℂ) (e : Equiv.Perm α) :
    ℕ → α → ℂ
  | 0, _ => 1
  | n + 1, j => scratchCoeff c e n j * c ((e ^ n) j)
private lemma scratchCoeff_pow {α : Type*} (c : α → ℂ) (e : Equiv.Perm α)
    (p : ℕ) (hc : ∀ j, c j ^ p = 1) :
    ∀ n j, scratchCoeff c e n j ^ p = 1 := by
  intro n
  induction n with
  | zero => intro j; simp [scratchCoeff]
  | succ n ih =>
      intro j
      simp [scratchCoeff, mul_pow, ih, hc]
private lemma scratch_iterate {α : Type*} (x c : α → ℂ) (e : Equiv.Perm α)
    (z : ℂ) (hrec : ∀ j, x j = c j * z * x (e j)) :
    ∀ n j, x j = scratchCoeff c e n j * z ^ n * x ((e ^ n) j) := by
  intro n
  induction n with
  | zero => intro j; simp [scratchCoeff]
  | succ n ih =>
      intro j
      calc
        x j = scratchCoeff c e n j * z ^ n * x ((e ^ n) j) := ih j
        _ = scratchCoeff c e n j * z ^ n *
            (c ((e ^ n) j) * z * x (e ((e ^ n) j))) := by rw [hrec]
        _ = scratchCoeff c e (n + 1) j * z ^ (n + 1) *
            x ((e ^ (n + 1)) j) := by
          have heval : e ((e ^ n) j) = (e ^ (n + 1)) j := by rw [pow_succ']; rfl
          rw [heval, pow_succ]
          simp only [scratchCoeff]
          ring

-- @node: lem:lemma-16
/-- For first-family dimensions satisfying the required parameter inequalities,
a prime modulus congruent to one modulo the number of coordinates, and
a chosen unit of order equal to that number, if [the complex vector is
nonzero](hyp:hx), then [every element fixing it has trivial cyclic component, and any two
elements of its stabilizer commute](goal). -/
lemma firstFamily_stabilizer_le_vectorGroup (x : Fin k → ℂ)
    (hx : Assumptions.lemma_16_nonzero k x) :
    (∀ f ∈ MulAction.stabilizer (FirstFamilyFiniteGroup m k h p hp hpk r hr) x,
      f.right = 1) ∧
    ∀ a b : MulAction.stabilizer (FirstFamilyFiniteGroup m k h p hp hpk r hr) x,
      a * b = b * a := by
  classical
  let rho := firstFamilyAction m k h p hp hpk r hr
  let P := firstFamilyPrime m k h p hp hpk r hr
  let hk : 0 < k := Nat.lt_trans h.1 h.2
  have hkgt : 1 < k := by
    have hm := h.1
    have hmk := h.2
    omega
  letI : NeZero (k ^ 2) := ⟨Nat.ne_of_gt (pow_pos hk 2)⟩
  letI : Fact (1 < k ^ 2) := ⟨by nlinarith [hkgt]⟩
  have hpP : P.Prime := (firstFamilyPrimeFact m k h p hp hpk r hr).out
  have hpkP : Nat.ModEq k P 1 := by
    change Nat.ModEq k p 1
    exact hpk
  have hpkP' : P % k = 1 := by
    change P % k = 1 % k at hpkP
    simpa [Nat.mod_eq_of_lt (show 1 < k by omega)] using hpkP
  have hPnot : ¬ P ∣ k := by
    intro hdiv
    have hle : P ≤ k := Nat.le_of_dvd hk hdiv
    by_cases heq : P = k
    · have hh := hpkP'
      rw [heq] at hh
      simp at hh
    · have hlt : P < k := by omega
      rw [Nat.mod_eq_of_lt hlt] at hpkP'
      have hPtwo : 2 ≤ P := hpP.two_le
      omega
  have hPcopK : P.Coprime k := (Nat.Prime.coprime_iff_not_dvd hpP).2 hPnot
  have hPcopK2 : P.Coprime (k ^ 2) := Nat.Coprime.pow_right 2 hPcopK
  have hKcopP : (k ^ 2).Coprime P := (Nat.coprime_comm).mp hPcopK2
  have hspec := Classical.choose_spec
    (firstFamilyAction_exists m k h p hp hpk r hr)
  rcases hspec with ⟨hN, hGen⟩
  have hGenEq :
      rho (firstFamilyGenerator m k h p hp hpk r hr) =
        firstFamilyCyclicGeneratorEquiv k hk := by
    ext y j
    rw [firstFamilyCyclicGeneratorEquiv_apply]
    exact hGen y j
  have hTpow (s : Multiplicative (ZMod (k ^ 2))) :
      rho (SemidirectProduct.inr s) =
        (firstFamilyCyclicGeneratorEquiv k hk) ^ s.toAdd.val := by
    have hs : s = (Multiplicative.ofAdd (1 : ZMod (k ^ 2))) ^ s.toAdd.val := by
      calc
        s = Multiplicative.ofAdd s.toAdd := (ofAdd_toAdd s).symm
        _ = Multiplicative.ofAdd (s.toAdd.val : ZMod (k ^ 2)) := by
          congr 1
          exact (ZMod.natCast_zmod_val s.toAdd).symm
        _ = (Multiplicative.ofAdd (1 : ZMod (k ^ 2))) ^ s.toAdd.val := by
          rw [firstFamilyMultiplicativeOfAddOne_pow]
    have hgenPow :
        SemidirectProduct.inr s = firstFamilyGenerator m k h p hp hpk r hr ^ s.toAdd.val := by
      dsimp [firstFamilyGenerator]
      calc
        SemidirectProduct.inr s =
            SemidirectProduct.inr ((Multiplicative.ofAdd (1 : ZMod (k ^ 2))) ^ s.toAdd.val) :=
              congrArg SemidirectProduct.inr hs
        _ = (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (k ^ 2)))) ^ s.toAdd.val := by
              exact map_pow (SemidirectProduct.inr : Multiplicative (ZMod (k ^ 2)) →* FirstFamilyFiniteGroup m k h p hp hpk r hr) _ _
    calc
      rho (SemidirectProduct.inr s) =
          rho (firstFamilyGenerator m k h p hp hpk r hr ^ s.toAdd.val) := by rw [hgenPow]
      _ = rho (firstFamilyGenerator m k h p hp hpk r hr) ^ s.toAdd.val :=
        map_pow rho _ _
      _ = (firstFamilyCyclicGeneratorEquiv k hk) ^ s.toAdd.val := by rw [hGenEq]
  have hdecomp (g : FirstFamilyFiniteGroup m k h p hp hpk r hr) :
      g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by
    dsimp [FirstFamilyFiniteGroup] at g ⊢
    apply SemidirectProduct.ext
    · simp [SemidirectProduct.mul_left]
    · simp [SemidirectProduct.mul_right]
  have hright_one (f : FirstFamilyFiniteGroup m k h p hp hpk r hr)
      (hf : f ∈ MulAction.stabilizer (FirstFamilyFiniteGroup m k h p hp hpk r hr) x) :
      f.right = 1 := by
    dsimp [FirstFamilyFiniteGroup] at f ⊢
    have hfFix : rho f x = x := by
      have hmem := (MulAction.mem_stabilizer_iff.mp hf)
      change firstFamilyAction m k h p hp hpk r hr f x = x at hmem
      simpa [rho] using hmem
    have hfFix' :
        rho (SemidirectProduct.inl f.left)
          (rho (SemidirectProduct.inr f.right) x) = x := by
      calc
        rho (SemidirectProduct.inl f.left)
            (rho (SemidirectProduct.inr f.right) x) =
              (rho (SemidirectProduct.inl f.left) *
                rho (SemidirectProduct.inr f.right)) x := by rw [LinearEquiv.mul_apply]
        _ = rho (SemidirectProduct.inl f.left * SemidirectProduct.inr f.right) x := by
              exact congrArg (fun e : (Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ) => e x)
                (map_mul rho _ _).symm
        _ = rho f x := by rw [← hdecomp f]
        _ = x := hfFix
    let q := f.right.toAdd.val
    let cyc := firstFamilyCycleIndexEquiv k hk
    let perm : Equiv.Perm (Fin k) := cyc ^ q
    let zeta : ℂ := (firstFamilyCyclicRootUnit k : ℂ)
    let c : Fin k → ℂ := fun j =>
      finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
        (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
        (firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ) f.left.toAdd)
    have hphasePow (j : Fin k) : c j ^ P = 1 := by
      dsimp [c]
      exact scratch_phase_pow P hpP.pos
        (firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ) f.left.toAdd)
    have hTcoord (j : Fin k) :
        (rho (SemidirectProduct.inr f.right) x) j =
          zeta ^ q * x (perm j) := by
      rw [hTpow f.right]
      simpa [zeta, perm, q] using
        firstFamilyCyclicGeneratorEquiv_pow_apply k hk f.right.toAdd.val x j
    have hrec (j : Fin k) : x j = c j * (zeta ^ q) * x (perm j) := by
      have hleftCoord :
          (rho (SemidirectProduct.inl f.left)
            (rho (SemidirectProduct.inr f.right) x)) j =
            c j * (rho (SemidirectProduct.inr f.right) x) j := by
        have hn : Multiplicative.ofAdd f.left.toAdd = f.left := ofAdd_toAdd f.left
        simpa [c, hn, rho, firstFamilyAction] using
          hN f.left.toAdd (rho (SemidirectProduct.inr f.right) x) j
      calc
        x j =
            (rho (SemidirectProduct.inl f.left)
              (rho (SemidirectProduct.inr f.right) x)) j := by
                simpa using congrArg (fun y : Fin k → ℂ => y j) hfFix'.symm
        _ = c j * (zeta ^ q) * x (perm j) := by
              rw [hleftCoord, hTcoord]
              ring
    have hperiod : perm ^ k = 1 := by
      dsimp [perm, cyc]
      calc
        (firstFamilyCycleIndexEquiv k hk ^ q) ^ k =
            firstFamilyCycleIndexEquiv k hk ^ (q * k) := (pow_mul _ _ _).symm
        _ = firstFamilyCycleIndexEquiv k hk ^ (k * q) := by rw [Nat.mul_comm]
        _ = (firstFamilyCycleIndexEquiv k hk ^ k) ^ q := pow_mul _ _ _
        _ = 1 := by rw [firstFamilyCycleIndexEquiv_period]; simp
    have hxne : x ≠ 0 := by
      change x ≠ 0 at hx
      exact hx
    have hcoordNZ : ∃ j : Fin k, x j ≠ 0 := by
      by_contra hnone
      push_neg at hnone
      apply hxne
      funext j
      exact hnone j
    rcases hcoordNZ with ⟨j, hxj⟩
    have hiter := scratch_iterate x c perm (zeta ^ q) hrec k j
    have hiter' : x j = scratchCoeff c perm k j * (zeta ^ q) ^ k * x j := by
      simpa [hperiod] using hiter
    have hfactor : scratchCoeff c perm k j * (zeta ^ q) ^ k = 1 := by
      apply (mul_right_cancel₀ hxj)
      calc
        (scratchCoeff c perm k j * (zeta ^ q) ^ k) * x j = x j := hiter'.symm
        _ = 1 * x j := by simp
    have hcoeffP : scratchCoeff c perm k j ^ P = 1 :=
      scratchCoeff_pow c perm P hphasePow k j
    have hfactorP := congrArg (fun y : ℂ => y ^ P) hfactor
    rw [mul_pow, hcoeffP, one_mul] at hfactorP
    have hrootP : (zeta ^ (q * k)) ^ P = 1 := by
      calc
        (zeta ^ (q * k)) ^ P = ((zeta ^ q) ^ k) ^ P := by rw [pow_mul]
        _ = 1 := by simpa using hfactorP
    have hrootExp : (Complex.exp (2 * Real.pi * Complex.I / (k ^ 2 : ℂ))) ^ (q * k * P) = 1 := by
      have hz : zeta ^ (q * k * P) = 1 := by
        calc
          zeta ^ (q * k * P) = (zeta ^ (q * k)) ^ P := by rw [pow_mul]
          _ = 1 := hrootP
      simpa [zeta, firstFamilyCyclicRootUnit] using hz
    have hdivP : k ^ 2 ∣ q * k * P := scratch_root_divisor k (q * k * P) hk hrootExp
    have hdivNoP : k ^ 2 ∣ q * k :=
      (Nat.Coprime.dvd_mul_right hKcopP).mp (by simpa [Nat.mul_assoc] using hdivP)
    have hqdiv : k ∣ q := by
      apply (Nat.mul_dvd_mul_iff_left hk).mp
      simpa [pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hdivNoP
    have hpermOne : perm = 1 := by
      change cyc ^ q = 1
      rcases hqdiv with ⟨t, ht⟩
      calc
        cyc ^ q = cyc ^ (k * t) := by rw [ht]
        _ = (cyc ^ k) ^ t := pow_mul _ _ _
        _ = 1 := by rw [firstFamilyCycleIndexEquiv_period]; simp
    have hscalar : c j * zeta ^ q = 1 := by
      have hrec' : x j = c j * zeta ^ q * x j := by
        simpa [hpermOne] using hrec j
      apply (mul_right_cancel₀ hxj)
      calc
        (c j * zeta ^ q) * x j = x j := hrec'.symm
        _ = 1 * x j := by simp
    have hscalarP := congrArg (fun y : ℂ => y ^ P) hscalar
    rw [mul_pow, hphasePow j, one_mul] at hscalarP
    have hrootP2 : zeta ^ (q * P) = 1 := by
      calc
        zeta ^ (q * P) = (zeta ^ q) ^ P := by rw [pow_mul]
        _ = 1 := by simpa using hscalarP
    have hrootExp2 :
        (Complex.exp (2 * Real.pi * Complex.I / (k ^ 2 : ℂ))) ^ (q * P) = 1 := by
      simpa [zeta, firstFamilyCyclicRootUnit] using hrootP2
    have hdivP2 : k ^ 2 ∣ q * P := scratch_root_divisor k (q * P) hk hrootExp2
    have hqdiv2 : k ^ 2 ∣ q := (Nat.Coprime.dvd_mul_right hKcopP).mp hdivP2
    have hq_lt : q < k ^ 2 := by
      dsimp [q]
      exact ZMod.val_lt f.right.toAdd
    have hqzero : q = 0 := by
      by_contra hqne
      have hqpos : 0 < q := Nat.pos_of_ne_zero hqne
      have hqle : k ^ 2 ≤ q := Nat.le_of_dvd hqpos hqdiv2
      omega
    have hsadd : f.right.toAdd = 0 := (ZMod.val_eq_zero f.right.toAdd).mp hqzero
    have hs : f.right = 1 := by
      calc
        f.right = Multiplicative.ofAdd f.right.toAdd := (ofAdd_toAdd f.right).symm
        _ = Multiplicative.ofAdd 0 := by rw [hsadd]
        _ = 1 := rfl
    exact hs
  constructor
  · intro f hf
    exact hright_one f hf
  · intro a b
    have ha : (a : FirstFamilyFiniteGroup m k h p hp hpk r hr).right = 1 :=
      hright_one a a.property
    have hb : (b : FirstFamilyFiniteGroup m k h p hp hpk r hr).right = 1 :=
      hright_one b b.property
    apply Subtype.ext
    change ((a : FirstFamilyFiniteGroup m k h p hp hpk r hr) *
        (b : FirstFamilyFiniteGroup m k h p hp hpk r hr)) =
      ((b : FirstFamilyFiniteGroup m k h p hp hpk r hr) *
        (a : FirstFamilyFiniteGroup m k h p hp hpk r hr))
    dsimp [FirstFamilyFiniteGroup] at ha hb ⊢
    have hleft (g : FirstFamilyFiniteGroup m k h p hp hpk r hr)
        (hg : g.right = 1) : g = SemidirectProduct.inl g.left := by
      dsimp [FirstFamilyFiniteGroup] at g ⊢
      apply SemidirectProduct.ext
      · rfl
      · simpa [hg]
    rw [hleft a ha, hleft b hb]
    calc
      SemidirectProduct.inl ((a : FirstFamilyFiniteGroup m k h p hp hpk r hr).left) *
          SemidirectProduct.inl ((b : FirstFamilyFiniteGroup m k h p hp hpk r hr).left) =
        SemidirectProduct.inl ((a : FirstFamilyFiniteGroup m k h p hp hpk r hr).left *
          (b : FirstFamilyFiniteGroup m k h p hp hpk r hr).left) := (map_mul _ _ _).symm
      _ = SemidirectProduct.inl ((b : FirstFamilyFiniteGroup m k h p hp hpk r hr).left *
          (a : FirstFamilyFiniteGroup m k h p hp hpk r hr).left) := by rw [mul_comm]
      _ = SemidirectProduct.inl ((b : FirstFamilyFiniteGroup m k h p hp hpk r hr).left) *
          SemidirectProduct.inl ((a : FirstFamilyFiniteGroup m k h p hp hpk r hr).left) :=
            map_mul _ _ _


-- @node: def:stabilizer-formula
/-- Given [the vector-group dimension](hyp:m), [the number of complex coordinates](hyp:k),
[the first-family parameter inequalities](hyp:h), [a modulus](hyp:p) [that is prime](hyp:hp)
and [congruent to one modulo the number of coordinates](hyp:hpk), [a unit modulo that
prime](hyp:r) [of order equal to the number of coordinates](hyp:hr), and [a nonzero complex
vector](hyp:x), [the stabilizer kernel](goal) is the intersection of the kernels of the
first-family linear forms indexed by its nonzero coordinates. -/
noncomputable def firstFamilyStabilizerKernel (x : {x : Fin k → ℂ // x ≠ 0}) :
    Submodule (ZMod (firstFamilyPrime m k h p hp hpk r hr)) (FirstFamilyVectorGroup m k h p hp hpk
      r hr) :=
  ⨅ (i : Fin k) (_hi : x.1 i ≠ 0), (firstFamilyLambda m k h p hp hpk r hr (i.1 : ℤ)).ker

-- @node: def:codimension
/-- Given [the vector-group dimension](hyp:m), [the number of complex coordinates](hyp:k),
[the first-family parameter inequalities](hyp:h), [a modulus](hyp:p) [that is prime](hyp:hp)
and [congruent to one modulo the number of coordinates](hyp:hpk), [a unit modulo that
prime](hyp:r) [of order equal to the number of coordinates](hyp:hr), and [a nonzero complex
vector](hyp:x), [its first-family codimension](goal) is the dimension over the prime field
of the vector group modulo its stabilizer kernel. -/
noncomputable def firstFamilyCodimension (x : {x : Fin k → ℂ // x ≠ 0}) : ℕ :=
  Module.finrank (ZMod (firstFamilyPrime m k h p hp hpk r hr))
    ((FirstFamilyVectorGroup m k h p hp hpk r hr) ⧸ firstFamilyStabilizerKernel m k h p hp hpk r
      hr x)
  -- @realizes r(x)(codimension at nonzero x only)

private lemma firstFamilyLambda_apply_single_ne (j : Fin k) :
    firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ)
      (Pi.single ⟨0, h.1⟩ 1) ≠ 0 := by
  let P := firstFamilyPrime m k h p hp hpk r hr
  have heval :
      firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ)
        (Pi.single ⟨0, h.1⟩ 1) =
        ((firstFamilyRoot m k h p hp hpk r hr ^ (j.1 : ℤ) : (ZMod P)ˣ) : ZMod P) -
        ((firstFamilyRoot m k h p hp hpk r hr ^ ((j.1 + 1 : ℕ) : ℤ) : (ZMod P)ˣ) : ZMod P) := by
    simp [firstFamilyLambda, firstFamilyV, Pi.single_apply]
  have hroot_order : orderOf (firstFamilyRoot m k h p hp hpk r hr) = k := by
    change orderOf r = k
    exact hr
  have hkgt : 1 < k := by
    have hm := h.1
    have hmk := h.2
    omega
  have hroot_ne : firstFamilyRoot m k h p hp hpk r hr ≠ 1 := by
    intro hroot
    rw [hroot] at hroot_order
    simp at hroot_order
    omega
  rw [heval]
  intro hsub
  have hunit : firstFamilyRoot m k h p hp hpk r hr ^ (j.1 : ℤ) =
      firstFamilyRoot m k h p hp hpk r hr ^ ((j.1 + 1 : ℕ) : ℤ) := by
    apply Units.ext
    exact sub_eq_zero.mp hsub
  have hexp : ((j.1 + 1 : ℕ) : ℤ) = (j.1 : ℤ) + 1 := by omega
  rw [hexp, zpow_add, zpow_one] at hunit
  have hroot1 : firstFamilyRoot m k h p hp hpk r hr = 1 := by
    calc
      firstFamilyRoot m k h p hp hpk r hr =
          1 * firstFamilyRoot m k h p hp hpk r hr := by simp
      _ = (firstFamilyRoot m k h p hp hpk r hr ^ (j.1 : ℤ))⁻¹ *
          (firstFamilyRoot m k h p hp hpk r hr ^ (j.1 : ℤ) *
            firstFamilyRoot m k h p hp hpk r hr) := by group
      _ = (firstFamilyRoot m k h p hp hpk r hr ^ (j.1 : ℤ))⁻¹ *
          firstFamilyRoot m k h p hp hpk r hr ^ (j.1 : ℤ) := by rw [← hunit]
      _ = 1 := by group
  exact hroot_ne hroot1

/-- For first-family dimensions satisfying the parameter inequalities,
a prime modulus congruent to one modulo the number of coordinates, and
a unit of order equal to that number, [every nonzero complex vector](hyp:x)
has [codimension at least one and at most the vector-group dimension](goal). -/
lemma firstFamilyCodimension_bounds (x : {x : Fin k → ℂ // x ≠ 0}) :
    1 ≤ firstFamilyCodimension m k h p hp hpk r hr x ∧ firstFamilyCodimension m k h p hp hpk r hr
      x ≤ m := by
  let R := ZMod (firstFamilyPrime m k h p hp hpk r hr)
  let N := FirstFamilyVectorGroup m k h p hp hpk r hr
  let K := firstFamilyStabilizerKernel m k h p hp hpk r hr x
  let e0 : N := Pi.single ⟨0, h.1⟩ 1
  have hdim : Module.finrank R N = m := by
    simp [R, N, FirstFamilyVectorGroup]
  have hupper : Module.finrank R (N ⧸ K) ≤ m := by
    calc
      Module.finrank R (N ⧸ K) ≤ Module.finrank R N := Submodule.finrank_quotient_le K
      _ = m := hdim
  have hxcoord : ∃ i : Fin k, x.1 i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply x.property
    funext i
    exact hnone i
  rcases hxcoord with ⟨i, hi⟩
  have hLamNe : firstFamilyLambda m k h p hp hpk r hr (i.1 : ℤ) e0 ≠ 0 := by
    simpa [e0] using firstFamilyLambda_apply_single_ne m k h p hp hpk r hr i
  have hnotmem : e0 ∉ K := by
    intro he0
    have he0' : ∀ j, ∀ (_hj : x.1 j ≠ 0),
        e0 ∈ (firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ)).ker := by
      simpa only [K, firstFamilyStabilizerKernel, Submodule.mem_iInf] using he0
    exact hLamNe ((LinearMap.mem_ker).mp (he0' i hi))
  have hqne : (Submodule.mkQ K) e0 ≠ 0 := by
    intro hzero
    have he0 : e0 ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hzero
    exact hnotmem he0
  have hpos : 0 < Module.finrank R (N ⧸ K) :=
    (Module.finrank_pos_iff_exists_ne_zero).2 ⟨(Submodule.mkQ K) e0, hqne⟩
  constructor
  · change 1 ≤ Module.finrank R (N ⧸ K)
    omega
  · change Module.finrank R (N ⧸ K) ≤ m
    exact hupper

/-- For first-family dimensions satisfying the parameter inequalities,
a prime modulus congruent to one modulo the number of coordinates, and
a unit of order equal to that number, given [a nonzero complex vector](hyp:x),
[a group element fixes the vector exactly when it is the embedded image of a vector-group
element in the stabilizer kernel](goal). -/
lemma firstFamilyStabilizerKernel_eq (x : {x : Fin k → ℂ // x ≠ 0}) :
    ∀ f : FirstFamilyFiniteGroup m k h p hp hpk r hr,
      f ∈ MulAction.stabilizer (FirstFamilyFiniteGroup m k h p hp hpk r hr) x.1 ↔
        ∃ n : FirstFamilyVectorGroup m k h p hp hpk r hr, n ∈ firstFamilyStabilizerKernel m k h p
          hp hpk r hr x ∧
          SemidirectProduct.inl (Multiplicative.ofAdd n) = f := by
  classical
  have hspec := Classical.choose_spec (firstFamilyAction_exists m k h p hp hpk r hr)
  rcases hspec with ⟨hN, _⟩
  have hkernel_action (n : FirstFamilyVectorGroup m k h p hp hpk r hr) :
      n ∈ firstFamilyStabilizerKernel m k h p hp hpk r hr x ↔
        firstFamilyAction m k h p hp hpk r hr
          (SemidirectProduct.inl (Multiplicative.ofAdd n) :
            FirstFamilyFiniteGroup m k h p hp hpk r hr) x.1 = x.1 := by
    constructor
    · intro hn
      have hn' : ∀ i, ∀ (_hi : x.1 i ≠ 0),
          n ∈ (firstFamilyLambda m k h p hp hpk r hr (i.1 : ℤ)).ker := by
        simpa only [firstFamilyStabilizerKernel, Submodule.mem_iInf] using hn
      funext i
      by_cases hi : x.1 i = 0
      · have hcoord : firstFamilyAction m k h p hp hpk r hr
            (SemidirectProduct.inl (Multiplicative.ofAdd n) :
              FirstFamilyFiniteGroup m k h p hp hpk r hr) x.1 i =
            finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
              (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
              (firstFamilyLambda m k h p hp hpk r hr (i.1 : ℤ) n) * x.1 i := by
          rw [firstFamilyAction]
          exact hN n x.1 i
        rw [hcoord, hi]
        simp
      · have hzero : firstFamilyLambda m k h p hp hpk r hr (i.1 : ℤ) n = 0 :=
          (LinearMap.mem_ker).mp (hn' i hi)
        have hcoord : firstFamilyAction m k h p hp hpk r hr
            (SemidirectProduct.inl (Multiplicative.ofAdd n) :
              FirstFamilyFiniteGroup m k h p hp hpk r hr) x.1 i =
            finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
              (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
              (firstFamilyLambda m k h p hp hpk r hr (i.1 : ℤ) n) * x.1 i := by
          rw [firstFamilyAction]
          exact hN n x.1 i
        rw [hcoord, hzero, AddChar.map_zero_eq_one]
        simp
    · intro hfix
      have hcoord_all := fun i => congrFun hfix i
      have hker (i : Fin k) (hi : x.1 i ≠ 0) :
          n ∈ (firstFamilyLambda m k h p hp hpk r hr (i.1 : ℤ)).ker := by
        have hcoord := hcoord_all i
        have hphase : finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
            (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
            (firstFamilyLambda m k h p hp hpk r hr (i.1 : ℤ) n) * x.1 i =
              1 * x.1 i := by
          have hNcoord : firstFamilyAction m k h p hp hpk r hr
              (SemidirectProduct.inl (Multiplicative.ofAdd n) :
                FirstFamilyFiniteGroup m k h p hp hpk r hr) x.1 i =
              finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
                (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
                (firstFamilyLambda m k h p hp hpk r hr (i.1 : ℤ) n) * x.1 i := by
            rw [firstFamilyAction]
            exact hN n x.1 i
          rw [hNcoord] at hcoord
          simpa using hcoord
        have hval : finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
            (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
            (firstFamilyLambda m k h p hp hpk r hr (i.1 : ℤ) n) = 1 :=
          mul_right_cancel₀ hi hphase
        have hzero := (scratch_finiteFieldPhase_eq_one_iff
          (firstFamilyPrime m k h p hp hpk r hr)
          (firstFamilyPrimeFact m k h p hp hpk r hr).out _).mp hval
        exact (LinearMap.mem_ker).mpr hzero
      simpa only [firstFamilyStabilizerKernel, Submodule.mem_iInf] using
        (show ∀ i, ∀ (_hi : x.1 i ≠ 0),
          n ∈ (firstFamilyLambda m k h p hp hpk r hr (i.1 : ℤ)).ker from
            fun i hi => hker i hi)
  intro f
  constructor
  · intro hf
    have hright :=
      (firstFamily_stabilizer_le_vectorGroup m k h p hp hpk r hr x.1 x.property).1 f hf
    have hf_eq : f = SemidirectProduct.inl (Multiplicative.ofAdd f.left.toAdd) := by
      apply SemidirectProduct.ext
      · rfl
      · simpa [hright]
    have hfix : firstFamilyAction m k h p hp hpk r hr
        (SemidirectProduct.inl (Multiplicative.ofAdd f.left.toAdd) :
          FirstFamilyFiniteGroup m k h p hp hpk r hr) x.1 = x.1 := by
      have hfix := (MulAction.mem_stabilizer_iff.mp hf)
      change firstFamilyAction m k h p hp hpk r hr f x.1 = x.1 at hfix
      rw [← hf_eq]
      exact hfix
    exact ⟨f.left.toAdd, (hkernel_action f.left.toAdd).mpr hfix, hf_eq.symm⟩
  · rintro ⟨n, hn, hnf⟩
    rw [← hnf]
    apply MulAction.mem_stabilizer_iff.mpr
    exact (hkernel_action n).mp hn


end Papers.PedersenFellMooreRanks

