module
public import Papers.PedersenFellMooreRanks.Helpers.LinearDualAction

/-!
# The prescribed first-family action and group
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


-- @env: S5
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)

/-- For [a cycle length](hyp:k) that [is positive](hyp:hk) and [an index in that
cycle](hyp:j), [the next index](goal) is obtained by adding one and reducing modulo
the cycle length. -/
def cycleIndex (k : ℕ) (hk : 0 < k) (j : Fin k) : Fin k :=
  ⟨(j.1 + 1) % k, Nat.mod_lt _ hk⟩

/-- For [a cycle length](hyp:k) that [is positive](hyp:hk), [the cyclic index
permutation](goal) adds one modulo that length. -/
noncomputable def firstFamilyCycleIndexEquiv (k : ℕ) (hk : 0 < k) : Fin k ≃ Fin k := by
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  exact ((ZMod.finEquiv k).toEquiv).trans
    ((Equiv.addRight (1 : ZMod k)).trans ((ZMod.finEquiv k).toEquiv.symm))

/-- If [the cycle length is positive](hyp:hk), then [the cyclic index permutation sends
each index to its successor modulo the cycle length](goal). -/
lemma firstFamilyCycleIndexEquiv_apply (k : ℕ) (hk : 0 < k) (j : Fin k) :
    firstFamilyCycleIndexEquiv k hk j = ⟨(j.1 + 1) % k, Nat.mod_lt _ hk⟩ := by
  apply Fin.ext
  cases k with
  | zero => omega
  | succ n =>
      change (j + 1).val = _
      rw [Fin.val_add_one]
      by_cases hlast : j = Fin.last n
      · simp [hlast]
      · have hval : j.val ≠ n := by
          intro hv
          apply hlast
          exact Fin.ext hv
        have hlt : j.val + 1 < n + 1 := by
          have := j.is_lt
          omega
        simp [hlast, Nat.mod_eq_of_lt hlt]
/-- If [the cycle length k is positive](hyp:hk), then [applying the cyclic index
permutation k times gives the identity permutation](goal). -/
lemma firstFamilyCycleIndexEquiv_period (k : ℕ) (hk : 0 < k) :
    firstFamilyCycleIndexEquiv k hk ^ k = 1 := by
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  let e : Fin k ≃ ZMod k := (ZMod.finEquiv k).toEquiv
  let f : Equiv.Perm (ZMod k) := Equiv.addRight (1 : ZMod k)
  let c : Fin k ≃ Fin k := e.trans (f.trans e.symm)
  have hc : firstFamilyCycleIndexEquiv k hk = c := rfl
  have addRight_one_pow (k : ℕ) :
      (Equiv.addRight (1 : ZMod k) : Equiv.Perm (ZMod k)) ^ k = 1 := by
    have h (n : ℕ) : (Equiv.addRight (1 : ZMod k) : Equiv.Perm (ZMod k)) ^ n =
        Equiv.addRight (n : ZMod k) := by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ, ih]
          rw [← Equiv.addRight_add (1 : ZMod k) (n : ZMod k)]
          congr 1
          simp [Nat.cast_succ, add_comm]
    rw [h]
    simp [Equiv.addRight_zero]
  have hpow (n : ℕ) (j : Fin k) : (c ^ n) j = e.symm ((f ^ n) (e j)) := by
    induction n generalizing j with
    | zero => simp [c]
    | succ n ih =>
        rw [pow_succ]
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        rw [ih (c j)]
        have hcomp : e (c j) = f (e j) := by simp [c, Equiv.trans_apply]
        rw [hcomp]
        congr 1
  rw [hc]
  ext j
  rw [hpow k j, addRight_one_pow]
  simp
/-- Given [a vector dimension](hyp:m), [a coordinate count](hyp:k) with
[zero less than the dimension and the dimension less than the count](hyp:h),
[a modulus](hyp:p) that [is prime](hyp:hp) and [is congruent to one modulo the coordinate
count](hyp:hpk), and [an invertible residue](hyp:r) of [order equal to the coordinate
count](hyp:hr), the [nonzero complex phase](goal) for [a finite-field vector](hyp:n) at
[a coordinate index](hyp:j) is the standard finite-field character evaluated on the
corresponding difference functional. -/
noncomputable def firstFamilyCharacterPhaseUnit
    (n : FirstFamilyVectorGroup m k h p hp hpk r hr) (j : Fin k) : ℂˣ :=
  Units.mk0
    (finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
      (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
      (firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ) n))
    (by
      have heq := AddChar.map_add_eq_mul
        (finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
          (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos)
        (firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ) n)
        (-(firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ) n))
      rw [add_neg_cancel, AddChar.map_zero_eq_one] at heq
      intro hz
      rw [hz, zero_mul] at heq
      exact zero_ne_one heq.symm)

/-- For [vector dimension m](hyp:m) and [coordinate count k](hyp:k) with
[0 < m < k](hyp:h), [a modulus p](hyp:p) that [is prime](hyp:hp) and [is congruent to one
modulo k](hyp:hpk), and [an invertible residue r](hyp:r) of [order k](hyp:hr),
[the phase homomorphism](goal) sends each finite-field vector to its k nonzero complex
character phases, turning vector addition into coordinatewise multiplication. -/
noncomputable def firstFamilyCharacterPhaseHom :
    Multiplicative (FirstFamilyVectorGroup m k h p hp hpk r hr) →*
      (Fin k → ℂˣ) where
  toFun := fun n j => firstFamilyCharacterPhaseUnit m k h p hp hpk r hr n.toAdd j
  map_one' := by
    ext j
    simp [firstFamilyCharacterPhaseUnit, firstFamilyLambda]
  map_mul' := by
    intro n n'
    ext j
    change finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
      (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
      (firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ) (n.toAdd + n'.toAdd)) =
      finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
        (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
        (firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ) n.toAdd) *
      finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
        (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
        (firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ) n'.toAdd)
    rw [map_add]
    exact AddChar.map_add_eq_mul _ _ _

/-- For [vector dimension m](hyp:m) and [coordinate count k](hyp:k) with
[0 < m < k](hyp:h), [a modulus p](hyp:p) that [is prime](hyp:hp) and [is congruent to one
modulo k](hyp:hpk), and [an invertible residue r](hyp:r) of [order k](hyp:hr),
[the vector character action](goal) represents each finite-field vector by the invertible
complex linear map multiplying each coordinate by its associated character phase. -/
noncomputable def firstFamilyVectorCharacterAction :
    Multiplicative (FirstFamilyVectorGroup m k h p hp hpk r hr) →*
      ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) where
  toFun := fun n =>
    LinearEquiv.piCongrRight (fun j =>
      LinearEquiv.smulOfUnit (firstFamilyCharacterPhaseHom m k h p hp hpk r hr n j))
  map_one' := by
    ext x j
    change ↑(firstFamilyCharacterPhaseHom m k h p hp hpk r hr 1 j) * x j = x j
    rw [map_one (firstFamilyCharacterPhaseHom m k h p hp hpk r hr)]
    simp
  map_mul' := by
    intro n n'
    ext x j
    change ↑(firstFamilyCharacterPhaseHom m k h p hp hpk r hr (n * n') j) * x j =
      ↑(firstFamilyCharacterPhaseHom m k h p hp hpk r hr n j) *
        (↑(firstFamilyCharacterPhaseHom m k h p hp hpk r hr n' j) * x j)
    have hcoord := congrFun (map_mul (firstFamilyCharacterPhaseHom m k h p hp hpk r hr) n n') j
    rw [hcoord]
    simp only [Pi.mul_apply, Units.val_mul]
    exact (mul_assoc _ _ _)

/-- Assume 0 < m < k, p is prime, p is congruent to one modulo
k, and the chosen invertible residue r has order k. Then [acting by a
finite-field vector multiplies coordinate j of any complex vector by the finite-field
character evaluated at the j-th difference functional of that finite-field vector](goal). -/
lemma firstFamilyVectorCharacterAction_apply
    (n : FirstFamilyVectorGroup m k h p hp hpk r hr) (x : Fin k → ℂ) (j : Fin k) :
    (firstFamilyVectorCharacterAction m k h p hp hpk r hr (Multiplicative.ofAdd n) x) j =
      finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
        (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
        (firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ) n) * x j := by
  change ↑(firstFamilyCharacterPhaseHom m k h p hp hpk r hr (Multiplicative.ofAdd n) j) * x j =
    finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
      (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
      (firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ) n) * x j
  rfl
/-- For [a natural number k](hyp:k), [the cyclic complex phase](goal) is the nonzero
complex number exp(2 pi i / k²). -/
noncomputable def firstFamilyCyclicRootUnit (k : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (k ^ 2 : ℂ))) (Complex.exp_ne_zero _)

/-- For [a coordinate count k](hyp:k) that [is positive](hyp:hk), [the cyclic generator
as an invertible complex linear map](goal) shifts coordinates to their successor modulo k
and multiplies each by exp(2 pi i / k²). -/
noncomputable def firstFamilyCyclicGeneratorEquiv (k : ℕ) (hk : 0 < k) :
    (Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ) :=
  (LinearEquiv.piCongrLeft' ℂ (fun _ : Fin k => ℂ)
      (firstFamilyCycleIndexEquiv k hk).symm).trans
    (LinearEquiv.piCongrRight (fun _ : Fin k =>
      LinearEquiv.smulOfUnit (firstFamilyCyclicRootUnit k)))

/-- If [k is positive](hyp:hk), then [coordinate j of the cyclic generator applied to a
complex vector is the cyclic complex phase times that vector's coordinate at the cyclic
successor of j](goal). -/
lemma firstFamilyCyclicGeneratorEquiv_apply_shift (k : ℕ) (hk : 0 < k)
    (x : Fin k → ℂ) (j : Fin k) :
    (firstFamilyCyclicGeneratorEquiv k hk x) j =
      (firstFamilyCyclicRootUnit k : ℂ) * x (firstFamilyCycleIndexEquiv k hk j) := by
  simp [firstFamilyCyclicGeneratorEquiv, LinearEquiv.piCongrLeft',
    LinearEquiv.piCongrRight, LinearEquiv.smulOfUnit, Units.smul_def]

/-- If [k is positive](hyp:hk), then [the cyclic generator sends coordinate j of a complex
vector to exp(2 pi i / k²) times the input coordinate at j + 1 modulo k](goal). -/
lemma firstFamilyCyclicGeneratorEquiv_apply (k : ℕ) (hk : 0 < k)
    (x : Fin k → ℂ) (j : Fin k) :
    (firstFamilyCyclicGeneratorEquiv k hk x) j =
      Complex.exp (2 * Real.pi * Complex.I / (k ^ 2 : ℂ)) * x (cycleIndex k hk j) := by
  rw [firstFamilyCyclicGeneratorEquiv_apply_shift, firstFamilyCycleIndexEquiv_apply]
  rfl

/-- If [k is positive](hyp:hk), then [applying the cyclic generator q times gives, at
coordinate j, the q-th power of the cyclic complex phase times the input coordinate
reached by applying the cyclic index permutation q times to j](goal). -/
lemma firstFamilyCyclicGeneratorEquiv_pow_apply (k : ℕ) (hk : 0 < k) (q : ℕ)
    (x : Fin k → ℂ) (j : Fin k) :
    ((firstFamilyCyclicGeneratorEquiv k hk ^ q) x) j =
      (firstFamilyCyclicRootUnit k : ℂ) ^ q *
        x ((firstFamilyCycleIndexEquiv k hk ^ q) j) := by
  induction q generalizing x j with
  | zero => simp [firstFamilyCyclicGeneratorEquiv]
  | succ q ih =>
      rw [pow_succ']
      change (firstFamilyCyclicGeneratorEquiv k hk
        ((firstFamilyCyclicGeneratorEquiv k hk ^ q) x)) j = _
      rw [firstFamilyCyclicGeneratorEquiv_apply_shift]
      rw [ih x (firstFamilyCycleIndexEquiv k hk j)]
      simp only [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply]
      ring

/-- If [k is positive](hyp:hk), then [the k²-th power of the cyclic generator is the
identity linear map](goal). -/
lemma firstFamilyCyclicGeneratorEquiv_period (k : ℕ) (hk : 0 < k) :
    firstFamilyCyclicGeneratorEquiv k hk ^ (k ^ 2) = 1 := by
  have hcycle : firstFamilyCycleIndexEquiv k hk ^ (k ^ 2) = 1 := by
    calc
      firstFamilyCycleIndexEquiv k hk ^ (k ^ 2) =
          firstFamilyCycleIndexEquiv k hk ^ (k * k) := by rw [pow_two]
      _ = (firstFamilyCycleIndexEquiv k hk ^ k) ^ k := by rw [pow_mul]
      _ = 1 := by rw [firstFamilyCycleIndexEquiv_period k hk]; simp
  have hroot : (firstFamilyCyclicRootUnit k : ℂ) ^ (k ^ 2) = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I / (k ^ 2 : ℂ)) ^ (k ^ 2) = 1
    simpa [Nat.cast_pow] using phaseRoot_pow (k ^ 2) (pow_pos hk 2)
  ext x j
  rw [firstFamilyCyclicGeneratorEquiv_pow_apply, hroot, hcycle]
  simp
/-- [The q-th power of the residue one modulo n, when addition of residues is viewed as
the group operation, is the residue of q](goal). -/
lemma firstFamilyMultiplicativeOfAddOne_pow (n q : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ q =
      Multiplicative.ofAdd (q : ZMod n) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [pow_succ', ih, ← ofAdd_add, Nat.cast_succ]
      simp [add_comm]
/-- For [a coordinate count k](hyp:k) and [an invertible complex linear map on k
coordinates](hyp:T) whose [k²-th power is the identity](hyp:hT), [the induced cyclic
representation](goal) sends a residue modulo k² to the corresponding power of that map,
by [first mapping integer exponents to powers of the map](step:1) and [then descending
that homomorphism to residues modulo k²](step:2). -/
noncomputable def firstFamilyCyclicHomOfPeriod (k : ℕ)
    (T : (Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))
    (hT : T ^ (k ^ 2) = 1) :
    Multiplicative (ZMod (k ^ 2)) →*
      ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) := by
  let f : ℤ →+ Additive ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) := {
    toFun := fun z => Additive.ofMul (T ^ z)
    map_zero' := by simp
    map_add' := by
      intro z w
      change Additive.ofMul (T ^ (z + w)) =
        Additive.ofMul (T ^ z * T ^ w)
      rw [zpow_add]
  }
  have hf : f (k ^ 2) = 0 := by
    change Additive.ofMul (T ^ ((k ^ 2 : ℕ) : ℤ)) = 0
    rw [zpow_natCast, hT]
    rfl
  let ψ : ZMod (k ^ 2) →+ Additive ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) :=
    ZMod.lift (k ^ 2) ⟨f, hf⟩
  exact AddMonoidHom.toMultiplicativeLeft ψ
/-- If [k is positive](hyp:hk) and [the k²-th power of an invertible complex linear map T
is the identity](hyp:hT), then [the induced cyclic representation sends each residue
modulo k² to T raised to the least nonnegative representative of that residue](goal). -/
lemma firstFamilyCyclicHomOfPeriod_apply (k : ℕ) (hk : 0 < k)
    (T : (Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))
    (hT : T ^ (k ^ 2) = 1)
    (s : Multiplicative (ZMod (k ^ 2))) :
    firstFamilyCyclicHomOfPeriod k T hT s = T ^ s.toAdd.val := by
  classical
  letI : NeZero (k ^ 2) := ⟨Nat.ne_of_gt (pow_pos hk 2)⟩
  let f : ℤ →+ Additive ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) := {
    toFun := fun z => Additive.ofMul (T ^ z)
    map_zero' := by simp
    map_add' := by
      intro z w
      change Additive.ofMul (T ^ (z + w)) = Additive.ofMul (T ^ z * T ^ w)
      rw [zpow_add]
  }
  have hf : f (k ^ 2) = 0 := by
    change Additive.ofMul (T ^ ((k ^ 2 : ℕ) : ℤ)) = 0
    rw [zpow_natCast, hT]
    rfl
  let ψ : ZMod (k ^ 2) →+ Additive ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) :=
    ZMod.lift (k ^ 2) ⟨f, hf⟩
  change Additive.toMul (ψ s.toAdd) = T ^ s.toAdd.val
  have hs : s.toAdd = ((s.toAdd.val : ℤ) : ZMod (k ^ 2)) := by
    rw [Int.cast_natCast]
    exact (ZMod.natCast_zmod_val s.toAdd).symm
  rw [hs]
  change (ZMod.lift (k ^ 2) ⟨f, hf⟩) ((s.toAdd.val : ℤ) : ZMod (k ^ 2)) = _
  rw [ZMod.lift_coe]
  change Additive.toMul (Additive.ofMul (T ^ ((s.toAdd.val : ℕ) : ℤ))) = _
  rw [zpow_natCast]
  simp
/-- Assume 0 < m < k, p is prime, p is congruent to one modulo
k, the invertible residue r has order k, and [k is positive](hyp:hk).
Then [applying the vector character action of any finite-field vector followed by the
cyclic generator equals applying the cyclic generator followed by the character action
of that vector transformed by the finite cyclic generator](goal). -/
lemma firstFamilyVectorCharacterAction_cyclicGenerator_intertwining
    (hk : 0 < k) (n : FirstFamilyVectorGroup m k h p hp hpk r hr) :
    firstFamilyCyclicGeneratorEquiv k hk *
        firstFamilyVectorCharacterAction m k h p hp hpk r hr (Multiplicative.ofAdd n) =
      firstFamilyVectorCharacterAction m k h p hp hpk r hr
        (firstFamilyCyclicAction m k h p hp hpk r hr
          (Multiplicative.ofAdd (1 : ZMod (k ^ 2))) (Multiplicative.ofAdd n)) *
        firstFamilyCyclicGeneratorEquiv k hk := by
  let u : Multiplicative (ZMod (k ^ 2)) := Multiplicative.ofAdd 1
  have hk' : 1 < k := by
    have hm := h.1
    have hmk := h.2
    omega
  letI : Fact (1 < k ^ 2) := ⟨by nlinarith [hk']⟩
  have huval : u.toAdd.val = 1 := by
    change (1 : ZMod (k ^ 2)).val = 1
    exact ZMod.val_one _
  have hshift (j : Fin k) :
      firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ)
          (firstFamilyCyclicAction m k h p hp hpk r hr u
            (Multiplicative.ofAdd n)).toAdd =
        firstFamilyLambda m k h p hp hpk r hr ((j.1 : ℤ) + 1) n := by
    simpa [huval] using
      firstFamilyLambda_cyclicAction_shift m k h p hp hpk r hr
        (j.1 : ℤ) u n
  have hindex (j : Fin k) :
      firstFamilyLambda m k h p hp hpk r hr ((j.1 : ℤ) + 1) n =
        firstFamilyLambda m k h p hp hpk r hr
          ((firstFamilyCycleIndexEquiv k hk j).1 : ℤ) n := by
    by_cases hwrap : j.1 + 1 = k
    · have hmod : (j.1 + 1) % k = 0 := by rw [hwrap, Nat.mod_self]
      have hperiod := congrArg (fun f => f n)
        (firstFamilyLambda_periodic m k h p hp hpk r hr (0 : ℤ))
      have hcast : ((j.1 : ℤ) + 1) = (0 : ℤ) + (k : ℤ) := by omega
      have hval : (firstFamilyCycleIndexEquiv k hk j).1 = 0 := by
        rw [firstFamilyCycleIndexEquiv_apply]
        simp [hmod]
      rw [hval, hcast]
      simpa using hperiod
    · have hlt : j.1 + 1 < k := by omega
      have hval : (firstFamilyCycleIndexEquiv k hk j).1 = j.1 + 1 := by
        rw [firstFamilyCycleIndexEquiv_apply]
        simpa using Nat.mod_eq_of_lt hlt
      rw [hval]
      rfl
  ext x j
  change (firstFamilyCyclicGeneratorEquiv k hk
      (firstFamilyVectorCharacterAction m k h p hp hpk r hr
        (Multiplicative.ofAdd n) x)) j =
    (firstFamilyVectorCharacterAction m k h p hp hpk r hr
      (firstFamilyCyclicAction m k h p hp hpk r hr u (Multiplicative.ofAdd n))
      (firstFamilyCyclicGeneratorEquiv k hk x)) j
  rw [← ofAdd_toAdd (firstFamilyCyclicAction m k h p hp hpk r hr u
      (Multiplicative.ofAdd n))]
  simp_rw [firstFamilyCyclicGeneratorEquiv_apply_shift,
    firstFamilyVectorCharacterAction_apply]
  rw [hshift j, hindex j]
  rw [firstFamilyCyclicGeneratorEquiv_apply_shift k hk x j]
  ring

private lemma firstFamilySemidirectCompatibility_pow
    {C N H : Type*} [Group C] [Group N] [Group H]
    (phi : C →* MulAut N) (rho : N →* H) (fg : C →* H) (u : C)
    (hgen : ∀ n : N, fg u * rho n = rho (phi u n) * fg u) :
    ∀ (q : ℕ) (n : N),
      fg (u ^ q) * rho n = rho (phi (u ^ q) n) * fg (u ^ q) := by
  intro q
  induction q with
  | zero => intro n; simp
  | succ q ih =>
      intro n
      calc
        fg (u ^ (q + 1)) * rho n = fg (u ^ q * u) * rho n := by rw [pow_succ]
        _ = (fg (u ^ q) * fg u) * rho n := by rw [map_mul]
        _ = fg (u ^ q) * (fg u * rho n) := by rw [← mul_assoc]
        _ = fg (u ^ q) * (rho (phi u n) * fg u) := by rw [hgen n]
        _ = (fg (u ^ q) * rho (phi u n)) * fg u := by rw [mul_assoc]
        _ = (rho (phi (u ^ q) (phi u n)) * fg (u ^ q)) * fg u := by rw [ih (phi u n)]
        _ = rho (phi (u ^ q) (phi u n)) * (fg (u ^ q) * fg u) := by rw [← mul_assoc]
        _ = rho (phi (u ^ q) (phi u n)) * fg (u ^ (q + 1)) := by
            rw [pow_succ, map_mul fg (u ^ q) u]
        _ = rho (phi (u ^ (q + 1)) n) * fg (u ^ (q + 1)) := by
            have hphi : phi (u ^ q * u) n = phi (u ^ q) (phi u n) := by
              rw [map_mul]
              rfl
            rw [pow_succ]
            exact congrArg (fun z => rho z * fg (u ^ q * u)) hphi.symm
/-- If 0 < m < k, p is prime, p is congruent to one modulo k,
and the invertible residue r has order k, then [there is a representation of the
first-family finite group by invertible complex linear maps on k coordinates: each
finite-field vector multiplies coordinate j by its j-th difference-functional character
phase, and the distinguished generator shifts coordinates by one modulo k and multiplies
them by exp(2 pi i / k²)](goal). -/
lemma firstFamilyAction_exists :
    ∃ a : FirstFamilyFiniteGroup m k h p hp hpk r hr →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)),
      (∀ (n : FirstFamilyVectorGroup m k h p hp hpk r hr) x j,
        (a (SemidirectProduct.inl (Multiplicative.ofAdd n)) x) j =
          finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr) (firstFamilyPrimeFact m k h p hp
            hpk r hr).out.pos
            (firstFamilyLambda m k h p hp hpk r hr (j.1 : ℤ) n) * x j) ∧
      ∀ x j, (a (firstFamilyGenerator m k h p hp hpk r hr) x) j =
        Complex.exp (2 * Real.pi * Complex.I / (k ^ 2 : ℂ)) *
          x (cycleIndex k (Nat.zero_lt_of_lt h.2) j) := by
  have hk : 0 < k := Nat.lt_trans h.1 h.2
  letI : NeZero (k ^ 2) := ⟨Nat.ne_of_gt (pow_pos hk 2)⟩
  let hk' : 1 < k := by
    have hm := h.1
    have hmk := h.2
    omega
  letI : Fact (1 < k ^ 2) := ⟨by nlinarith [hk']⟩
  let u : Multiplicative (ZMod (k ^ 2)) := Multiplicative.ofAdd 1
  let T := firstFamilyCyclicGeneratorEquiv k hk
  let fn : Multiplicative (FirstFamilyVectorGroup m k h p hp hpk r hr) →*
      ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) :=
    firstFamilyVectorCharacterAction m k h p hp hpk r hr
  let phi := firstFamilyCyclicAction m k h p hp hpk r hr
  let fg : Multiplicative (ZMod (k ^ 2)) →*
      ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) :=
    firstFamilyCyclicHomOfPeriod k T (firstFamilyCyclicGeneratorEquiv_period k hk)
  have huval : u.toAdd.val = 1 := by
    change (1 : ZMod (k ^ 2)).val = 1
    exact ZMod.val_one _
  have hfg_u : fg u = T := by
    rw [firstFamilyCyclicHomOfPeriod_apply k hk T
      (firstFamilyCyclicGeneratorEquiv_period k hk) u]
    change T ^ u.toAdd.val = T
    rw [huval]
    simp
  have hone (n : Multiplicative (FirstFamilyVectorGroup m k h p hp hpk r hr)) :
      fg u * fn n = fn (phi u n) * fg u := by
    cases n with
    | ofAdd v =>
        rw [hfg_u]
        simpa [fn, u] using
          firstFamilyVectorCharacterAction_cyclicGenerator_intertwining
            m k h p hp hpk r hr hk v
  have hpow := firstFamilySemidirectCompatibility_pow phi fn fg u hone
  have hpoint (s : Multiplicative (ZMod (k ^ 2)))
      (n : Multiplicative (FirstFamilyVectorGroup m k h p hp hpk r hr)) :
      fn (phi s n) =
        fg s * fn n * (fg s)⁻¹ := by
    have hs : s = u ^ s.toAdd.val := by
      calc
        s = Multiplicative.ofAdd s.toAdd := (ofAdd_toAdd s).symm
        _ = Multiplicative.ofAdd (s.toAdd.val : ZMod (k ^ 2)) := by
          rw [ZMod.natCast_zmod_val]
        _ = Multiplicative.ofAdd (1 : ZMod (k ^ 2)) ^ s.toAdd.val := by
          rw [firstFamilyMultiplicativeOfAddOne_pow]
    have hpow_s := hpow s.toAdd.val n
    rw [← hs] at hpow_s
    calc
      fn (phi s n) =
          (fn (phi s n) * fg s) * (fg s)⁻¹ := by group
      _ = (fg s * fn n) * (fg s)⁻¹ := by rw [← hpow_s]
      _ = fg s * fn n * (fg s)⁻¹ := by group
  have hcompat (s : Multiplicative (ZMod (k ^ 2))) :
      fn.comp (phi s).toMonoidHom =
        (MulAut.conj (fg s)).toMonoidHom.comp fn := by
    apply MonoidHom.ext
    intro n
    exact hpoint s n
  let a : FirstFamilyFiniteGroup m k h p hp hpk r hr →*
      ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) :=
    SemidirectProduct.lift fn fg hcompat
  refine ⟨a, ?_⟩
  constructor
  · intro n x j
    change (SemidirectProduct.lift fn fg hcompat
      (SemidirectProduct.inl (Multiplicative.ofAdd n)) x) j = _
    rw [SemidirectProduct.lift_inl]
    exact firstFamilyVectorCharacterAction_apply m k h p hp hpk r hr n x j
  · intro x j
    change (SemidirectProduct.lift fn fg hcompat
      (SemidirectProduct.inr u) x) j = _
    rw [SemidirectProduct.lift_inr, hfg_u]
    exact firstFamilyCyclicGeneratorEquiv_apply k hk x j

-- @node: def:first-family-action
/-- For [vector dimension m](hyp:m) and [coordinate count k](hyp:k) with
[0 < m < k](hyp:h), [a modulus p](hyp:p) that [is prime](hyp:hp) and [is congruent to one
modulo k](hyp:hpk), and [an invertible residue r](hyp:r) of [order k](hyp:hr),
[the chosen first-family representation](goal) acts on k complex coordinates by the
prescribed diagonal character phases and phase-scaled cyclic shift. -/
noncomputable def firstFamilyAction := Classical.choose (firstFamilyAction_exists m k h p hp hpk r
  hr)
/-- For [vector dimension m](hyp:m) and [coordinate count k](hyp:k) with
[0 < m < k](hyp:h), [a modulus p](hyp:p) that [is prime](hyp:hp) and [is congruent to one
modulo k](hyp:hpk), and [an invertible residue r](hyp:r) of [order k](hyp:hr),
[the action on complex coordinate vectors](goal) is the group action obtained from the
chosen first-family linear representation. -/
noncomputable instance firstFamilyCharacterAction :
    MulAction (FirstFamilyFiniteGroup m k h p hp hpk r hr) (Fin k → ℂ) :=
  MulAction.compHom (Fin k → ℂ) (firstFamilyAction m k h p hp hpk r hr)

/-- For [vector dimension m](hyp:m) and [coordinate count k](hyp:k) with
[0 < m < k](hyp:h), [a modulus p](hyp:p) that [is prime](hyp:hp) and [is congruent to one
modulo k](hyp:hpk), and [an invertible residue r](hyp:r) of [order k](hyp:hr),
[the continuous finite-group action on the additive group of k complex coordinates](goal)
is obtained by taking the inverse adjoints of the first-family representation. -/
noncomputable def firstFamilyGroupAction :
    ContinuousFiniteAction (Multiplicative (Fin k → ℂ)) (FirstFamilyFiniteGroup m k h p hp hpk r
      hr) :=
  ⟨inverseAdjointAction k (FirstFamilyFiniteGroup m k h p hp hpk r hr) (firstFamilyAction m k h p
    hp hpk r hr),
    inverseAdjointAction_continuous k (FirstFamilyFiniteGroup m k h p hp hpk r hr)
      (firstFamilyAction m k h p hp hpk r hr)⟩

-- @node: def:first-family-shape
/-- For [vector dimension m](hyp:m) and [coordinate count k](hyp:k) with
[0 < m < k](hyp:h), [a modulus p](hyp:p) that [is prime](hyp:hp) and [is congruent to one
modulo k](hyp:hpk), and [an invertible residue r](hyp:r) of [order k](hyp:hr),
[the first-family group](goal) is the topological semidirect product of the additive group
of k complex coordinates by the first-family finite group, using the inverse-adjoint action. -/
noncomputable def firstFamilyGroup :=
  SemidirectGroup (Multiplicative (Fin k → ℂ)) (FirstFamilyFiniteGroup m k h p hp hpk r hr)
    (firstFamilyGroupAction m k h p hp hpk r hr)
    -- @realizes A_{m,k}(specified topological semidirect product)

/-- For [vector dimension m](hyp:m) and [coordinate count k](hyp:k) with
[0 < m < k](hyp:h), [a modulus p](hyp:p) that [is prime](hyp:hp) and [is congruent to one
modulo k](hyp:hpk), and [an invertible residue r](hyp:r) of [order k](hyp:hr),
[the group structure on the first-family group](goal) is inherited from its semidirect
product construction. -/
noncomputable instance firstFamilyGroupGroup : Group (firstFamilyGroup m k h p hp hpk r hr) :=
  inferInstanceAs (Group (SemidirectGroup _ _ (firstFamilyGroupAction m k h p hp hpk r hr)))
/-- For [vector dimension m](hyp:m) and [coordinate count k](hyp:k) with
[0 < m < k](hyp:h), [a modulus p](hyp:p) that [is prime](hyp:hp) and [is congruent to one
modulo k](hyp:hpk), and [an invertible residue r](hyp:r) of [order k](hyp:hr),
[the topology of the first-family group](goal) is the product topology of its complex
vector and finite-group factors. -/
noncomputable instance firstFamilyGroupTopology : TopologicalSpace (firstFamilyGroup m k h p hp
  hpk r hr) :=
  inferInstanceAs (TopologicalSpace (SemidirectGroup _ _ (firstFamilyGroupAction m k h p hp hpk r
    hr)))
/-- For [vector dimension m](hyp:m) and [coordinate count k](hyp:k) with
[0 < m < k](hyp:h), [a modulus p](hyp:p) that [is prime](hyp:hp) and [is congruent to one
modulo k](hyp:hpk), and [an invertible residue r](hyp:r) of [order k](hyp:hr),
[multiplication and inversion in the first-family group are continuous](goal), as
inherited from the topological semidirect product. -/
noncomputable instance firstFamilyGroupIsTopological : IsTopologicalGroup (firstFamilyGroup m k h
  p hp hpk r hr) :=
  inferInstanceAs (IsTopologicalGroup (SemidirectGroup _ _ (firstFamilyGroupAction m k h p hp hpk
    r hr)))
/-- For [vector dimension m](hyp:m) and [coordinate count k](hyp:k) with
[0 < m < k](hyp:h), [a modulus p](hyp:p) that [is prime](hyp:hp) and [is congruent to one
modulo k](hyp:hpk), and [an invertible residue r](hyp:r) of [order k](hyp:hr),
[the first-family group is locally compact](goal), with the structure inherited from its
topological semidirect product. -/
noncomputable instance firstFamilyGroupLocallyCompact : LocallyCompactSpace (firstFamilyGroup m k
  h p hp hpk r hr) :=
  inferInstanceAs (LocallyCompactSpace (SemidirectGroup _ _ (firstFamilyGroupAction m k h p hp hpk
    r hr)))
/-- For [vector dimension m](hyp:m) and [coordinate count k](hyp:k) with
[0 < m < k](hyp:h), [a modulus p](hyp:p) that [is prime](hyp:hp) and [is congruent to one
modulo k](hyp:hpk), and [an invertible residue r](hyp:r) of [order k](hyp:hr),
[distinct points of the first-family group have disjoint open neighborhoods](goal), as
inherited from its semidirect product topology. -/
noncomputable instance firstFamilyGroupHausdorff : T2Space (firstFamilyGroup m k h p hp hpk r hr) :=
  inferInstanceAs (T2Space (SemidirectGroup _ _ (firstFamilyGroupAction m k h p hp hpk r hr)))
/-- For [vector dimension m](hyp:m) and [coordinate count k](hyp:k) with
[0 < m < k](hyp:h), [a modulus p](hyp:p) that [is prime](hyp:hp) and [is congruent to one
modulo k](hyp:hpk), and [an invertible residue r](hyp:r) of [order k](hyp:hr),
[the topology of the first-family group has a countable base](goal), inherited from the
topological semidirect product. -/
noncomputable instance firstFamilyGroupSecondCountable : SecondCountableTopology
  (firstFamilyGroup m k h p hp hpk r hr) :=
  inferInstanceAs (SecondCountableTopology (SemidirectGroup _ _ (firstFamilyGroupAction m k h p hp
    hpk r hr)))


end Papers.PedersenFellMooreRanks
