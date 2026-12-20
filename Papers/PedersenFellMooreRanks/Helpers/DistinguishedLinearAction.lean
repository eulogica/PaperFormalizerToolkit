module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyAction

/-!
# The distinguished finite-family unitary action

The V-diagonal phases and unscaled cyclic shift satisfy the semidirect relation. They preserve the
finite Euclidean inner product and define the exact unitary action prescribed for the representation
τ. Irreducibility is a separate obligation in RealizationRepresentations.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
private noncomputable def distinguishedCharacterPhaseUnit
    (n : FirstFamilyVectorGroup m k h p hp hpk r hr) (j : Fin k) : ℂˣ :=
  Units.mk0
    (finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
      (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
      (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n))
    (by
      have heq := AddChar.map_add_eq_mul
        (finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
          (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos)
        (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n)
        (-(firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n))
      rw [add_neg_cancel, AddChar.map_zero_eq_one] at heq
      intro hz
      rw [hz, zero_mul] at heq
      exact zero_ne_one heq.symm)

private noncomputable def distinguishedCharacterPhaseHom :
    Multiplicative (FirstFamilyVectorGroup m k h p hp hpk r hr) →*
      (Fin k → ℂˣ) where
  toFun := fun n j => distinguishedCharacterPhaseUnit m k h p hp hpk r hr n.toAdd j
  map_one' := by
    ext j
    simp [distinguishedCharacterPhaseUnit, firstFamilyV]
  map_mul' := by
    intro n n'
    ext j
    change finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
      (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
      (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) (n.toAdd + n'.toAdd)) =
      finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
        (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
        (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n.toAdd) *
      finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
        (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
        (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n'.toAdd)
    rw [map_add]
    exact AddChar.map_add_eq_mul _ _ _

private noncomputable def distinguishedVectorCharacterAction :
    Multiplicative (FirstFamilyVectorGroup m k h p hp hpk r hr) →*
      ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) where
  toFun := fun n =>
    LinearEquiv.piCongrRight (fun j =>
      LinearEquiv.smulOfUnit (distinguishedCharacterPhaseHom m k h p hp hpk r hr n j))
  map_one' := by
    ext x j
    change ↑(distinguishedCharacterPhaseHom m k h p hp hpk r hr 1 j) * x j = x j
    rw [map_one (distinguishedCharacterPhaseHom m k h p hp hpk r hr)]
    simp
  map_mul' := by
    intro n n'
    ext x j
    change ↑(distinguishedCharacterPhaseHom m k h p hp hpk r hr (n * n') j) * x j =
      ↑(distinguishedCharacterPhaseHom m k h p hp hpk r hr n j) *
        (↑(distinguishedCharacterPhaseHom m k h p hp hpk r hr n' j) * x j)
    have hcoord := congrFun (map_mul (distinguishedCharacterPhaseHom m k h p hp hpk r hr) n n') j
    rw [hcoord]
    simp only [Pi.mul_apply, Units.val_mul]
    exact (mul_assoc _ _ _)

private lemma distinguishedVectorCharacterAction_apply
    (n : FirstFamilyVectorGroup m k h p hp hpk r hr) (x : Fin k → ℂ) (j : Fin k) :
    (distinguishedVectorCharacterAction m k h p hp hpk r hr (Multiplicative.ofAdd n) x) j =
      finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
        (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
        (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n) * x j := by
  change ↑(distinguishedCharacterPhaseHom m k h p hp hpk r hr (Multiplicative.ofAdd n) j) * x j =
    finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
      (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
      (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n) * x j
  rfl
private noncomputable def distinguishedCyclicShift (k : ℕ) (hk : 0 < k) :
    (Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ) :=
  LinearEquiv.piCongrLeft' ℂ (fun _ : Fin k ↦ ℂ) (firstFamilyCycleIndexEquiv k hk).symm

private lemma distinguishedCyclicShift_apply_shift (k : ℕ) (hk : 0 < k)
    (x : Fin k → ℂ) (j : Fin k) :
    distinguishedCyclicShift k hk x j = x (firstFamilyCycleIndexEquiv k hk j) := rfl

private lemma distinguishedCyclicShift_apply (k : ℕ) (hk : 0 < k)
    (x : Fin k → ℂ) (j : Fin k) :
    distinguishedCyclicShift k hk x j = x (cycleIndex k hk j) := by
  rw [distinguishedCyclicShift_apply_shift, firstFamilyCycleIndexEquiv_apply]
  rfl

private lemma distinguishedCyclicShift_pow_apply (k : ℕ) (hk : 0 < k) (q : ℕ)
    (x : Fin k → ℂ) (j : Fin k) :
    (distinguishedCyclicShift k hk ^ q) x j = x ((firstFamilyCycleIndexEquiv k hk ^ q) j) := by
  induction q generalizing x j with
  | zero => rfl
  | succ q ih =>
      rw [pow_succ']
      change distinguishedCyclicShift k hk ((distinguishedCyclicShift k hk ^ q) x) j = _
      rw [distinguishedCyclicShift_apply_shift, ih]
      simp only [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply]

private lemma distinguishedCyclicShift_period (k : ℕ) (hk : 0 < k) :
    distinguishedCyclicShift k hk ^ (k ^ 2) = 1 := by
  have hc : firstFamilyCycleIndexEquiv k hk ^ (k ^ 2) = 1 := by
    rw [pow_two, pow_mul, firstFamilyCycleIndexEquiv_period]
    simp
  ext x j
  rw [distinguishedCyclicShift_pow_apply, hc]
  rfl
private lemma distinguishedVectorCharacterAction_cyclicGenerator_intertwining
    (hk : 0 < k) (n : FirstFamilyVectorGroup m k h p hp hpk r hr) :
    distinguishedCyclicShift k hk *
        distinguishedVectorCharacterAction m k h p hp hpk r hr (Multiplicative.ofAdd n) =
      distinguishedVectorCharacterAction m k h p hp hpk r hr
        (firstFamilyCyclicAction m k h p hp hpk r hr
          (Multiplicative.ofAdd (1 : ZMod (k ^ 2))) (Multiplicative.ofAdd n)) *
        distinguishedCyclicShift k hk := by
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
      firstFamilyV m k h p hp hpk r hr (j.1 : ℤ)
          (firstFamilyCyclicAction m k h p hp hpk r hr u
            (Multiplicative.ofAdd n)).toAdd =
        firstFamilyV m k h p hp hpk r hr ((j.1 : ℤ) + 1) n := by
    simpa [huval] using
      firstFamilyV_cyclicAction_shift m k h p hp hpk r hr
        (j.1 : ℤ) u n
  have hindex (j : Fin k) :
      firstFamilyV m k h p hp hpk r hr ((j.1 : ℤ) + 1) n =
        firstFamilyV m k h p hp hpk r hr
          ((firstFamilyCycleIndexEquiv k hk j).1 : ℤ) n := by
    by_cases hwrap : j.1 + 1 = k
    · have hmod : (j.1 + 1) % k = 0 := by rw [hwrap, Nat.mod_self]
      have hperiod := congrArg (fun f => f n)
        (firstFamilyV_periodic m k h p hp hpk r hr (0 : ℤ))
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
  change (distinguishedCyclicShift k hk
      (distinguishedVectorCharacterAction m k h p hp hpk r hr
        (Multiplicative.ofAdd n) x)) j =
    (distinguishedVectorCharacterAction m k h p hp hpk r hr
      (firstFamilyCyclicAction m k h p hp hpk r hr u (Multiplicative.ofAdd n))
      (distinguishedCyclicShift k hk x)) j
  rw [← ofAdd_toAdd (firstFamilyCyclicAction m k h p hp hpk r hr u
      (Multiplicative.ofAdd n))]
  simp_rw [distinguishedCyclicShift_apply_shift,
    distinguishedVectorCharacterAction_apply]
  rw [hshift j, hindex j]
  rw [distinguishedCyclicShift_apply_shift k hk x j]

private lemma distinguishedSemidirectCompatibility_pow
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
private lemma distinguishedLinearAction_exists :
    ∃ a : FirstFamilyFiniteGroup m k h p hp hpk r hr →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)),
      (∀ (n : FirstFamilyVectorGroup m k h p hp hpk r hr) x j,
        (a (SemidirectProduct.inl (Multiplicative.ofAdd n)) x) j =
          finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr) (firstFamilyPrimeFact m k h p hp
            hpk r hr).out.pos
            (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n) * x j) ∧
      ∀ x j, (a (firstFamilyGenerator m k h p hp hpk r hr) x) j =
        x (cycleIndex k (Nat.zero_lt_of_lt h.2) j) := by
  have hk : 0 < k := Nat.lt_trans h.1 h.2
  letI : NeZero (k ^ 2) := ⟨Nat.ne_of_gt (pow_pos hk 2)⟩
  let hk' : 1 < k := by
    have hm := h.1
    have hmk := h.2
    omega
  letI : Fact (1 < k ^ 2) := ⟨by nlinarith [hk']⟩
  let u : Multiplicative (ZMod (k ^ 2)) := Multiplicative.ofAdd 1
  let T := distinguishedCyclicShift k hk
  let fn : Multiplicative (FirstFamilyVectorGroup m k h p hp hpk r hr) →*
      ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) :=
    distinguishedVectorCharacterAction m k h p hp hpk r hr
  let phi := firstFamilyCyclicAction m k h p hp hpk r hr
  let fg : Multiplicative (ZMod (k ^ 2)) →*
      ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) :=
    firstFamilyCyclicHomOfPeriod k T (distinguishedCyclicShift_period k hk)
  have huval : u.toAdd.val = 1 := by
    change (1 : ZMod (k ^ 2)).val = 1
    exact ZMod.val_one _
  have hfg_u : fg u = T := by
    rw [firstFamilyCyclicHomOfPeriod_apply k hk T
      (distinguishedCyclicShift_period k hk) u]
    rw [huval]
    simp
  have hone (n : Multiplicative (FirstFamilyVectorGroup m k h p hp hpk r hr)) :
      fg u * fn n = fn (phi u n) * fg u := by
    cases n with
    | ofAdd v =>
        rw [hfg_u]
        simpa [fn, u] using
          distinguishedVectorCharacterAction_cyclicGenerator_intertwining
            m k h p hp hpk r hr hk v
  have hpow := distinguishedSemidirectCompatibility_pow phi fn fg u hone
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
    exact distinguishedVectorCharacterAction_apply m k h p hp hpk r hr n x j
  · intro x j
    change (SemidirectProduct.lift fn fg hcompat
      (SemidirectProduct.inr u) x) j = _
    rw [SemidirectProduct.lift_inr, hfg_u]
    exact distinguishedCyclicShift_apply k hk x j


/-- For the first family's natural-number parameters, with the first
positive and strictly smaller than the second, a prime modulus
that is congruent to one modulo
the second parameter, and a unit modulo that prime whose
multiplicative order equals the second parameter, [there exists a unitary
linear representation of the resulting finite group on complex coordinate space
with continuous orbit maps, in which the vector subgroup acts diagonally by the
finite-field phases of the indexed linear functionals and the distinguished
generator cyclically shifts the coordinates](goal). -/
lemma distinguishedActionData_exists :
    ∃ R : FirstFamilyFiniteGroup m k h p hp hpk r hr →*
      (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)),
    (∀ g, star (R g) * R g = 1 ∧ R g * star (R g) = 1) ∧
    (∀ ξ, Continuous (fun g ↦ R g ξ)) ∧
    (∀ (n : FirstFamilyVectorGroup m k h p hp hpk r hr) ξ j,
      R (SemidirectProduct.inl (Multiplicative.ofAdd n)) ξ j =
        finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr) (firstFamilyPrimeFact m k h p hp
          hpk r hr).out.pos
          (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n) * ξ j) ∧
    ∀ ξ j, R (firstFamilyGenerator m k h p hp hpk r hr) ξ j =
      ξ (cycleIndex k (Nat.zero_lt_of_lt h.2) j) := by
  classical
  let hk : 0 < k := Nat.lt_trans h.1 h.2
  letI : NeZero (k ^ 2) := ⟨Nat.ne_of_gt (pow_pos hk 2)⟩
  let P := firstFamilyPrime m k h p hp hpk r hr
  letI : NeZero P := ⟨(firstFamilyPrimeFact m k h p hp hpk r hr).out.ne_zero⟩
  obtain ⟨a, hN, hGen⟩ := distinguishedLinearAction_exists m k h p hp hpk r hr
  let Q (T : (Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) : Prop :=
    ∀ ξ η, ∑ j : Fin k, inner ℂ (T ξ j) (T η j) = ∑ j : Fin k, inner ℂ (ξ j) (η j)
  have hQmul (T U : (Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) (hT : Q T) (hU : Q U) : Q (T * U) := by
    intro ξ η
    exact (hT (U ξ) (U η)).trans (hU ξ η)
  have hQpow (T : (Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) (hT : Q T) : ∀ q : ℕ, Q (T ^ q) := by
    intro q
    induction q with
    | zero => intro ξ η; rfl
    | succ q ih => rw [pow_succ]; exact hQmul _ _ ih hT
  have hPhase (u : ZMod P) :
      star (finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos u) *
        finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos u = 1 := by
    rw [finiteFieldPhase_eq_zmod_one P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos]
    let z : Circle := AddChar.zmod P 1 u
    change (starRingEnd ℂ) (z : ℂ) * (z : ℂ) = 1
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  have hQN (n : FirstFamilyVectorGroup m k h p hp hpk r hr) :
      Q (a (SemidirectProduct.inl (Multiplicative.ofAdd n))) := by
    intro ξ η
    apply Finset.sum_congr rfl
    intro j _
    rw [hN, hN]
    change inner ℂ
      ((finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
        (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n)) • ξ j)
      ((finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
        (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n)) • η j) = _
    rw [inner_smul_left, inner_smul_right, ← mul_assoc]
    change (star (finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
      (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n)) * _) * inner ℂ (ξ j) (η j) = _
    rw [hPhase, one_mul]
  have hQGen : Q (a (firstFamilyGenerator m k h p hp hpk r hr)) := by
    intro ξ η
    have hGen' (ξ : Fin k → ℂ) (j : Fin k) :
        a (firstFamilyGenerator m k h p hp hpk r hr) ξ j =
          ξ (firstFamilyCycleIndexEquiv k hk j) := by
      rw [hGen, firstFamilyCycleIndexEquiv_apply]
      rfl
    simp_rw [hGen']
    exact Equiv.sum_comp (firstFamilyCycleIndexEquiv k hk) (fun j ↦ inner ℂ (ξ j) (η j))
  have hQa (f : FirstFamilyFiniteGroup m k h p hp hpk r hr) : Q (a f) := by
    let u : Multiplicative (ZMod (k ^ 2)) := Multiplicative.ofAdd 1
    have hu : f.right = u ^ f.right.toAdd.val := by
      rw [firstFamilyMultiplicativeOfAddOne_pow]
      exact congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val f.right.toAdd).symm
    have hright : (SemidirectProduct.inr f.right : FirstFamilyFiniteGroup m k h p hp hpk r hr) =
        (firstFamilyGenerator m k h p hp hpk r hr) ^ f.right.toAdd.val := by
      change (SemidirectProduct.inr f.right : FirstFamilyFiniteGroup m k h p hp hpk r hr) =
        (SemidirectProduct.inr u) ^ f.right.toAdd.val
      rw [← map_pow]
      exact congrArg
        (fun s ↦ (SemidirectProduct.inr s : FirstFamilyFiniteGroup m k h p hp hpk r hr)) hu
    have hf : f = @Mul.mul (FirstFamilyFiniteGroup m k h p hp hpk r hr) inferInstance
        (SemidirectProduct.inl f.left)
        ((firstFamilyGenerator m k h p hp hpk r hr) ^ f.right.toAdd.val) := by
      calc
        f = @Mul.mul (FirstFamilyFiniteGroup m k h p hp hpk r hr) inferInstance
            (SemidirectProduct.inl f.left) (SemidirectProduct.inr f.right) :=
          (SemidirectProduct.inl_left_mul_inr_right f).symm
        _ = _ := congrArg (fun t : FirstFamilyFiniteGroup m k h p hp hpk r hr ↦
          @Mul.mul (FirstFamilyFiniteGroup m k h p hp hpk r hr) inferInstance
            (SemidirectProduct.inl f.left) t) hright
    have haDec : a f = a (SemidirectProduct.inl f.left) *
        (a (firstFamilyGenerator m k h p hp hpk r hr)) ^ f.right.toAdd.val := by
      exact (congrArg a hf).trans ((map_mul a _ _).trans
        (congrArg (fun T : (Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ) ↦ a (SemidirectProduct.inl f.left) * T)
          (map_pow a (firstFamilyGenerator m k h p hp hpk r hr) f.right.toAdd.val)))
    have hQresult := hQmul _ _ (hQN f.left.toAdd) (hQpow _ hQGen f.right.toAdd.val)
    exact haDec.symm ▸ hQresult
  let e : EuclideanSpace ℂ (Fin k) ≃ₗ[ℂ] (Fin k → ℂ) := WithLp.linearEquiv 2 ℂ _
  let A : FirstFamilyFiniteGroup m k h p hp hpk r hr →*
      (EuclideanSpace ℂ (Fin k) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin k)) := {
    toFun f := e.trans ((a f).trans e.symm)
    map_one' := by ext ξ j; simp [e]
    map_mul' f g := by ext ξ j; simp [e, map_mul] }
  let R : FirstFamilyFiniteGroup m k h p hp hpk r hr →*
      (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) := {
    toFun f := (A f).toLinearMap.toContinuousLinearMap
    map_one' := by
      apply ContinuousLinearMap.ext
      intro ξ
      change A 1 ξ = ξ
      rw [map_one]
      rfl
    map_mul' f g := by
      apply ContinuousLinearMap.ext
      intro ξ
      change A (f * g) ξ = A f (A g ξ)
      rw [map_mul]
      rfl }
  have hInner (f) (ξ η : EuclideanSpace ℂ (Fin k)) :
      inner ℂ (R f ξ) (R f η) = inner ℂ ξ η := by
    simpa [R, A, e, PiLp.inner_apply] using hQa f (e ξ) (e η)
  have hleft (f) : star (R f) * R f = 1 := by
    change (R f).adjoint ∘L R f = 1
    exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (R f)).mp
      ((LinearMap.norm_map_iff_inner_map_map (R f)).mpr (hInner f))
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro f
    refine ⟨hleft f, ?_⟩
    have hinv : R f * R f⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hstar : star (R f) = R f⁻¹ := by
      calc
        star (R f) = star (R f) * 1 := (mul_one _).symm
        _ = star (R f) * (R f * R f⁻¹) := by rw [hinv]
        _ = (star (R f) * R f) * R f⁻¹ := (mul_assoc _ _ _).symm
        _ = R f⁻¹ := by rw [hleft, one_mul]
    rw [hstar]
    exact hinv
  · intro ξ
    exact continuous_of_discreteTopology
  · intro n ξ j
    change a (SemidirectProduct.inl (Multiplicative.ofAdd n)) (e ξ) j = _
    exact hN n (e ξ) j
  · intro ξ j
    change a (firstFamilyGenerator m k h p hp hpk r hr) (e ξ) j = _
    exact hGen (e ξ) j


end Papers.PedersenFellMooreRanks


