module
public import Mathlib.Data.Nat.Prime.Infinite
public import Papers.PedersenFellMooreRanks.Helpers.RealizationRepresentations

/-!
# The second realization family
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


namespace Assumptions
-- @node: ass:second-family-parameter
/-- For [a natural number m](hyp:m), the [second-family parameter condition](goal) says that
m is strictly positive. -/
def second_family_parameter (m : ℕ) : Prop := 0 < m
end Assumptions

/-- [There is a prime number strictly larger than m](goal), for every natural number m. -/
lemma secondFamilyPrime_exists (m : ℕ) : ∃ k : ℕ, m < k ∧ k.Prime := by
  obtain ⟨k, hk, hprime⟩ := Nat.exists_infinite_primes (m + 1)
  exact ⟨k, (Nat.lt_succ_self m).trans_le hk, hprime⟩
/-- Given [a natural number m](hyp:m), the [chosen second-family prime](goal) is a prime
strictly larger than m. -/
noncomputable def secondFamilyPrime (m : ℕ) : ℕ := Classical.choose (secondFamilyPrime_exists m)
-- keep: Preserve the verified public secondFamilyPrime_gt interface in SecondFamily from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- [The chosen second-family prime is strictly larger than m](goal). -/
lemma secondFamilyPrime_gt (m : ℕ) : m < secondFamilyPrime m :=
  (Classical.choose_spec (secondFamilyPrime_exists m)).1
-- keep: Preserve the verified public secondFamilyPrime_prime interface in SecondFamily from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- [The chosen second-family prime is a prime number](goal). -/
lemma secondFamilyPrime_prime (m : ℕ) : (secondFamilyPrime m).Prime :=
  (Classical.choose_spec (secondFamilyPrime_exists m)).2

/-- If [m is positive](hyp:h), [k is prime](hyp:hk), and [m is less than k](hyp:hmk), then
[m and k satisfy the first-family parameter conditions: m is positive and less than k](goal). -/
lemma secondFamilyParameterProof (m k : ℕ) (h : Assumptions.second_family_parameter m)
    (hk : k.Prime) (hmk : m < k) : Assumptions.first_family_parameters m k := by
  change 0 < m ∧ m < k
  exact ⟨h, hmk⟩

-- @env: S5
variable (m : ℕ) (h : Assumptions.second_family_parameter m)
  (k : ℕ) (hk : k.Prime) (hmk : m < k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
/-- For [a natural number m](hyp:m) with [m positive](hyp:h), [a natural number k](hyp:k)
with [k prime](hyp:hk) and [m less than k](hyp:hmk), [a natural number p](hyp:p) with
[p prime](hyp:hp) and [p congruent to 1 modulo k](hyp:hpk), and [an invertible residue r
modulo p](hyp:r) of [order k](hyp:hr), the [second-family finite group](goal) is the
first-family finite group with these same parameters. -/
abbrev SecondFamilyFiniteGroup := FirstFamilyFiniteGroup m k
  (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr

/-- If m is positive, k is prime, m is less than k,
p is prime, p is congruent to 1 modulo k, and r has order k,
then [the second-family finite group acts by additive automorphisms on the product of
k-dimensional complex space and one complex coordinate, using the first-family action on
the first factor and multiplication by exp(2πi/k) raised to the cyclic coordinate of the
group element on the second factor](goal). -/
lemma secondFamilyGroupAction_exists :
    ∃ a : SecondFamilyFiniteGroup m h k hk hmk p hp hpk r hr →*
      MulAut (Multiplicative ((Fin k → ℂ) × ℂ)),
      ∀ f t, (a f t).toAdd =
        (((firstFamilyGroupAction m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr).1 f
          (Multiplicative.ofAdd t.toAdd.1)).toAdd,
        Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ f.right.toAdd.val *
          t.toAdd.2) :=
  by
    classical
    let F := SecondFamilyFiniteGroup m h k hk hmk p hp hpk r hr
    let V := Fin k → ℂ
    let : NeZero (k ^ 2) := ⟨Nat.ne_of_gt (pow_pos hk.pos 2)⟩
    let a₁ : F →* MulAut (Multiplicative V) :=
      (firstFamilyGroupAction m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr).1
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
    have hζ : ζ ^ (k ^ 2) = 1 := by
      rw [pow_two, pow_mul]
      have hz : ζ ^ k = 1 := phaseRoot_pow k hk.pos
      rw [hz, one_pow]
    let ψ : AddChar (ZMod (k ^ 2)) ℂ := AddChar.zmodChar (k ^ 2) hζ
    let ψC : AddChar (ZMod (k ^ 2)) Circle := AddChar.circleEquivComplex.symm ψ
    let q : F →* Multiplicative (ZMod (k ^ 2)) := {
      toFun f := f.right
      map_one' := rfl
      map_mul' _ _ := rfl }
    let c : F →* ℂˣ := Circle.toUnits.comp (ψC.toMonoidHom.comp q)
    have hc (f : F) : (c f : ℂ) = ζ ^ f.right.toAdd.val := by
      change (AddChar.circleEquivComplex ψC) f.right.toAdd = _
      rw [AddEquiv.apply_symm_apply]
      exact AddChar.zmodChar_apply hζ f.right.toAdd
    let T (f : F) : MulAut (Multiplicative (V × ℂ)) := {
      toFun t := Multiplicative.ofAdd
        (((a₁ f) (Multiplicative.ofAdd t.toAdd.1)).toAdd, (c f : ℂ) * t.toAdd.2)
      invFun t := Multiplicative.ofAdd
        (((a₁ f).symm (Multiplicative.ofAdd t.toAdd.1)).toAdd, ((c f)⁻¹ : ℂˣ) * t.toAdd.2)
      left_inv t := by
        change (((a₁ f).symm ((a₁ f) (Multiplicative.ofAdd t.toAdd.1))).toAdd,
          (((c f)⁻¹ : ℂˣ) : ℂ) * ((c f : ℂ) * t.toAdd.2)) = t.toAdd
        rw [MulEquiv.symm_apply_apply]
        apply Prod.ext
        · rfl
        · rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv t := by
        change (((a₁ f) ((a₁ f).symm (Multiplicative.ofAdd t.toAdd.1))).toAdd,
          (c f : ℂ) * ((((c f)⁻¹ : ℂˣ) : ℂ) * t.toAdd.2)) = t.toAdd
        rw [MulEquiv.apply_symm_apply]
        apply Prod.ext
        · rfl
        · rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      map_mul' t u := by
        change (((a₁ f) (Multiplicative.ofAdd (t.toAdd.1 + u.toAdd.1))).toAdd,
          (c f : ℂ) * (t.toAdd.2 + u.toAdd.2)) =
          ((((a₁ f) (Multiplicative.ofAdd t.toAdd.1)).toAdd +
            ((a₁ f) (Multiplicative.ofAdd u.toAdd.1)).toAdd),
            (c f : ℂ) * t.toAdd.2 + (c f : ℂ) * u.toAdd.2)
        apply Prod.ext
        · exact congrArg Multiplicative.toAdd ((a₁ f).map_mul
            (Multiplicative.ofAdd t.toAdd.1) (Multiplicative.ofAdd u.toAdd.1))
        · exact mul_add _ _ _ }
    let a : F →* MulAut (Multiplicative (V × ℂ)) := {
      toFun := T
      map_one' := by
        apply MulEquiv.ext
        intro t
        change (((a₁ 1) (Multiplicative.ofAdd t.toAdd.1)).toAdd,
          (c 1 : ℂ) * t.toAdd.2) = t.toAdd
        apply Prod.ext
        · exact congrArg Multiplicative.toAdd
            (congrArg (fun S : MulAut (Multiplicative V) ↦ S (Multiplicative.ofAdd t.toAdd.1))
              (map_one a₁))
        · simp only [map_one, Units.val_one, one_mul]
      map_mul' f g := by
        apply MulEquiv.ext
        intro t
        change (((a₁ (f * g)) (Multiplicative.ofAdd t.toAdd.1)).toAdd,
          (c (f * g) : ℂ) * t.toAdd.2) =
          (((a₁ f) ((a₁ g) (Multiplicative.ofAdd t.toAdd.1))).toAdd,
            (c f : ℂ) * ((c g : ℂ) * t.toAdd.2))
        apply Prod.ext
        · exact congrArg Multiplicative.toAdd
            (congrArg (fun S : MulAut (Multiplicative V) ↦ S (Multiplicative.ofAdd t.toAdd.1))
              (map_mul a₁ f g))
        · have hcf : (c (f * g) : ℂ) = (c f : ℂ) * (c g : ℂ) := by
            exact congrArg (fun z : ℂˣ ↦ (z : ℂ)) (map_mul c f g)
          rw [hcf, mul_assoc] }
    refine ⟨a, ?_⟩
    intro f t
    change (((a₁ f) (Multiplicative.ofAdd t.toAdd.1)).toAdd,
      (c f : ℂ) * t.toAdd.2) = _
    rw [hc]
/-- Given [a natural number m](hyp:m) with [m positive](hyp:h), [a natural number k](hyp:k)
with [k prime](hyp:hk) and [m less than k](hyp:hmk), [a natural number p](hyp:p) with
[p prime](hyp:hp) and [p congruent to 1 modulo k](hyp:hpk), and [an invertible residue r
modulo p](hyp:r) of [order k](hyp:hr), the [chosen action homomorphism](goal) acts on
complex k-space by the first-family action and rotates the added complex coordinate by
the phase determined by the group element's cyclic coordinate. -/
noncomputable def secondFamilyActionHom := Classical.choose (secondFamilyGroupAction_exists m h k
  hk hmk p hp hpk r hr)
/-- If m is positive, k is prime, m is less than k,
p is prime, p is congruent to 1 modulo k, and r has order k,
then [the transformation associated with every element f of the second-family finite group
is continuous](goal). -/
lemma secondFamilyAction_continuous (f : SecondFamilyFiniteGroup m h k hk hmk p hp hpk r hr) :
    Continuous (secondFamilyActionHom m h k hk hmk p hp hpk r hr f) := by
  let V := Fin k → ℂ
  let a₁ := (firstFamilyGroupAction m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr)
  have heq : (fun t : Multiplicative (V × ℂ) ↦
      (secondFamilyActionHom m h k hk hmk p hp hpk r hr f t).toAdd) =
      fun t ↦ (((a₁.1 f) (Multiplicative.ofAdd t.toAdd.1)).toAdd,
        Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ f.right.toAdd.val * t.toAdd.2) := by
    funext t
    exact Classical.choose_spec (secondFamilyGroupAction_exists m h k hk hmk p hp hpk r hr) f t
  change Continuous (fun t : Multiplicative (V × ℂ) ↦
    (secondFamilyActionHom m h k hk hmk p hp hpk r hr f t).toAdd)
  rw [heq]
  have hinput : Continuous (fun t : Multiplicative (V × ℂ) ↦ Multiplicative.ofAdd t.toAdd.1) :=
    continuous_fst
  have hfirst : Continuous (fun t : Multiplicative (V × ℂ) ↦
      ((a₁.1 f) (Multiplicative.ofAdd t.toAdd.1)).toAdd) :=
    continuous_toAdd.comp ((a₁.2 f).comp hinput)
  have hsecond : Continuous (fun t : Multiplicative (V × ℂ) ↦ t.toAdd.2) := continuous_snd
  exact hfirst.prodMk (continuous_const.mul hsecond)

/-- For [a natural number m](hyp:m) with [m positive](hyp:h), [a natural number k](hyp:k)
with [k prime](hyp:hk) and [m less than k](hyp:hmk), [a natural number p](hyp:p) with
[p prime](hyp:hp) and [p congruent to 1 modulo k](hyp:hpk), and [an invertible residue r
modulo p](hyp:r) of [order k](hyp:hr), the [continuous second-family action](goal) consists
of [the chosen action on complex k-space with an added complex coordinate](step:1) and
[the continuity of each of its transformations](step:2). -/
noncomputable def secondFamilyGroupAction :
    ContinuousFiniteAction (Multiplicative ((Fin k → ℂ) × ℂ))
      (SecondFamilyFiniteGroup m h k hk hmk p hp hpk r hr) :=
  ⟨secondFamilyActionHom m h k hk hmk p hp hpk r hr, secondFamilyAction_continuous m h k hk hmk p
    hp hpk r hr⟩


/-- Expansion of the finite Hermitian pairing along the coordinate basis. -/
private lemma hermitianSum_apply_linearEquiv
    (L : (Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) (x t : Fin k → ℂ) :
    (∑ j : Fin k, star (L x j) * t j) =
      ∑ i : Fin k, star (x i) * (∑ j : Fin k, star (L (Pi.single i 1) j) * t j) := by
  classical
  have hx : x = ∑ i : Fin k, x i • Pi.single i 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hLx : L x = ∑ i : Fin k, x i • L (Pi.single i 1) := by
    calc
      L x = L (∑ i : Fin k, x i • Pi.single i 1) := congrArg L hx
      _ = _ := by simp
  rw [hLx]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
private lemma secondFamilyPhase_inv
    (f : SecondFamilyFiniteGroup m h k hk hmk p hp hpk r hr) :
    Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ f⁻¹.right.toAdd.val =
      star (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ f.right.toAdd.val) := by
  let F := SecondFamilyFiniteGroup m h k hk hmk p hp hpk r hr
  let : NeZero (k ^ 2) := ⟨Nat.ne_of_gt (pow_pos hk.pos 2)⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
  have hζ : ζ ^ (k ^ 2) = 1 := by
    rw [pow_two, pow_mul]
    have hz : ζ ^ k = 1 := phaseRoot_pow k hk.pos
    rw [hz, one_pow]
  let ψ : AddChar (ZMod (k ^ 2)) ℂ := AddChar.zmodChar (k ^ 2) hζ
  let ψC : AddChar (ZMod (k ^ 2)) Circle := AddChar.circleEquivComplex.symm ψ
  let q : F →* Multiplicative (ZMod (k ^ 2)) := {
    toFun f := f.right
    map_one' := rfl
    map_mul' _ _ := rfl }
  let c : F →* Circle := ψC.toMonoidHom.comp q
  have hc (g : F) : (c g : ℂ) = ζ ^ g.right.toAdd.val := by
    change (AddChar.circleEquivComplex ψC) g.right.toAdd = _
    rw [AddEquiv.apply_symm_apply]
    exact AddChar.zmodChar_apply hζ g.right.toAdd
  change ζ ^ f⁻¹.right.toAdd.val = star (ζ ^ f.right.toAdd.val)
  rw [← hc, map_inv, Circle.coe_inv_eq_conj, hc]
  rfl
/-- If m is positive, k is prime, m is less than k,
p is prime, p is congruent to 1 modulo k, and r has order k,
then [evaluating the product character at t after transforming x by the first-family action
and rotating its added coordinate by the phase of f gives the same value as evaluating the
character of x at the inverse second-family transform of t](goal). Here the product character
combines the character of complex k-space with exp(i Re(conjugate(x₂)t₂)). -/
lemma secondFamilyAction_hermitianCharacter
    (f : SecondFamilyFiniteGroup m h k hk hmk p hp hpk r hr)
    (x t : (Fin k → ℂ) × ℂ) : -- @realizes w(second complex character coordinate of x)
    let χ (x t : (Fin k → ℂ) × ℂ) : ℂ :=
      (complexCharacterIdentification k x.1 (Multiplicative.ofAdd t.1) : ℂ) *
        Complex.exp (Complex.I * (star x.2 * t.2).re)
    let hFirst := secondFamilyParameterProof m k h hk hmk
    let phase := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ f.right.toAdd.val
    χ ((firstFamilyAction m k hFirst p hp hpk r hr f) x.1, phase * x.2) t =
      χ x ((secondFamilyGroupAction m h k hk hmk p hp hpk r hr).1 f⁻¹
        (Multiplicative.ofAdd t)).toAdd := by
  classical
  let F := SecondFamilyFiniteGroup m h k hk hmk p hp hpk r hr
  let a := firstFamilyAction m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr
  let b := (firstFamilyGroupAction m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr).1
  let γ (g : F) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ g.right.toAdd.val
  have hpair : (∑ j : Fin k, star (a f x.1 j) * t.1 j) =
      ∑ i : Fin k, star (x.1 i) * (b f⁻¹ (Multiplicative.ofAdd t.1)).toAdd i := by
    rw [hermitianSum_apply_linearEquiv]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    symm
    calc
      _ = ∑ j : Fin k, star ((a ((f⁻¹ : F)⁻¹)) (Pi.single i 1) j) * t.1 j :=
        Classical.choose_spec (inverseAdjointAction_exists k F a) f⁻¹ t.1 i
      _ = _ := congrArg (fun g : F ↦ ∑ j : Fin k,
        star ((a g) (Pi.single i 1) j) * t.1 j) (inv_inv (f : F))
  have hchar : (complexCharacterIdentification k (a f x.1) (Multiplicative.ofAdd t.1) : ℂ) =
      (complexCharacterIdentification k x.1 (b f⁻¹ (Multiplicative.ofAdd t.1)) : ℂ) := by
    calc
      _ = Complex.exp (Complex.I * (∑ j : Fin k, star (a f x.1 j) * t.1 j).re) :=
        Classical.choose_spec (complexCharacters_exists k) (a f x.1) t.1
      _ = Complex.exp (Complex.I * (∑ i : Fin k,
          star (x.1 i) * (b f⁻¹ (Multiplicative.ofAdd t.1)).toAdd i).re) :=
        congrArg (fun z : ℂ ↦ Complex.exp (Complex.I * z.re)) hpair
      _ = _ := (Classical.choose_spec (complexCharacters_exists k) x.1
        (b f⁻¹ (Multiplicative.ofAdd t.1)).toAdd).symm
  have hscalar : star (γ f * x.2) * t.2 = star x.2 * (γ f⁻¹ * t.2) := by
    have hγ : γ f⁻¹ = star (γ f) := secondFamilyPhase_inv m h k hk hmk p hp hpk r hr f
    rw [hγ]
    simp only [star_mul]
    ring
  let χ (x t : (Fin k → ℂ) × ℂ) : ℂ :=
    (complexCharacterIdentification k x.1 (Multiplicative.ofAdd t.1) : ℂ) *
      Complex.exp (Complex.I * (star x.2 * t.2).re)
  have hout : ((secondFamilyGroupAction m h k hk hmk p hp hpk r hr).1 f⁻¹
      (Multiplicative.ofAdd t)).toAdd =
      ((b f⁻¹ (Multiplicative.ofAdd t.1)).toAdd, γ f⁻¹ * t.2) :=
    Classical.choose_spec (secondFamilyGroupAction_exists m h k hk hmk p hp hpk r hr)
      f⁻¹ (Multiplicative.ofAdd t)
  change χ (a f x.1, γ f * x.2) t = χ x _
  calc
    _ = χ x ((b f⁻¹ (Multiplicative.ofAdd t.1)).toAdd, γ f⁻¹ * t.2) :=
      congrArg₂ (fun u v : ℂ ↦ u * v) hchar
        (congrArg (fun z : ℂ ↦ Complex.exp (Complex.I * z.re)) hscalar)
    _ = _ := (congrArg (χ x) hout).symm

-- @node: def:second-family
/-- Given [a natural number m](hyp:m) with [m positive](hyp:h), [a natural number k](hyp:k)
with [k prime](hyp:hk) and [m less than k](hyp:hmk), [a natural number p](hyp:p) with
[p prime](hyp:hp) and [p congruent to 1 modulo k](hyp:hpk), and [an invertible residue r
modulo p](hyp:r) of [order k](hyp:hr), the [second-family group](goal) is the semidirect
product of the additive group of complex k-space with one added complex coordinate and
the second-family finite group, using the continuous second-family action. -/
noncomputable def secondFamilyGroup :=
  SemidirectGroup (Multiplicative ((Fin k → ℂ) × ℂ))
    (SecondFamilyFiniteGroup m h k hk hmk p hp hpk r hr) (secondFamilyGroupAction m h k hk hmk p
      hp hpk r hr)
    -- @realizes B_m(actual extended semidirect product)

/-- For [a natural number m](hyp:m) with [m positive](hyp:h), [a natural number k](hyp:k)
with [k prime](hyp:hk) and [m less than k](hyp:hmk), [a natural number p](hyp:p) with
[p prime](hyp:hp) and [p congruent to 1 modulo k](hyp:hpk), and [an invertible residue r
modulo p](hyp:r) of [order k](hyp:hr), the [group structure on the second-family group](goal)
is inherited from its semidirect product construction. -/
noncomputable instance secondFamilyGroupGroup : Group (secondFamilyGroup m h k hk hmk p hp hpk r
  hr) :=
  inferInstanceAs (Group (SemidirectGroup _ _ (secondFamilyGroupAction m h k hk hmk p hp hpk r hr)))
/-- For [a natural number m](hyp:m) with [m positive](hyp:h), [a natural number k](hyp:k)
with [k prime](hyp:hk) and [m less than k](hyp:hmk), [a natural number p](hyp:p) with
[p prime](hyp:hp) and [p congruent to 1 modulo k](hyp:hpk), and [an invertible residue r
modulo p](hyp:r) of [order k](hyp:hr), the [topology on the second-family group](goal)
is the topology of its semidirect product. -/
noncomputable instance secondFamilyGroupTopology : TopologicalSpace (secondFamilyGroup m h k hk
  hmk p hp hpk r hr) :=
  inferInstanceAs (TopologicalSpace (SemidirectGroup _ _ (secondFamilyGroupAction m h k hk hmk p
    hp hpk r hr)))
/-- Given [a natural number m](hyp:m) with [m positive](hyp:h), [a natural number k](hyp:k)
with [k prime](hyp:hk) and [m less than k](hyp:hmk), [a natural number p](hyp:p) with
[p prime](hyp:hp) and [p congruent to 1 modulo k](hyp:hpk), and [an invertible residue r
modulo p](hyp:r) of [order k](hyp:hr), the [second-family group has continuous multiplication
and inversion](goal), as inherited from the semidirect product. -/
noncomputable instance secondFamilyGroupIsTopological : IsTopologicalGroup (secondFamilyGroup m h
  k hk hmk p hp hpk r hr) :=
  inferInstanceAs (IsTopologicalGroup (SemidirectGroup _ _ (secondFamilyGroupAction m h k hk hmk p
    hp hpk r hr)))
/-- For [a natural number m](hyp:m) with [m positive](hyp:h), [a natural number k](hyp:k)
with [k prime](hyp:hk) and [m less than k](hyp:hmk), [a natural number p](hyp:p) with
[p prime](hyp:hp) and [p congruent to 1 modulo k](hyp:hpk), and [an invertible residue r
modulo p](hyp:r) of [order k](hyp:hr), the [second-family group is locally compact](goal),
with the structure inherited from its semidirect product. -/
noncomputable instance secondFamilyGroupLocallyCompact : LocallyCompactSpace (secondFamilyGroup m
  h k hk hmk p hp hpk r hr) :=
  inferInstanceAs (LocallyCompactSpace (SemidirectGroup _ _ (secondFamilyGroupAction m h k hk hmk
    p hp hpk r hr)))
/-- Given [a natural number m](hyp:m) with [m positive](hyp:h), [a natural number k](hyp:k)
with [k prime](hyp:hk) and [m less than k](hyp:hmk), [a natural number p](hyp:p) with
[p prime](hyp:hp) and [p congruent to 1 modulo k](hyp:hpk), and [an invertible residue r
modulo p](hyp:r) of [order k](hyp:hr), the [second-family group is Hausdorff: distinct points
have disjoint neighborhoods](goal), as in its semidirect product construction. -/
noncomputable instance secondFamilyGroupHausdorff : T2Space (secondFamilyGroup m h k hk hmk p hp
  hpk r hr) :=
  inferInstanceAs (T2Space (SemidirectGroup _ _ (secondFamilyGroupAction m h k hk hmk p hp hpk r
    hr)))
/-- For [a natural number m](hyp:m) with [m positive](hyp:h), [a natural number k](hyp:k)
with [k prime](hyp:hk) and [m less than k](hyp:hmk), [a natural number p](hyp:p) with
[p prime](hyp:hp) and [p congruent to 1 modulo k](hyp:hpk), and [an invertible residue r
modulo p](hyp:r) of [order k](hyp:hr), the [second-family group has a countable basis of
open sets](goal), inherited from its semidirect product topology. -/
noncomputable instance secondFamilyGroupSecondCountable : SecondCountableTopology
  (secondFamilyGroup m h k hk hmk p hp hpk r hr) :=
  inferInstanceAs (SecondCountableTopology (SemidirectGroup _ _ (secondFamilyGroupAction m h k hk
    hmk p hp hpk r hr)))


end Papers.PedersenFellMooreRanks







