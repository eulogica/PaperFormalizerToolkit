module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyAction
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Irreducibility of the distinguished monomial action

A closed invariant subspace has an orthogonal projection commuting with the unitary action.
Separation of its diagonal characters makes the projection diagonal; the cyclic shift makes its
diagonal constant, so idempotence gives zero or identity. The finite-field V-characters are
separated
by evaluating at the first coordinate, using the prescribed root order and the faithful phase.
-/

@[expose] public section
namespace Papers.PedersenFellMooreRanks
open Set
universe u

private lemma monomialInvariantSubmodule_eq_bot_or_top
    {K : Type u} [Group K] (k : ℕ) (hk : 0 < k)
    (R : K →* (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)))
    (hunit : ∀ g, star (R g) * R g = 1 ∧ R g * star (R g) = 1)
    {A : Type*} (d : A → K) (χ : Fin k → A → ℂ)
    (hsep : ∀ i j, i ≠ j → ∃ a, χ i a ≠ χ j a)
    (hdiag : ∀ a ξ j, R (d a) ξ j = χ j a * ξ j)
    (s : K) (hshift : ∀ ξ j, R s ξ j = ξ (firstFamilyCycleIndexEquiv k hk j))
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin k)))
    (hclosed : IsClosed (V : Set (EuclideanSpace ℂ (Fin k))))
    (hInv : ∀ g ξ, ξ ∈ V → R g ξ ∈ V) : V = ⊥ ∨ V = ⊤ := by
  classical
  letI : CompleteSpace V := hclosed.completeSpace_coe
  let E := EuclideanSpace ℂ (Fin k)
  let P : E →L[ℂ] E := V.starProjection
  let b : Fin k → E := fun j ↦ EuclideanSpace.single j 1
  let e := firstFamilyCycleIndexEquiv k hk
  let j₀ : Fin k := ⟨0, hk⟩
  let p : Fin k → ℂ := fun j ↦ P (b j) j
  have hsmul (c : ℂ) (ξ : E) (i : Fin k) : (c • ξ) i = c * ξ i := rfl
  have hbSingle (j i : Fin k) : b j i = if i = j then 1 else 0 := by
    change Pi.single (M := fun _ : Fin k ↦ ℂ) j (1 : ℂ) i = _
    simp [Pi.single_apply]
  have hmap (g : K) : V.map (R g).toLinearMap = V := by
    apply le_antisymm
    · rintro ξ ⟨η, hη, rfl⟩
      exact hInv g η hη
    · intro ξ hξ
      refine ⟨R g⁻¹ ξ, hInv g⁻¹ ξ hξ, ?_⟩
      change (R g * R g⁻¹) ξ = ξ
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
  have hComm (g : K) (ξ : E) : R g (P ξ) = P (R g ξ) := by
    let L : E →ₗᵢ[ℂ] E := {
      toLinearMap := (R g).toLinearMap
      norm_map' := ContinuousLinearMap.norm_map_of_mem_unitary (hunit g) }
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hInv g (P ξ) (V.starProjection_apply_mem ξ))
    intro η hη
    have hginv : R g (R g⁻¹ η) = η := by
      change (R g * R g⁻¹) η = η
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    calc
      inner ℂ (R g ξ - R g (P ξ)) η =
          inner ℂ (L (ξ - P ξ)) (L (R g⁻¹ η)) := by
        change inner ℂ (R g ξ - R g (P ξ)) η =
          inner ℂ (R g (ξ - P ξ)) (R g (R g⁻¹ η))
        rw [map_sub, hginv]
      _ = inner ℂ (ξ - P ξ) (R g⁻¹ η) := L.inner_map_map _ _
      _ = 0 := V.starProjection_inner_eq_zero ξ (R g⁻¹ η) (hInv g⁻¹ η hη)
  have hDbasis (a : A) (j : Fin k) : R (d a) (b j) = χ j a • b j := by
    ext i
    rw [hdiag]
    by_cases hij : i = j
    · subst i
      simp [hsmul, hbSingle]
    · simp [hsmul, hbSingle, hij]
  have hOff (i j : Fin k) (hij : i ≠ j) : P (b j) i = 0 := by
    obtain ⟨a, ha⟩ := hsep i j hij
    have h := congrArg (fun ξ : E ↦ ξ i) (hComm (d a) (b j))
    have hcoef : χ i a * P (b j) i = χ j a * P (b j) i := by
      change (R (d a) (P (b j))) i = P (R (d a) (b j)) i at h
      simpa only [hdiag, hDbasis, map_smul, hsmul] using h
    by_contra hne
    exact ha (mul_right_cancel₀ hne hcoef)
  have hSbasis (i : Fin k) : R s (b (e i)) = b i := by
    ext j
    rw [hshift]
    simp [b, PiLp.single_apply, e, (firstFamilyCycleIndexEquiv k hk).injective.eq_iff]
  have hstep (i : Fin k) : p (e i) = p i := by
    have h := congrArg (fun ξ : E ↦ ξ i) (hComm s (b (e i)))
    change (R s (P (b (e i)))) i = P (R s (b (e i))) i at h
    rw [hshift, hSbasis] at h
    exact h
  have hconst (j : Fin k) : p j = p j₀ := by
    have hNat : ∀ (n : ℕ) (hn : n < k), p ⟨n, hn⟩ = p j₀ := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
          intro hnk
          have hn : n < k := Nat.lt_of_succ_lt hnk
          have he : e ⟨n, hn⟩ = (⟨n + 1, hnk⟩ : Fin k) := by
            apply Fin.ext
            change (firstFamilyCycleIndexEquiv k hk ⟨n, hn⟩).1 = n + 1
            rw [firstFamilyCycleIndexEquiv_apply]
            exact Nat.mod_eq_of_lt hnk
          have hs := hstep ⟨n, hn⟩
          rw [he] at hs
          exact hs.trans (ih hn)
    exact hNat j.1 j.2
  have hPscalar : P = p j₀ • (1 : E →L[ℂ] E) := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin k) ℂ).toBasis.ext
    intro j
    change P ((EuclideanSpace.basisFun (Fin k) ℂ) j) =
      (p j₀ • (1 : E →L[ℂ] E)) ((EuclideanSpace.basisFun (Fin k) ℂ) j)
    rw [EuclideanSpace.basisFun_apply]
    ext i
    change P (b j) i = p j₀ * b j i
    by_cases hij : i = j
    · subst i
      simpa [p, b, PiLp.single_apply] using hconst j
    · simpa [b, PiLp.single_apply, hij] using hOff i j hij
  have hp : p j₀ * p j₀ = p j₀ := by
    have h : P * P = P := V.isIdempotentElem_starProjection
    have hval := congrArg (fun T : E →L[ℂ] E ↦ T (b j₀) j₀) h
    rw [hPscalar] at hval
    simpa [hsmul, hbSingle, smul_smul] using hval
  have hpCases : p j₀ = 0 ∨ p j₀ = 1 := by
    have hz : p j₀ * (p j₀ - 1) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
    rcases mul_eq_zero.mp hz with hzero | hone
    · exact Or.inl hzero
    · exact Or.inr (sub_eq_zero.mp hone)
  rcases hpCases with hzero | hone
  · left
    have hPzero : V.starProjection = 0 := by
      change P = 0
      calc
        P = p j₀ • (1 : E →L[ℂ] E) := hPscalar
        _ = 0 := by rw [hzero]; exact zero_smul ℂ (1 : E →L[ℂ] E)
    calc
      V = V.starProjection.range := (V.range_starProjection).symm
      _ = ⊥ := by rw [hPzero]; simp
  · right
    apply top_le_iff.mp
    intro ξ _
    apply V.starProjection_eq_self_iff.mp
    have hPone : V.starProjection = 1 := by
      change P = 1
      calc
        P = p j₀ • (1 : E →L[ℂ] E) := hPscalar
        _ = 1 := by rw [hone]; exact one_smul ℂ (1 : E →L[ℂ] E)
    rw [hPone]
    rfl

private lemma finiteFieldPhase_injective (p : ℕ) (hp : p.Prime) :
    Function.Injective (finiteFieldPhase p hp.pos) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  apply AddChar.injective_iff.mpr
  intro u hu
  have hroot : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) p := by
    exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hprimitive : AddChar.IsPrimitive (finiteFieldPhase p hp.pos) := by
    change AddChar.IsPrimitive (AddChar.zmodChar p (phaseRoot_pow p hp.pos))
    exact AddChar.zmodChar_primitive_of_primitive_root p hroot
  exact (AddChar.IsPrimitive.zmod_char_eq_one_iff p hprimitive u).mp hu

variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)

/-- For the first family's natural-number parameters, with the first
positive and strictly smaller than the second, a prime modulus
that is congruent to one modulo
the second parameter, and a unit modulo that prime whose
multiplicative order equals the second parameter, consider [a linear
representation of the resulting finite group on complex coordinate space](hyp:R).
If [every group element acts unitarily](hyp:hunit), [the vector subgroup acts
diagonally by the finite-field phases of the indexed linear functionals](hyp:hdiag),
and [the distinguished generator cyclically shifts the coordinates](hyp:hshift),
then [the space is nonzero and every closed invariant linear subspace is either
zero or the whole space](goal). -/
lemma distinguishedActionData_irreducible
    (R : FirstFamilyFiniteGroup m k h p hp hpk r hr →*
      (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)))
    (hunit : ∀ g, star (R g) * R g = 1 ∧ R g * star (R g) = 1)
    (hdiag : ∀ (n : FirstFamilyVectorGroup m k h p hp hpk r hr) ξ j,
      R (SemidirectProduct.inl (Multiplicative.ofAdd n)) ξ j =
        finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr)
          (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
          (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n) * ξ j)
    (hshift : ∀ ξ j, R (firstFamilyGenerator m k h p hp hpk r hr) ξ j =
      ξ (cycleIndex k (Nat.zero_lt_of_lt h.2) j)) :
    Nontrivial (EuclideanSpace ℂ (Fin k)) ∧
      ∀ V : Submodule ℂ (EuclideanSpace ℂ (Fin k)),
        IsClosed (V : Set (EuclideanSpace ℂ (Fin k))) →
        (∀ g ξ, ξ ∈ V → R g ξ ∈ V) → V = ⊥ ∨ V = ⊤ := by
  classical
  let hk : 0 < k := Nat.lt_trans h.1 h.2
  let P := firstFamilyPrime m k h p hp hpk r hr
  let N := FirstFamilyVectorGroup m k h p hp hpk r hr
  let n₀ : N := Pi.single (M := fun _ : Fin m ↦ ZMod P) ⟨0, h.1⟩ 1
  let χ : Fin k → N → ℂ := fun j n ↦
    finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
      (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n)
  have hcoeff (j : Fin k) : firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n₀ =
      ((firstFamilyRoot m k h p hp hpk r hr ^ (j.1 : ℤ) : (ZMod P)ˣ) : ZMod P) := by
    simp [firstFamilyV, n₀, Pi.single_apply]
  have hVdistinct (i j : Fin k) (hij : i ≠ j) :
      firstFamilyV m k h p hp hpk r hr (i.1 : ℤ) n₀ ≠
        firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n₀ := by
    intro heq
    rw [hcoeff, hcoeff] at heq
    have hUnits : firstFamilyRoot m k h p hp hpk r hr ^ (i.1 : ℤ) =
        firstFamilyRoot m k h p hp hpk r hr ^ (j.1 : ℤ) := Units.ext heq
    have hPow : firstFamilyRoot m k h p hp hpk r hr ^ i.1 =
        firstFamilyRoot m k h p hp hpk r hr ^ j.1 := by
      simpa only [zpow_natCast] using hUnits
    have hOrder : orderOf (firstFamilyRoot m k h p hp hpk r hr) = k := by
      change orderOf r = k
      exact hr
    have hi : i.1 < orderOf (firstFamilyRoot m k h p hp hpk r hr) := by
      simpa only [hOrder] using i.2
    have hj : j.1 < orderOf (firstFamilyRoot m k h p hp hpk r hr) := by
      simpa only [hOrder] using j.2
    exact hij (Fin.ext (pow_injOn_Iio_orderOf hi hj hPow))
  have hsep (i j : Fin k) (hij : i ≠ j) : ∃ n : N, χ i n ≠ χ j n := by
    refine ⟨n₀, ?_⟩
    intro heq
    exact hVdistinct i j hij ((finiteFieldPhase_injective P
      (firstFamilyPrimeFact m k h p hp hpk r hr).out) heq)
  have hshift' (ξ : EuclideanSpace ℂ (Fin k)) (j : Fin k) :
      R (firstFamilyGenerator m k h p hp hpk r hr) ξ j =
        ξ (firstFamilyCycleIndexEquiv k hk j) := by
    rw [hshift, firstFamilyCycleIndexEquiv_apply]
    rfl
  constructor
  · letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    infer_instance
  · intro V hclosed hInv
    exact monomialInvariantSubmodule_eq_bot_or_top k hk R hunit
      (fun n : N ↦ (SemidirectProduct.inl (Multiplicative.ofAdd n) :
        FirstFamilyFiniteGroup m k h p hp hpk r hr)) χ hsep hdiag
      (firstFamilyGenerator m k h p hp hpk r hr) hshift' V hclosed hInv
end Papers.PedersenFellMooreRanks
