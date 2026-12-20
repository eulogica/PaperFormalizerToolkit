module

public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Papers.DixmierSpectra260926319v2.Certificate.CrossedPointOrbitDetection
public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularDiagonal
public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularShifts

/-!
# The commutant of the regular point generators

At a free point, diagonal operators determine the support of the image of
the identity basis vector under any commuting operator. Left translations
then determine the operator on every basis vector, and the ℓ² sum extends
the conclusion to every vector.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [CompactSpace X]

/-- The left shift translates each single-coordinate vector by left multiplication. -/
theorem regularPointLeftShift_apply_single [DecidableEq Γ] (g t : Γ) (a : ℂ) :
    regularPointLeftShift Γ g (lp.single 2 t a : CrossedPointL2 Γ) =
      lp.single 2 (g * t) a := by
  apply lp.ext
  funext r
  change regularPointLeftShift Γ g (lp.single 2 t a) r =
    (lp.single 2 (g * t) a : CrossedPointL2 Γ) r
  rw [regularPointLeftShift_apply]
  by_cases hr : r = g * t
  · subst r
    rw [inv_mul_cancel_left, lp.single_apply_self (E := fun _ : Γ => ℂ),
      lp.single_apply_self (E := fun _ : Γ => ℂ)]
  · have ht : g⁻¹ * r ≠ t := by
      intro heq
      apply hr
      calc
        r = g * (g⁻¹ * r) := (mul_inv_cancel_left g r).symm
        _ = g * t := congrArg (g * ·) heq
    rw [lp.single_apply_ne (E := fun _ : Γ => ℂ) 2 t a ht,
      lp.single_apply_ne (E := fun _ : Γ => ℂ) 2 (g * t) a hr]

/-- The identity basis vector is an eigenvector for a diagonal-commuting operator at a free point. -/
theorem exists_regularPointDiagonal_commutant_single_one [T1Space X] [NormalSpace X]
    [DecidableEq Γ] (x : X) (hfree : ∀ t : Γ, t • x = x → t = 1)
    (T : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ)
    (hDiagonal : ∀ f : C(X, ℂ), Commute T (regularPointDiagonal x f)) :
    ∃ c : ℂ, T (lp.single 2 (1 : Γ) (1 : ℂ)) =
      c • (lp.single 2 (1 : Γ) (1 : ℂ) : CrossedPointL2 Γ) := by
  classical
  let δ : CrossedPointL2 Γ := lp.single 2 (1 : Γ) (1 : ℂ)
  have hEigen (f : C(X, ℂ)) : regularPointDiagonal x f (T δ) = f x • T δ := by
    have hCommute := congrArg (fun A : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ ↦ A δ)
      (hDiagonal f).eq
    change T (regularPointDiagonal x f δ) = regularPointDiagonal x f (T δ) at hCommute
    have hδ : regularPointDiagonal x f δ = f x • δ := by
      change regularPointDiagonal x f (lp.single 2 (1 : Γ) (1 : ℂ)) = f x • δ
      rw [regularPointDiagonal_apply_single, one_smul]
    rw [← hCommute, hδ, map_smul]
  have hzero (t : Γ) (ht : t ≠ 1) : T δ t = 0 := by
    by_contra hne
    apply ht
    apply hfree
    apply eq_of_all_complexContinuousMap_apply_eq
    intro f
    apply mul_right_cancel₀ hne
    calc
      f (t • x) * T δ t = regularPointDiagonal x f (T δ) t :=
        (regularPointDiagonal_apply x f (T δ) t).symm
      _ = f x * T δ t := by
        rw [hEigen f, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  let c : ℂ := T δ (1 : Γ)
  refine ⟨c, ?_⟩
  apply lp.ext
  funext t
  change T δ t = (c • δ) t
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases ht : t = 1
  · subst t
    have hδ : δ (1 : Γ) = 1 := lp.single_apply_self (E := fun _ : Γ => ℂ) 2 (1 : Γ) (1 : ℂ)
    rw [hδ, mul_one]
  · have hδ : δ t = 0 := lp.single_apply_ne (E := fun _ : Γ => ℂ) 2 (1 : Γ) (1 : ℂ) ht
    rw [hzero t ht, hδ, mul_zero]

/-- At a free point, every operator commuting with the diagonal and shift operators is scalar. -/
theorem exists_scalar_of_regularPoint_commutes [T1Space X] [NormalSpace X]
    (x : X) (hfree : ∀ t : Γ, t • x = x → t = 1)
    (T : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ)
    (hDiagonal : ∀ f : C(X, ℂ), Commute T (regularPointDiagonal x f))
    (hShift : ∀ t : Γ,
      Commute T (regularPointLeftShift Γ t).toContinuousLinearEquiv.toContinuousLinearMap) :
    ∃ c : ℂ, T = c • (1 : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ) := by
  classical
  let δ : CrossedPointL2 Γ := lp.single 2 (1 : Γ) (1 : ℂ)
  obtain ⟨c, hc⟩ := exists_regularPointDiagonal_commutant_single_one x hfree T hDiagonal
  change T δ = c • δ at hc
  let S : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ := c • 1
  refine ⟨c, show T = S from ?_⟩
  have hBasis (t : Γ) : T (lp.single 2 t (1 : ℂ)) = S (lp.single 2 t (1 : ℂ)) := by
    let U := regularPointLeftShift Γ t
    have hTranslate : U δ = lp.single 2 t (1 : ℂ) := by
      change regularPointLeftShift Γ t (lp.single 2 (1 : Γ) (1 : ℂ)) =
        lp.single 2 t (1 : ℂ)
      rw [regularPointLeftShift_apply_single, mul_one]
    have hCommute := congrArg (fun A : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ ↦ A δ)
      (hShift t).eq
    change T (U δ) = U (T δ) at hCommute
    rw [← hTranslate, hCommute]
    change U (T δ) = c • U δ
    rw [hc, map_smul]
  have hSingle (t : Γ) (z : ℂ) :
      T (lp.single 2 t z) = S (lp.single 2 t z) := by
    have hscale : (lp.single 2 t z : CrossedPointL2 Γ) =
        z • (lp.single 2 t (1 : ℂ) : CrossedPointL2 Γ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    calc
      T (lp.single 2 t z) = z • T (lp.single 2 t (1 : ℂ)) := by rw [hscale, map_smul]
      _ = z • S (lp.single 2 t (1 : ℂ)) := by rw [hBasis]
      _ = S (lp.single 2 t z) := by rw [hscale, map_smul]
  apply ContinuousLinearMap.ext
  intro v
  have hSum := lp.hasSum_single (p := 2) (by simp) v
  calc
    T v = ∑' t : Γ, T (lp.single 2 t (v t)) := (hSum.mapL T).tsum_eq.symm
    _ = ∑' t : Γ, S (lp.single 2 t (v t)) := tsum_congr fun t ↦ hSingle t (v t)
    _ = S v := (hSum.mapL S).tsum_eq

end Papers.DixmierSpectra260926319v2.Certificate
