module
public import Papers.PedersenFellMooreRanks.Helpers.External.OAI.RealCharacters
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Complex finite-coordinate Pontryagin characters

The character homeomorphism is constructed from the real-character classification.
Real and imaginary coordinate restrictions recover every frequency. Compact-open continuity
and the sigma-compact group open mapping theorem give the full homeomorphism, including k = 0.
-/

@[expose] public section
namespace Papers.PedersenFellMooreRanks
open scoped BigOperators
private noncomputable def coordinateComplexCharacter (k : ℕ) (x : Fin k → ℂ) :
    PontryaginDual (Multiplicative (Fin k → ℂ)) where
  toFun t := Circle.exp ((∑ i : Fin k, star (x i) * t.toAdd i).re)
  map_one' := by simp
  map_mul' t u := by
    change Circle.exp ((∑ i : Fin k, star (x i) * (t.toAdd i + u.toAdd i)).re) = _
    simp only [mul_add, Finset.sum_add_distrib, Complex.add_re, Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp <|
    Complex.continuous_re.comp (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp continuous_toAdd))

private noncomputable def coordinateComplexCharacterHom (k : ℕ) :
    Multiplicative (Fin k → ℂ) →* PontryaginDual (Multiplicative (Fin k → ℂ)) where
  toFun x := coordinateComplexCharacter k x.toAdd
  map_one' := by
    apply PontryaginDual.ext
    intro t
    change Circle.exp ((∑ i : Fin k, star (0 : ℂ) * t.toAdd i).re) = 1
    simp
  map_mul' x y := by
    apply PontryaginDual.ext
    intro t
    change Circle.exp ((∑ i : Fin k, star (x.toAdd i + y.toAdd i) * t.toAdd i).re) =
      Circle.exp ((∑ i : Fin k, star (x.toAdd i) * t.toAdd i).re) *
      Circle.exp ((∑ i : Fin k, star (y.toAdd i) * t.toAdd i).re)
    simp only [star_add, add_mul, Finset.sum_add_distrib, Complex.add_re, Circle.exp_add]

private lemma coordinateComplexCharacter_continuous (k : ℕ) :
    Continuous (coordinateComplexCharacterHom k) := by
  apply ContinuousMonoidHom.continuous_of_continuous_uncurry
  change Continuous (fun z : Multiplicative (Fin k → ℂ) × Multiplicative (Fin k → ℂ) ↦
    Circle.exp ((∑ i : Fin k, star (z.1.toAdd i) * z.2.toAdd i).re))
  apply Circle.exp.continuous.comp
  apply Complex.continuous_re.comp
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (((continuous_apply i).comp (continuous_toAdd.comp continuous_fst)).star).mul
      ((continuous_apply i).comp (continuous_toAdd.comp continuous_snd))

private lemma realFrequency_injective {a b : ℝ}
    (h : ∀ t : ℝ, Circle.exp (a * t) = Circle.exp (b * t)) : a = b := by
  by_contra hab
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  have he : Circle.exp ((a-b) * (Real.pi / (a-b))) = 1 := by
    rw [sub_mul, Circle.exp_sub, h]
    exact div_self' _
  have hπ : (a-b) * (Real.pi / (a-b)) = Real.pi := by field_simp
  rw [hπ] at he
  have he' := congrArg (fun z : Circle ↦ (z : ℂ)) he
  have hp : (Circle.exp Real.pi : ℂ) = -1 := by
    rw [Circle.coe_exp]
    exact Complex.exp_pi_mul_I
  rw [hp, Circle.coe_one] at he'
  norm_num at he'




private lemma coordinateComplexCharacter_injective (k : ℕ) :
    Function.Injective (coordinateComplexCharacterHom k) := by
  classical
  intro x y hxy
  apply Multiplicative.toAdd.injective
  funext i
  apply Complex.ext
  · apply realFrequency_injective
    intro s
    have hs := congrArg (fun χ : PontryaginDual (Multiplicative (Fin k → ℂ)) ↦
      χ (Multiplicative.ofAdd (Pi.single (M := fun _ : Fin k ↦ ℂ) i (s : ℂ)))) hxy
    change Circle.exp ((∑ j : Fin k, star (x.toAdd j) *
      Pi.single (M := fun _ : Fin k ↦ ℂ) i (s : ℂ) j).re) =
      Circle.exp ((∑ j : Fin k, star (y.toAdd j) *
      Pi.single (M := fun _ : Fin k ↦ ℂ) i (s : ℂ) j).re) at hs
    simpa [Pi.single_apply, Complex.mul_re] using hs
  · apply realFrequency_injective
    intro s
    have hs := congrArg (fun χ : PontryaginDual (Multiplicative (Fin k → ℂ)) ↦
      χ (Multiplicative.ofAdd (Pi.single (M := fun _ : Fin k ↦ ℂ) i ((s : ℂ) * Complex.I)))) hxy
    change Circle.exp ((∑ j : Fin k, star (x.toAdd j) *
      Pi.single (M := fun _ : Fin k ↦ ℂ) i ((s : ℂ) * Complex.I) j).re) =
      Circle.exp ((∑ j : Fin k, star (y.toAdd j) *
      Pi.single (M := fun _ : Fin k ↦ ℂ) i ((s : ℂ) * Complex.I) j).re) at hs
    simpa [Pi.single_apply, Complex.mul_re, Complex.mul_im] using hs

private lemma continuous_real_single (k : ℕ) (i : Fin k) (c : ℂ) :
    Continuous (fun s : ℝ ↦ Multiplicative.ofAdd
      (Pi.single (M := fun _ : Fin k ↦ ℂ) i ((s : ℂ) * c))) := by
  change Continuous (fun s : ℝ ↦ Pi.single (M := fun _ : Fin k ↦ ℂ) i ((s : ℂ) * c))
  apply continuous_pi
  intro j
  by_cases hij : i = j
  · subst j
    simp only [Pi.single_eq_same]
    fun_prop
  · simpa [Pi.single_apply, hij, Ne.symm hij] using
      (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℂ)))

private lemma character_real_single (k : ℕ)
    (χ : PontryaginDual (Multiplicative (Fin k → ℂ))) (i : Fin k) (c : ℂ) :
    ∃ a : ℝ, ∀ s : ℝ,
      χ (Multiplicative.ofAdd (Pi.single (M := fun _ : Fin k ↦ ℂ) i ((s : ℂ) * c))) = Circle.exp (a * s) := by
  apply External.OAI.real_character _ (χ.continuous.comp (continuous_real_single k i c))
  intro s t
  have heq : Multiplicative.ofAdd (Pi.single (M := fun _ : Fin k ↦ ℂ) i (((s+t : ℝ) : ℂ) * c)) =
      Multiplicative.ofAdd (Pi.single (M := fun _ : Fin k ↦ ℂ) i ((s : ℂ) * c)) *
        Multiplicative.ofAdd (Pi.single (M := fun _ : Fin k ↦ ℂ) i ((t : ℂ) * c)) := by
    change Pi.single (M := fun _ : Fin k ↦ ℂ) i (((s+t : ℝ) : ℂ) * c) =
      Pi.single (M := fun _ : Fin k ↦ ℂ) i ((s : ℂ) * c) + Pi.single (M := fun _ : Fin k ↦ ℂ) i ((t : ℂ) * c)
    simp [Complex.ofReal_add, add_mul, Pi.single_add]
  exact (congrArg χ heq).trans (map_mul χ _ _)

private lemma coordinateComplexCharacter_surjective (k : ℕ) :
    Function.Surjective (coordinateComplexCharacterHom k) := by
  classical
  intro χ
  choose a ha using fun i : Fin k ↦ character_real_single k χ i 1
  choose b hb using fun i : Fin k ↦ character_real_single k χ i Complex.I
  let x : Fin k → ℂ := fun i ↦ ⟨a i, b i⟩
  refine ⟨Multiplicative.ofAdd x, ?_⟩
  apply PontryaginDual.ext
  intro t
  have hsingle (i : Fin k) (z : ℂ) :
      χ (Multiplicative.ofAdd (Pi.single (M := fun _ : Fin k ↦ ℂ) i z)) =
        Circle.exp (a i * z.re + b i * z.im) := by
    have hz : Multiplicative.ofAdd (Pi.single (M := fun _ : Fin k ↦ ℂ) i z) =
        Multiplicative.ofAdd (Pi.single (M := fun _ : Fin k ↦ ℂ) i ((z.re : ℂ) * 1)) *
          Multiplicative.ofAdd (Pi.single (M := fun _ : Fin k ↦ ℂ) i ((z.im : ℂ) * Complex.I)) := by
      change Pi.single (M := fun _ : Fin k ↦ ℂ) i z = Pi.single (M := fun _ : Fin k ↦ ℂ) i ((z.re : ℂ) * 1) +
        Pi.single (M := fun _ : Fin k ↦ ℂ) i ((z.im : ℂ) * Complex.I)
      rw [← Pi.single_add]
      congr 1
      simpa using (Complex.re_add_im z).symm
    rw [hz, map_mul, ha i z.re, hb i z.im, ← Circle.exp_add]
  have ht : t.toAdd = ∑ i : Fin k, Pi.single (M := fun _ : Fin k ↦ ℂ) i (t.toAdd i) := by
    ext j
    simp [Pi.single_apply]
  have hχ : χ t = ∏ i : Fin k, Circle.exp (a i * (t.toAdd i).re + b i * (t.toAdd i).im) := by
    calc
      χ t = χ (Multiplicative.ofAdd (∑ i : Fin k, Pi.single (M := fun _ : Fin k ↦ ℂ) i (t.toAdd i))) :=
        congrArg χ (congrArg Multiplicative.ofAdd ht)
      _ = ∏ i : Fin k, χ (Multiplicative.ofAdd (Pi.single (M := fun _ : Fin k ↦ ℂ) i (t.toAdd i))) := by
        rw [ofAdd_sum, map_prod]
      _ = _ := Finset.prod_congr rfl fun i _ ↦ hsingle i (t.toAdd i)
  change Circle.exp ((∑ i : Fin k, star (x i) * t.toAdd i).re) = χ t
  rw [hχ]
  have hsum : (∑ i : Fin k, star (x i) * t.toAdd i).re =
      ∑ i : Fin k, (a i * (t.toAdd i).re + b i * (t.toAdd i).im) := by
    simp [Complex.re_sum, Complex.mul_re, x]
  rw [hsum]
  exact map_sum Circle.expHom _ Finset.univ




/-- [For every nonnegative integer k, complex k-dimensional coordinate space is homeomorphic
to the continuous circle-valued character space of its additive group, with the character
associated to x taking t to the complex exponential of i times the real part of the sum
of the products of the conjugates of the coordinates of x with the coordinates of t](goal). -/
lemma complexCharacterCoordinates_exists (k : ℕ) :
    ∃ e : (Fin k → ℂ) ≃ₜ PontryaginDual (Multiplicative (Fin k → ℂ)),
      ∀ x t, ((e x) (Multiplicative.ofAdd t) : ℂ) =
        Complex.exp (Complex.I * (∑ i, star (x i) * t i).re) := by
  let f := coordinateComplexCharacterHom k
  have hf : Function.Bijective f :=
    ⟨coordinateComplexCharacter_injective k, coordinateComplexCharacter_surjective k⟩
  have hc : Continuous f := coordinateComplexCharacter_continuous k
  have ho : IsOpenMap f := f.isOpenMap_of_sigmaCompact hf.2 hc
  let e : Multiplicative (Fin k → ℂ) ≃ PontryaginDual (Multiplicative (Fin k → ℂ)) :=
    Equiv.ofBijective f hf
  let h : Multiplicative (Fin k → ℂ) ≃ₜ PontryaginDual (Multiplicative (Fin k → ℂ)) :=
    ⟨e, hc, e.continuous_symm_iff.mpr ho⟩
  let tag : (Fin k → ℂ) ≃ₜ Multiplicative (Fin k → ℂ) :=
    ⟨Multiplicative.ofAdd, continuous_ofAdd, continuous_toAdd⟩
  refine ⟨tag.trans h, ?_⟩
  intro x t
  change (Circle.exp ((∑ i : Fin k, star (x i) * t i).re) : ℂ) = _
  rw [Circle.coe_exp, mul_comm]

end Papers.PedersenFellMooreRanks

