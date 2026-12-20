module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyParameters
public import Papers.PedersenFellMooreRanks.Helpers.ComplexCharacterCoordinates
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Topology.Instances.ZMod

/-!
# Linear actions and character coordinates
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open scoped BigOperators InnerProductSpace
open Set

/-- [Complex coordinate space is homeomorphic to its group of continuous
circle-valued additive characters, with the character indexed by a vector taking
the value exponential of the imaginary unit times the real part of its Hermitian
pairing with the argument](goal).

@realizes \mathbb{K}(the complex-field branch of the coordinate character identification)
-/
lemma complexCharacters_exists (k : ℕ) :
    ∃ e : (Fin k → ℂ) ≃ₜ PontryaginDual (Multiplicative (Fin k → ℂ)),
      ∀ x t, ((e x) (Multiplicative.ofAdd t) : ℂ) =
        Complex.exp (Complex.I * (∑ i, star (x i) * t i).re) :=
  complexCharacterCoordinates_exists k
/-- For [a coordinate dimension](hyp:k), the [chosen identification of complex
vectors with continuous circle-valued additive characters](goal) sends a vector
to the character obtained by exponentiating the imaginary unit times the real
part of its Hermitian pairing with the argument. -/
noncomputable def complexCharacterIdentification (k : ℕ) :=
  Classical.choose (complexCharacters_exists k)

/-- If [the modulus is positive](hyp:hp), then [the finite-field phase character
equals the standard additive character modulo that modulus indexed by one,
viewed as a complex-valued character](goal). -/
lemma finiteFieldPhase_eq_zmod_one (p : ℕ) [NeZero p] (hp : 0 < p) :
    finiteFieldPhase p hp = AddChar.circleEquivComplex (AddChar.zmod p 1) := by
  cases p with
  | zero => omega
  | succ p =>
    ext y
    change Complex.exp (2 * Real.pi * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ y.val =
      Circle.coeHom (AddChar.zmod (p + 1) 1 y)
    have h1 : ((1 : ℤ) : ZMod (p + 1)) = 1 := by simp
    have hy : ((y.val : ℤ) : ZMod (p + 1)) = y := by
      exact_mod_cast ZMod.natCast_zmod_val y
    conv_rhs =>
      rw [← h1, ← hy, AddChar.zmod_intCast]
      simp [Circle.coeHom, Circle.coe_exp]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    have hycast : (y.cast : ℝ) = (y.val : ℝ) := rfl
    rw [hycast]
    simp only [Complex.ofReal_natCast]
    ring

private noncomputable def finiteFieldPhaseMulLeft (p : ℕ) [NeZero p] (hp : 0 < p)
    (x : ZMod p) : AddChar (ZMod p) ℂ :=
  AddChar.compAddMonoidHom (finiteFieldPhase p hp) (AddMonoidHom.mulLeft x)

private lemma finiteFieldPhaseMulLeft_eq_zmod (p : ℕ) [NeZero p] (hp : 0 < p)
    (x : ZMod p) :
    finiteFieldPhaseMulLeft p hp x = AddChar.zmodAddEquiv (n := p) x := by
  have hOne :
      finiteFieldPhaseMulLeft p hp 1 = AddChar.zmodAddEquiv (n := p) 1 := by
    ext z
    simpa [finiteFieldPhaseMulLeft, AddChar.zmodAddEquiv_apply] using
      congrArg (fun ψ : AddChar (ZMod p) ℂ => ψ z)
        (finiteFieldPhase_eq_zmod_one p hp)
  have hAdd (x y : ZMod p) :
      finiteFieldPhaseMulLeft p hp (x + y) =
        finiteFieldPhaseMulLeft p hp x + finiteFieldPhaseMulLeft p hp y := by
    ext z
    simp [finiteFieldPhaseMulLeft, add_mul, AddChar.map_add_eq_mul]
  have hNat (n : ℕ) :
      finiteFieldPhaseMulLeft p hp (n : ZMod p) =
        AddChar.zmodAddEquiv (n := p) (n : ZMod p) := by
    induction n with
    | zero =>
        have hzero : AddChar.zmodAddEquiv (n := p) (0 : ZMod p) = 0 :=
          (AddChar.zmodAddEquiv (n := p)).map_zero
        simp only [Nat.cast_zero]
        rw [hzero]
        ext z
        simp [finiteFieldPhaseMulLeft]
    | succ n ih =>
        rw [Nat.cast_succ, hAdd, ih, hOne]
        exact (AddChar.zmodAddEquiv (n := p)).map_add (n : ZMod p) 1 |>.symm
  rw [← ZMod.natCast_zmod_val x]
  exact hNat x.val
private def finiteFieldLinearForm (p k : ℕ) (x : Fin k → ZMod p) :
    (Fin k → ZMod p) →+ ZMod p where
  toFun t := ∑ i : Fin k, x i * t i
  map_zero' := by simp
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]

private noncomputable def finiteFieldComplexChar (p k : ℕ) (hp : 0 < p)
    (x : Fin k → ZMod p) : AddChar (Fin k → ZMod p) ℂ :=
  AddChar.compAddMonoidHom (Papers.PedersenFellMooreRanks.finiteFieldPhase p hp)
    (finiteFieldLinearForm p k x)

private noncomputable def finiteFieldCircleChar (p k : ℕ) [NeZero p] (hp : 0 < p)
    (x : Fin k → ZMod p) : AddChar (Fin k → ZMod p) Circle :=
  AddChar.circleEquivComplex.symm (finiteFieldComplexChar p k hp x)

private noncomputable def finiteFieldDualElement (p k : ℕ) [NeZero p] (hp : 0 < p)
    (x : Fin k → ZMod p) : PontryaginDual (Multiplicative (Fin k → ZMod p)) :=
  ContinuousMonoidHom.mk (AddChar.toMonoidHom (finiteFieldCircleChar p k hp x))
    continuous_of_discreteTopology

private noncomputable def finiteFieldDualCharEquiv (p k : ℕ) [NeZero p] :
    PontryaginDual (Multiplicative (Fin k → ZMod p)) ≃
      AddChar (Fin k → ZMod p) Circle where
  toFun ψ := AddChar.toMonoidHomEquiv.symm ψ.toMonoidHom
  invFun χ := ContinuousMonoidHom.mk (AddChar.toMonoidHom χ) continuous_of_discreteTopology
  left_inv ψ := by
    apply ContinuousMonoidHom.ext
    intro t
    rfl
  right_inv χ := by
    apply DFunLike.ext
    intro t
    rfl

private lemma finiteFieldDualElement_formula (p k : ℕ) [NeZero p] (hp : 0 < p)
    (x t : Fin k → ZMod p) :
    ((finiteFieldDualElement p k hp x (Multiplicative.ofAdd t) : Circle) : ℂ) =
      Papers.PedersenFellMooreRanks.finiteFieldPhase p hp (∑ i, x i * t i) := by
  change (AddChar.circleEquivComplex (finiteFieldCircleChar p k hp x)) t = _
  calc
    _ = (finiteFieldComplexChar p k hp x) t :=
      congrArg (fun ψ : AddChar (Fin k → ZMod p) ℂ => ψ t)
        (AddEquiv.apply_symm_apply AddChar.circleEquivComplex (finiteFieldComplexChar p k hp x))
    _ = _ := rfl

/-- If [the modulus is prime](hyp:hp), then [coordinate space over the field with
that many elements is homeomorphic to its group of continuous circle-valued
additive characters, with the character indexed by a vector evaluated by applying
the phase character to its dot product with the argument](goal).

@realizes the finite-field branch of the coordinate character identification.
-/
lemma finiteFieldCharacters_exists (p k : ℕ) (hp : p.Prime) :
    ∃ e : (Fin k → ZMod p) ≃ₜ PontryaginDual (Multiplicative (Fin k → ZMod p)),
      ∀ x t, ((e x) (Multiplicative.ofAdd t) : ℂ) =
        Papers.PedersenFellMooreRanks.finiteFieldPhase p hp.pos (∑ i, x i * t i) := by
  letI : NeZero p := ⟨Nat.ne_of_gt hp.pos⟩
  have hInjective : Function.Injective (finiteFieldDualElement p k hp.pos) := by
    intro x y hxy
    funext i
    apply (AddChar.zmodAddEquiv (n := p)).injective
    have hchar : finiteFieldPhaseMulLeft p hp.pos (x i) = finiteFieldPhaseMulLeft p hp.pos (y i) := by
      ext z
      have hx := finiteFieldDualElement_formula p k hp.pos x (Pi.single (M := fun _ : Fin k => ZMod p) i z)
      have hy := finiteFieldDualElement_formula p k hp.pos y (Pi.single (M := fun _ : Fin k => ZMod p) i z)
      have heq := congrArg (fun ψ : PontryaginDual (Multiplicative (Fin k → ZMod p)) =>
        ((ψ (Multiplicative.ofAdd (Pi.single (M := fun _ : Fin k => ZMod p) i z)) : Circle) : ℂ)) hxy
      rw [hx, hy] at heq
      have hxsum : (∑ j : Fin k, x j * Pi.single (M := fun _ : Fin k => ZMod p) i z j) = x i * z := by
        simp [Pi.single_apply]
      have hysum : (∑ j : Fin k, y j * Pi.single (M := fun _ : Fin k => ZMod p) i z j) = y i * z := by
        simp [Pi.single_apply]
      rw [hxsum, hysum] at heq
      simpa [finiteFieldPhaseMulLeft] using heq
    rw [finiteFieldPhaseMulLeft_eq_zmod p hp.pos (x i),
      finiteFieldPhaseMulLeft_eq_zmod p hp.pos (y i)] at hchar
    exact hchar
  letI : Fintype (AddChar (Fin k → ZMod p) Circle) :=
    Fintype.ofEquiv (AddChar (Fin k → ZMod p) ℂ)
      AddChar.circleEquivComplex.toEquiv.symm
  letI : Fintype (PontryaginDual (Multiplicative (Fin k → ZMod p))) :=
    Fintype.ofEquiv (AddChar (Fin k → ZMod p) Circle) (finiteFieldDualCharEquiv p k).symm
  have hCard : Fintype.card (Fin k → ZMod p) =
      Fintype.card (PontryaginDual (Multiplicative (Fin k → ZMod p))) := by
    calc
      Fintype.card (Fin k → ZMod p) =
          Fintype.card (AddChar (Fin k → ZMod p) ℂ) :=
        AddChar.card_eq.symm
      _ = Fintype.card (AddChar (Fin k → ZMod p) Circle) :=
        (Fintype.card_congr AddChar.circleEquivComplex.toEquiv).symm
      _ = Fintype.card (PontryaginDual (Multiplicative (Fin k → ZMod p))) :=
        (Fintype.card_congr (finiteFieldDualCharEquiv p k)).symm
  have hBijective : Function.Bijective (finiteFieldDualElement p k hp.pos) :=
    (Fintype.bijective_iff_injective_and_card (finiteFieldDualElement p k hp.pos)).2
      ⟨hInjective, hCard⟩
  let e : (Fin k → ZMod p) ≃
      PontryaginDual (Multiplicative (Fin k → ZMod p)) :=
    Equiv.ofBijective (finiteFieldDualElement p k hp.pos) hBijective
  refine ⟨Homeomorph.mk e continuous_of_discreteTopology continuous_of_discreteTopology, ?_⟩
  intro x t
  exact finiteFieldDualElement_formula p k hp.pos x t

/-- For [a modulus](hyp:p), [a coordinate dimension](hyp:k), and [a proof that the
modulus is prime](hyp:hp), the [chosen identification of finite-field vectors with
continuous circle-valued additive characters](goal) uses the phase of the dot
product to evaluate each character. -/
noncomputable def finiteFieldCharacterIdentification (p k : ℕ) (hp : p.Prime) :
    (Fin k → ZMod p) ≃ₜ PontryaginDual (Multiplicative (Fin k → ZMod p)) :=
  Classical.choose (finiteFieldCharacters_exists p k hp)

private noncomputable def finitePiAdjointEquiv (k : ℕ)
    (e : EuclideanSpace ℂ (Fin k) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin k)) :
    EuclideanSpace ℂ (Fin k) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin k) :=
  LinearEquiv.ofLinearMap (LinearMap.adjoint e.toLinearMap)
    (LinearMap.adjoint e.symm.toLinearMap) (by rw [← LinearMap.adjoint_comp]; simp)
    (by rw [← LinearMap.adjoint_comp]; simp)

private lemma finitePiAdjointEquiv_mul (k : ℕ)
    (e₁ e₂ : EuclideanSpace ℂ (Fin k) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin k)) :
    finitePiAdjointEquiv k (e₁ * e₂) =
      finitePiAdjointEquiv k e₂ * finitePiAdjointEquiv k e₁ := by
  apply LinearEquiv.ext
  intro x
  change LinearMap.adjoint ((e₁ * e₂).toLinearMap) x =
    LinearMap.adjoint e₂.toLinearMap (LinearMap.adjoint e₁.toLinearMap x)
  rw [show (e₁ * e₂).toLinearMap = e₁.toLinearMap ∘ₗ e₂.toLinearMap by
    ext y
    rfl]
  rw [LinearMap.adjoint_comp]
  rfl

private noncomputable def finitePiConjugatedAction (k : ℕ) (F : Type u) [Group F]
    (a : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))) :
    F →* (EuclideanSpace ℂ (Fin k) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin k)) := by
  let e : EuclideanSpace ℂ (Fin k) ≃ₗ[ℂ] (Fin k → ℂ) :=
    WithLp.linearEquiv 2 ℂ (Fin k → ℂ)
  refine {
    toFun := fun f => e.trans ((a f).trans e.symm)
    map_one' := ?_
    map_mul' := ?_
  }
  · apply LinearEquiv.ext
    intro x
    simp [e]
  · intro f g
    apply LinearEquiv.ext
    intro x
    simp [e, map_mul]

private noncomputable def finitePiInverseAdjointAction (k : ℕ) (F : Type u) [Group F]
    (a : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))) :
    F →* (EuclideanSpace ℂ (Fin k) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin k)) := by
  let A := finitePiConjugatedAction k F a
  refine {
    toFun := fun f => finitePiAdjointEquiv k (A f⁻¹)
    map_one' := ?_
    map_mul' := ?_
  }
  · rw [inv_one, map_one A]
    apply LinearEquiv.ext
    intro x
    simp [finitePiAdjointEquiv]
  · intro f g
    rw [mul_inv_rev, map_mul, finitePiAdjointEquiv_mul]

private noncomputable def finitePiTransportAction (k : ℕ) (F : Type u) [Group F]
    (e : EuclideanSpace ℂ (Fin k) ≃ₗ[ℂ] (Fin k → ℂ))
    (b : F →* (EuclideanSpace ℂ (Fin k) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin k))) :
    F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)) := by
  refine {
    toFun := fun f => e.symm.trans ((b f).trans e)
    map_one' := ?_
    map_mul' := ?_
  }
  · apply LinearEquiv.ext
    intro x
    simp
  · intro f g
    apply LinearEquiv.ext
    intro x
    simp [map_mul]

private noncomputable def finitePiActionToMulAut (k : ℕ) (F : Type u) [Group F]
    (b : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))) :
    F →* MulAut (Multiplicative (Fin k → ℂ)) := by
  refine {
    toFun := fun f => (b f).toAddEquiv.toMultiplicative
    map_one' := ?_
    map_mul' := ?_
  }
  · ext t
    simp
  · intro f g
    ext t
    simp

private lemma finitePiInverseAdjoint_apply (k : ℕ) (F : Type u) [Group F]
    (a : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))) (f : F)
    (t : Fin k → ℂ) (i : Fin k) :
    (finitePiActionToMulAut k F
      (finitePiTransportAction k F (WithLp.linearEquiv 2 ℂ (Fin k → ℂ))
        (finitePiInverseAdjointAction k F a)) f (Multiplicative.ofAdd t)).toAdd i =
      ∑ j : Fin k, star ((a f⁻¹) (Pi.single i 1) j) * t j := by
  let e : EuclideanSpace ℂ (Fin k) ≃ₗ[ℂ] (Fin k → ℂ) :=
    WithLp.linearEquiv 2 ℂ (Fin k → ℂ)
  let A := finitePiConjugatedAction k F a
  let B := finitePiInverseAdjointAction k F a
  change (e.symm.trans ((B f).trans e) t) i =
    ∑ j : Fin k, star ((a f⁻¹) (Pi.single i 1) j) * t j
  have hAdj :
      ⟪e.symm (Pi.single i (1 : ℂ)), (B f) (e.symm t)⟫_ℂ =
        ⟪(A f⁻¹) (e.symm (Pi.single i (1 : ℂ))), e.symm t⟫_ℂ := by
    change ⟪e.symm (Pi.single i (1 : ℂ)),
      LinearMap.adjoint (A f⁻¹).toLinearMap (e.symm t)⟫_ℂ = _
    exact LinearMap.adjoint_inner_right (A f⁻¹).toLinearMap
      (e.symm (Pi.single i (1 : ℂ))) (e.symm t)
  have hleft :
      (e.symm.trans ((B f).trans e) t) i =
        ⟪e.symm (Pi.single i (1 : ℂ)), (B f) (e.symm t)⟫_ℂ := by
    simp [PiLp.inner_apply, e]
  have hright :
      ⟪(A f⁻¹) (e.symm (Pi.single i (1 : ℂ))), e.symm t⟫_ℂ =
        ∑ j : Fin k, star ((a f⁻¹) (Pi.single i 1) j) * t j := by
    simp [A, finitePiConjugatedAction, e, PiLp.inner_apply, mul_comm]
  calc
    (e.symm.trans ((B f).trans e) t) i = _ := hleft
    _ = _ := hAdj
    _ = _ := hright

/-- [Every linear group action on finite-dimensional complex coordinate space
admits an action by additive group automorphisms whose matrix at each group
element is the conjugate transpose of the original matrix at the inverse element](goal). -/
lemma inverseAdjointAction_exists (k : ℕ) (F : Type u) [Group F]
    (a : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))) :
    ∃ b : F →* MulAut (Multiplicative (Fin k → ℂ)), ∀ f t i,
      (b f (Multiplicative.ofAdd t)).toAdd i =
        ∑ j, star ((a f⁻¹) (Pi.single i 1) j) * t j := by
  refine ⟨finitePiActionToMulAut k F
    (finitePiTransportAction k F (WithLp.linearEquiv 2 ℂ (Fin k → ℂ))
      (finitePiInverseAdjointAction k F a)), ?_⟩
  intro f t i
  exact finitePiInverseAdjoint_apply k F a f t i
/-- For [a coordinate dimension](hyp:k), [an acting group](hyp:F), and [a linear
action on complex coordinate space](hyp:a), the [inverse-adjoint action by additive
group automorphisms](goal) uses the conjugate transpose of the original action
at the inverse group element. -/
noncomputable def inverseAdjointAction (k : ℕ) (F : Type u) [Group F]
    (a : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))) :=
  Classical.choose (inverseAdjointAction_exists k F a)
/-- [Each group element acts continuously on complex coordinate space under the
inverse-adjoint action associated with any linear group action](goal). -/
lemma inverseAdjointAction_continuous (k : ℕ) (F : Type u) [Group F]
    (a : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))) (f : F) :
    Continuous (inverseAdjointAction k F a f) := by
  classical
  have hspec := Classical.choose_spec (inverseAdjointAction_exists k F a)
  change Continuous (fun x : Multiplicative (Fin k → ℂ) =>
    (inverseAdjointAction k F a f x).toAdd)
  apply continuous_pi
  intro i
  have hcoord :
      (fun x : Multiplicative (Fin k → ℂ) =>
        (inverseAdjointAction k F a f x).toAdd i) =
      fun x => ∑ j : Fin k, star ((a f⁻¹) (Pi.single i 1) j) * x.toAdd j := by
    funext x
    exact hspec f x.toAdd i
  rw [hcoord]
  exact continuous_finsetSum Finset.univ (by
    intro j hj
    exact continuous_const.mul ((continuous_apply j).comp continuous_toAdd))
/-- For [a modulus](hyp:p), [a dimension](hyp:k), [primality of the modulus](hyp:hp),
[an acting group](hyp:F), [original and candidate dual complex linear actions](hyp:aC,bC),
and [original and candidate dual finite-field linear actions](hyp:aP,bP),
[dual-action correspondence](goal) requires that [the complex dual matrices are
the conjugate transposes of the original matrices at inverse elements](step:1),
[the finite-field dual matrices are the transposes of the original matrices at
inverse elements](step:2), [the complex dual action on character indices equals
precomposition by the inverse original action](step:3), [the finite-field dual
action on character indices equals precomposition by the inverse original action](step:4),
[the original complex action on character indices equals precomposition by the
inverse dual action](step:5), and [the original finite-field action on character
indices equals precomposition by the inverse dual action](step:6). -/
def LinearDualActionCorresponds (p k : ℕ) (hp : p.Prime) (F : Type u) [Group F]
    (aC bC : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)))
    (aP bP : F →* ((Fin k → ZMod p) ≃ₗ[ZMod p] (Fin k → ZMod p))) : Prop :=
      (∀ f x i, bC f x i = ∑ j, star (aC f⁻¹ (Pi.single i 1) j) * x j) ∧
      (∀ f x i, bP f x i = ∑ j, aP f⁻¹ (Pi.single i 1) j * x j) ∧
      (∀ f x t, complexCharacterIdentification k (bC f x) (Multiplicative.ofAdd t) =
        complexCharacterIdentification k x (Multiplicative.ofAdd (aC f⁻¹ t))) ∧
      (∀ f x t, finiteFieldCharacterIdentification p k hp (bP f x)
          (Multiplicative.ofAdd t) =
        finiteFieldCharacterIdentification p k hp x (Multiplicative.ofAdd (aP f⁻¹ t))) ∧
      (∀ f x t, complexCharacterIdentification k (aC f x) (Multiplicative.ofAdd t) =
        complexCharacterIdentification k x (Multiplicative.ofAdd (bC f⁻¹ t))) ∧
      (∀ f x t, finiteFieldCharacterIdentification p k hp (aP f x)
          (Multiplicative.ofAdd t) =
        finiteFieldCharacterIdentification p k hp x (Multiplicative.ofAdd (bP f⁻¹ t)))

private noncomputable def finitePiDotDualEquiv (K : Type*) [CommRing K] (k : ℕ) :
    (Fin k → K) ≃ₗ[K] Module.Dual K (Fin k → K) where
  toFun x := {
    toFun t := ∑ i : Fin k, x i * t i
    map_add' t u := by simp [mul_add, Finset.sum_add_distrib]
    map_smul' c t := by simp [Finset.mul_sum, mul_left_comm, mul_assoc] }
  invFun φ i := φ (Pi.single i 1)
  left_inv x := by
    ext i
    simp [Pi.single_apply]
  right_inv φ := by
    apply LinearMap.ext
    intro t
    have ht : t = ∑ i : Fin k, t i • Pi.single i 1 := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      _ = φ (∑ i : Fin k, t i • Pi.single i 1) := by simp [mul_comm]
      _ = φ t := congrArg φ ht.symm
  map_add' x y := by
    apply LinearMap.ext
    intro t
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro t
    simp [Finset.mul_sum, mul_assoc]

private noncomputable def finitePiInverseDualAction (K : Type*) [CommRing K] (k : ℕ)
    (F : Type u) [Group F] (a : F →* ((Fin k → K) ≃ₗ[K] (Fin k → K))) :
    F →* (Module.Dual K (Fin k → K) ≃ₗ[K] Module.Dual K (Fin k → K)) where
  toFun f := (a f⁻¹).dualMap
  map_one' := by
    rw [inv_one, map_one]
    ext φ t
    rfl
  map_mul' f g := by
    ext φ t
    simp only [mul_inv_rev, map_mul, LinearEquiv.dualMap_apply]
    rfl

private noncomputable def finitePiInverseTransposeAction (K : Type*) [CommRing K] (k : ℕ)
    (F : Type u) [Group F] (a : F →* ((Fin k → K) ≃ₗ[K] (Fin k → K))) :
    F →* ((Fin k → K) ≃ₗ[K] (Fin k → K)) := by
  let e := finitePiDotDualEquiv K k
  let b := finitePiInverseDualAction K k F a
  exact {
    toFun f := e.trans ((b f).trans e.symm)
    map_one' := by ext x i; simp
    map_mul' f g := by ext x i; simp [map_mul] }

private lemma finitePiInverseTranspose_pairing (K : Type*) [CommRing K] (k : ℕ)
    (F : Type u) [Group F] (a : F →* ((Fin k → K) ≃ₗ[K] (Fin k → K)))
    (f : F) (x t : Fin k → K) :
    (∑ i : Fin k, finitePiInverseTransposeAction K k F a f x i * t i) =
      ∑ i : Fin k, x i * a f⁻¹ t i := by
  let e := finitePiDotDualEquiv K k
  change (e (e.symm ((a f⁻¹).dualMap (e x)))) t = (e x) (a f⁻¹ t)
  rw [e.apply_symm_apply]
  rfl

private lemma finitePiInverseTranspose_apply (K : Type*) [CommRing K] (k : ℕ)
    (F : Type u) [Group F] (a : F →* ((Fin k → K) ≃ₗ[K] (Fin k → K)))
    (f : F) (x : Fin k → K) (i : Fin k) :
    finitePiInverseTransposeAction K k F a f x i =
      ∑ j : Fin k, a f⁻¹ (Pi.single i 1) j * x j := by
  have hs := finitePiInverseTranspose_pairing K k F a f x (Pi.single i 1)
  simpa [Pi.single_apply, mul_comm] using hs

private lemma finitePiInverseTranspose_reverse_pairing (K : Type*) [CommRing K] (k : ℕ)
    (F : Type u) [Group F] (a : F →* ((Fin k → K) ≃ₗ[K] (Fin k → K)))
    (f : F) (x t : Fin k → K) :
    (∑ i : Fin k, a f x i * t i) =
      ∑ i : Fin k, x i * finitePiInverseTransposeAction K k F a f⁻¹ t i := by
  simpa only [inv_inv, mul_comm] using
    (finitePiInverseTranspose_pairing K k F a f⁻¹ t x).symm

private noncomputable def complexInverseAdjointAction (k : ℕ) (F : Type u) [Group F]
    (a : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))) :=
  finitePiTransportAction k F (WithLp.linearEquiv 2 ℂ (Fin k → ℂ))
    (finitePiInverseAdjointAction k F a)

private lemma complexInverseAdjoint_pairing (k : ℕ) (F : Type u) [Group F]
    (a : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))) (f : F) (x t : Fin k → ℂ) :
    (∑ i : Fin k, star (complexInverseAdjointAction k F a f x i) * t i) =
      ∑ i : Fin k, star (x i) * a f⁻¹ t i := by
  let e := WithLp.linearEquiv 2 ℂ (Fin k → ℂ)
  let A := finitePiConjugatedAction k F a
  have hs := LinearMap.adjoint_inner_left (A f⁻¹).toLinearMap (e.symm t) (e.symm x)
  simpa [complexInverseAdjointAction, finitePiTransportAction, finitePiInverseAdjointAction,
    finitePiAdjointEquiv, A, finitePiConjugatedAction, e, PiLp.inner_apply, mul_comm] using hs

private lemma complexInverseAdjoint_reverse_pairing (k : ℕ) (F : Type u) [Group F]
    (a : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))) (f : F) (x t : Fin k → ℂ) :
    (∑ i : Fin k, star (a f x i) * t i) =
      ∑ i : Fin k, star (x i) * complexInverseAdjointAction k F a f⁻¹ t i := by
  let e := WithLp.linearEquiv 2 ℂ (Fin k → ℂ)
  let A := finitePiConjugatedAction k F a
  have hs := LinearMap.adjoint_inner_right (A f).toLinearMap (e.symm x) (e.symm t)
  simpa [complexInverseAdjointAction, finitePiTransportAction, finitePiInverseAdjointAction,
    finitePiAdjointEquiv, A, finitePiConjugatedAction, e, PiLp.inner_apply, mul_comm] using hs.symm
/-- If [the modulus is prime](hyp:hp), then [any complex and finite-field linear
actions of the same group admit dual linear actions given respectively by inverse
conjugate transpose and inverse transpose, with character evaluation intertwining
the original and dual actions in both directions](goal). -/
lemma linearDualActions_exists (p k : ℕ) (hp : p.Prime) (F : Type u) [Group F]
    (aC : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)))
    (aP : F →* ((Fin k → ZMod p) ≃ₗ[ZMod p] (Fin k → ZMod p))) :
    ∃ (bC : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)))
      (bP : F →* ((Fin k → ZMod p) ≃ₗ[ZMod p] (Fin k → ZMod p))),
      LinearDualActionCorresponds p k hp F aC bC aP bP := by
  classical
  let bC := complexInverseAdjointAction k F aC
  let bP := finitePiInverseTransposeAction (ZMod p) k F aP
  refine ⟨bC, bP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f x i
    exact finitePiInverseAdjoint_apply k F aC f x i
  · intro f x i
    exact finitePiInverseTranspose_apply (ZMod p) k F aP f x i
  · intro f x t
    apply Subtype.ext
    change (complexCharacterIdentification k (bC f x) (Multiplicative.ofAdd t) : ℂ) =
      (complexCharacterIdentification k x (Multiplicative.ofAdd (aC f⁻¹ t)) : ℂ)
    exact (Classical.choose_spec (complexCharacters_exists k) (bC f x) t).trans
      ((congrArg (fun z : ℂ ↦ Complex.exp (Complex.I * z.re))
        (complexInverseAdjoint_pairing k F aC f x t)).trans
          (Classical.choose_spec (complexCharacters_exists k) x (aC f⁻¹ t)).symm)
  · intro f x t
    apply Subtype.ext
    change (finiteFieldCharacterIdentification p k hp (bP f x) (Multiplicative.ofAdd t) : ℂ) =
      (finiteFieldCharacterIdentification p k hp x (Multiplicative.ofAdd (aP f⁻¹ t)) : ℂ)
    exact (Classical.choose_spec (finiteFieldCharacters_exists p k hp) (bP f x) t).trans
      ((congrArg (finiteFieldPhase p hp.pos)
        (finitePiInverseTranspose_pairing (ZMod p) k F aP f x t)).trans
          (Classical.choose_spec (finiteFieldCharacters_exists p k hp) x (aP f⁻¹ t)).symm)
  · intro f x t
    apply Subtype.ext
    change (complexCharacterIdentification k (aC f x) (Multiplicative.ofAdd t) : ℂ) =
      (complexCharacterIdentification k x (Multiplicative.ofAdd (bC f⁻¹ t)) : ℂ)
    exact (Classical.choose_spec (complexCharacters_exists k) (aC f x) t).trans
      ((congrArg (fun z : ℂ ↦ Complex.exp (Complex.I * z.re))
        (complexInverseAdjoint_reverse_pairing k F aC f x t)).trans
          (Classical.choose_spec (complexCharacters_exists k) x (bC f⁻¹ t)).symm)
  · intro f x t
    apply Subtype.ext
    change (finiteFieldCharacterIdentification p k hp (aP f x) (Multiplicative.ofAdd t) : ℂ) =
      (finiteFieldCharacterIdentification p k hp x (Multiplicative.ofAdd (bP f⁻¹ t)) : ℂ)
    exact (Classical.choose_spec (finiteFieldCharacters_exists p k hp) (aP f x) t).trans
      ((congrArg (finiteFieldPhase p hp.pos)
        (finitePiInverseTranspose_reverse_pairing (ZMod p) k F aP f x t)).trans
          (Classical.choose_spec (finiteFieldCharacters_exists p k hp) x (bP f⁻¹ t)).symm)

-- @node: def:linear-dual-action
/-- For [a modulus](hyp:p), [a dimension](hyp:k), [primality of the modulus](hyp:hp),
[a finite acting group](hyp:F), [a complex linear action](hyp:aC), and [a finite-field
linear action](hyp:aP), the [character identifications together with compatible
dual actions](goal) consist of the complex and finite-field coordinate character
homeomorphisms and chosen dual linear actions satisfying inverse-adjoint and
inverse-transpose formulas and character compatibility in both directions. -/
noncomputable def linearDualAction (p k : ℕ) (hp : p.Prime) (F : Type u) [Group F] [Finite F]
    (aC : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)))
    (aP : F →* ((Fin k → ZMod p) ≃ₗ[ZMod p] (Fin k → ZMod p))) :
    ((Fin k → ℂ) ≃ₜ PontryaginDual (Multiplicative (Fin k → ℂ))) ×
    ((Fin k → ZMod p) ≃ₜ PontryaginDual (Multiplicative (Fin k → ZMod p))) ×
    {bs : (F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))) ×
        (F →* ((Fin k → ZMod p) ≃ₗ[ZMod p] (Fin k → ZMod p))) //
      LinearDualActionCorresponds p k hp F aC bs.1 aP bs.2} :=
  (complexCharacterIdentification k, finiteFieldCharacterIdentification p k hp,
    ⟨(Classical.choose (linearDualActions_exists p k hp F aC aP),
      Classical.choose (Classical.choose_spec (linearDualActions_exists p k hp F aC aP))),
      Classical.choose_spec (Classical.choose_spec (linearDualActions_exists p k hp F aC aP))⟩)


end Papers.PedersenFellMooreRanks





