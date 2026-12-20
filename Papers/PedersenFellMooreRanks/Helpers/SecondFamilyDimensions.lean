module
public import Papers.PedersenFellMooreRanks.Helpers.SecondFamily
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyOrbitDimensions
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyZeroOrbit

/-! # 
The actual second-family character coordinates and irreducible dimensions

These paper-owned helpers retain the concrete second-family action and introduce no axioms.
-/

@[expose] public section
noncomputable section


open Set
namespace Papers.PedersenFellMooreRanks

/-- For [an additive commutative group A with a topology](hyp:A) and
[an additive commutative group B with a topology](hyp:B), the
[continuous group identification](goal) sends a pair in their additive product to the
pair of its coordinates, with addition written multiplicatively on both sides. -/
def secondFamilyMultiplicativeProductEquiv (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] :
    Multiplicative (A × B) ≃ₜ* Multiplicative A × Multiplicative B where
  toFun t := (Multiplicative.ofAdd t.toAdd.1, Multiplicative.ofAdd t.toAdd.2)
  invFun t := Multiplicative.ofAdd (t.1.toAdd, t.2.toAdd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- A [continuous group isomorphism with continuous inverse](hyp:e) induces a
[homeomorphism between the character spaces of its source and target](goal), sending
each source character to its composition with the inverse isomorphism. -/
def secondFamilyPontryaginDualCongr {A B : Type*} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ* B) :
    PontryaginDual A ≃ₜ PontryaginDual B where
  toFun χ := (PontryaginDual.map (ContinuousMonoidHom.toContinuousMonoidHom e.symm)) χ
  invFun χ := (PontryaginDual.map (ContinuousMonoidHom.toContinuousMonoidHom e)) χ
  left_inv χ := by apply PontryaginDual.ext; intro a; exact congrArg χ (e.symm_apply_apply a)
  right_inv χ := by apply PontryaginDual.ext; intro b; exact congrArg χ (e.apply_symm_apply b)
  continuous_toFun := (PontryaginDual.map _).continuous
  continuous_invFun := (PontryaginDual.map _).continuous

/-- For [a locally compact commutative group A](hyp:A) and
[a locally compact commutative group B](hyp:B), the
[homeomorphism from characters of their product to pairs of characters](goal) restricts
a character to each factor; its inverse multiplies the two factor characters. -/
def secondFamilyPontryaginDualProduct (A B : Type*) [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [LocallyCompactSpace A]
    [LocallyCompactSpace B] :
    PontryaginDual (A × B) ≃ₜ PontryaginDual A × PontryaginDual B where
  toFun χ := (PontryaginDual.map (ContinuousMonoidHom.inl A B) χ,
    PontryaginDual.map (ContinuousMonoidHom.inr A B) χ)
  invFun χ := ContinuousMonoidHom.coprod χ.1 χ.2
  left_inv χ := by
    apply PontryaginDual.ext
    intro t
    change χ (t.1, 1) * χ (1, t.2) = χ t
    rw [← map_mul]
    simp
  right_inv χ := by
    apply Prod.ext
    · apply PontryaginDual.ext
      intro t
      change χ.1 t * χ.2 1 = χ.1 t
      simp
    · apply PontryaginDual.ext
      intro t
      change χ.1 1 * χ.2 t = χ.2 t
      simp
  continuous_toFun := (PontryaginDual.map _).continuous.prodMk
    (PontryaginDual.map _).continuous
  continuous_invFun := by
    apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    change Continuous (fun z : ((A →ₜ* Circle) × (B →ₜ* Circle)) × (A × B) ↦
      z.1.1 z.2.1 * z.1.2 z.2.2)
    exact (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd.fst)).mul
      (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd.snd))

/-- The [continuous group identification of one-coordinate complex vectors with complex
scalars](goal) evaluates the sole coordinate, with addition written multiplicatively. -/
def secondFamilyScalarCoordinateEquiv :
    Multiplicative (Fin 1 → ℂ) ≃ₜ* Multiplicative ℂ where
  toFun t := Multiplicative.ofAdd (t.toAdd 0)
  invFun t := Multiplicative.ofAdd (fun _ ↦ t.toAdd)
  left_inv t := by
    apply Multiplicative.toAdd.injective
    funext i
    exact congrArg t.toAdd (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_apply 0
  continuous_invFun := continuous_pi fun _ ↦ continuous_id

/-- The [homeomorphism from the complex line to its additive character space](goal)
assigns to a complex number x the character whose value at t is the exponential of i
times the real part of the complex conjugate of x multiplied by t. -/
noncomputable def scalarComplexCharacterIdentification : ℂ ≃ₜ PontryaginDual (Multiplicative ℂ) :=
  (Homeomorph.funUnique (Fin 1) ℂ).symm.trans
    ((complexCharacterIdentification 1).trans
      (secondFamilyPontryaginDualCongr secondFamilyScalarCoordinateEquiv))

/-- [The character with complex coordinate x, evaluated at t, equals the exponential of i
times the real part of the complex conjugate of x multiplied by t](goal). -/
lemma scalarComplexCharacterIdentification_apply (x t : ℂ) :
    (scalarComplexCharacterIdentification x (Multiplicative.ofAdd t) : ℂ) =
      Complex.exp (Complex.I * (star x * t).re) := by
  change (complexCharacterIdentification 1 (fun _ ↦ x)
    (Multiplicative.ofAdd (fun _ ↦ t)) : ℂ) = _
  simpa [complexCharacterIdentification] using
    Classical.choose_spec (complexCharacters_exists 1) (fun _ ↦ x) (fun _ ↦ t)

/-- For [a vector dimension k](hyp:k), the [homeomorphism giving complex coordinates on
the character space of the second-family normal subgroup](goal) combines the character
of a k-dimensional complex vector with the character of the added complex scalar. -/
noncomputable def secondFamilyCharacterIdentification (k : ℕ) :
    ((Fin k → ℂ) × ℂ) ≃ₜ PontryaginDual (Multiplicative ((Fin k → ℂ) × ℂ)) :=
  ((complexCharacterIdentification k).prodCongr scalarComplexCharacterIdentification).trans
    ((secondFamilyPontryaginDualProduct (Multiplicative (Fin k → ℂ)) (Multiplicative ℂ)).symm.trans
      (secondFamilyPontryaginDualCongr (secondFamilyMultiplicativeProductEquiv (Fin k → ℂ) ℂ)).symm)

/-- [The character with vector-and-scalar coordinate x, evaluated at t, is the product of
the vector character evaluated at the vector part of t and the exponential of i times
the real part of the conjugate scalar part of x multiplied by the scalar part of t](goal). -/
lemma secondFamilyCharacterIdentification_apply (k : ℕ) (x t : (Fin k → ℂ) × ℂ) :
    (secondFamilyCharacterIdentification k x (Multiplicative.ofAdd t) : ℂ) =
      (complexCharacterIdentification k x.1 (Multiplicative.ofAdd t.1) : ℂ) *
        Complex.exp (Complex.I * (star x.2 * t.2).re) := by
  change (complexCharacterIdentification k x.1 (Multiplicative.ofAdd t.1) : ℂ) *
    (scalarComplexCharacterIdentification x.2 (Multiplicative.ofAdd t.2) : ℂ) = _
  rw [scalarComplexCharacterIdentification_apply]

variable (m : ℕ) (h : Assumptions.second_family_parameter m)
  (k : ℕ) (hk : k.Prime) (hmk : m < k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "FF" => SecondFamilyFiniteGroup m h k hk hmk p hp hpk r hr
local notation "fa" => firstFamilyAction m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr
local notation "ga" => secondFamilyGroupAction m h k hk hmk p hp hpk r hr

/-- Assuming m is positive, k is prime,
m is less than k, p is prime, p is congruent to one modulo k,
and r has order k, [the dual action of f on the character with coordinate x
applies the first-family action to the vector coordinate and multiplies the scalar
coordinate by the k-th root of unity raised to the cyclic coordinate of f](goal). -/
lemma secondFamilyCharacterIdentification_action (f : FF) (x : (Fin k → ℂ) × ℂ) :
    dualAction (Multiplicative ((Fin k → ℂ) × ℂ)) FF ga f
      (secondFamilyCharacterIdentification k x) =
    secondFamilyCharacterIdentification k
      (fa f x.1, Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ f.right.toAdd.val * x.2) := by
  apply PontryaginDual.ext
  intro t
  apply Subtype.ext
  have hd := Classical.choose_spec
    (dualAction_exists (Multiplicative ((Fin k → ℂ) × ℂ)) FF ga)
    f (secondFamilyCharacterIdentification k x) t
  change (dualAction _ _ ga f (secondFamilyCharacterIdentification k x) t : ℂ) = _
  change dualAction _ _ ga f (secondFamilyCharacterIdentification k x) t =
    secondFamilyCharacterIdentification k x (ga.1 f⁻¹ t) at hd
  exact (congrArg (fun z : Circle ↦ (z : ℂ)) hd).trans
    ((secondFamilyCharacterIdentification_apply k x (ga.1 f⁻¹ t).toAdd).trans
      ((secondFamilyAction_hermitianCharacter m h k hk hmk p hp hpk r hr f x t.toAdd).symm.trans
        (secondFamilyCharacterIdentification_apply k
          (fa f x.1, Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ f.right.toAdd.val * x.2)
          t.toAdd).symm))

/-- If m is positive, k is prime,
m is less than k, p is prime, p is one modulo k, and
r has order k, [f stabilizes the character with coordinate x exactly when
its first-family action fixes the vector coordinate and its root-of-unity phase fixes
the scalar coordinate](goal). -/
lemma secondFamilyCharacterStabilizer_mem (f : FF) (x : (Fin k → ℂ) × ℂ) :
    f ∈ semidirectStabilizer (Multiplicative ((Fin k → ℂ) × ℂ)) FF ga
      (secondFamilyCharacterIdentification k x) ↔
      fa f x.1 = x.1 ∧
        Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ f.right.toAdd.val * x.2 = x.2 := by
  change dualAction _ _ ga f (secondFamilyCharacterIdentification k x) = _ ↔ _
  rw [secondFamilyCharacterIdentification_action]
  constructor
  · intro heq
    have heq' := (secondFamilyCharacterIdentification k).injective heq
    exact ⟨congrArg Prod.fst heq', congrArg Prod.snd heq'⟩
  · rintro ⟨hfst, hsnd⟩
    rw [hfst, hsnd]

/-- Under positivity of m, primality of k,
m less than k, primality of p, p congruent to one modulo k,
and order k for r, [the root-of-unity phase of f equals one if and only if
f maps to the identity in the first-family finite quotient](goal). -/
lemma secondFamily_phase_eq_one_iff (f : FF) :
    Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ f.right.toAdd.val = 1 ↔
      firstFamilyFiniteQuotient m k (secondFamilyParameterProof m k h hk hmk)
        p hp hpk r hr f = 1 := by
  let : NeZero (k^2) := ⟨(pow_pos hk.pos 2).ne'⟩
  let : NeZero k := ⟨hk.ne_zero⟩
  have hroot : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))) k := by
    exact Complex.isPrimitiveRoot_exp k hk.ne_zero
  rw [hroot.pow_eq_one_iff_dvd]
  have hq : firstFamilyFiniteQuotient m k (secondFamilyParameterProof m k h hk hmk)
      p hp hpk r hr f = 1 ↔ (f.right.toAdd.val : ZMod k) = 0 := by
    change Multiplicative.ofAdd
      ((ZMod.castHom (show k ∣ k^2 from ⟨k, by ring⟩) (ZMod k)) f.right.toAdd) = 1 ↔ _
    change (ZMod.castHom (show k ∣ k^2 from ⟨k, by ring⟩) (ZMod k)) f.right.toAdd = 0 ↔ _
    have heq : (ZMod.castHom (show k ∣ k^2 from ⟨k, by ring⟩) (ZMod k)) f.right.toAdd =
        (f.right.toAdd.val : ZMod k) := by
      calc
        _ = (ZMod.castHom (show k ∣ k^2 from ⟨k, by ring⟩) (ZMod k))
            (f.right.toAdd.val : ZMod (k^2)) :=
          congrArg _ (ZMod.natCast_zmod_val f.right.toAdd).symm
        _ = _ := map_natCast _ _
    rw [heq]
  rw [hq]
  exact (ZMod.natCast_eq_zero_iff _ _).symm

/-- Fix [a nonzero complex coordinate vector x](hyp:x). If m is positive, k is prime,
m is less than k, p is prime, p is one modulo k, and
r has order k, [the stabilizer of the character with nonzero vector coordinate
x and arbitrary scalar coordinate w equals the first-family stabilizer of x](goal). -/
lemma secondFamilyCharacterStabilizer_nonzero (x : {x : Fin k → ℂ // x ≠ 0}) (w : ℂ) :
    semidirectStabilizer (Multiplicative ((Fin k → ℂ) × ℂ)) FF ga
      (secondFamilyCharacterIdentification k (x.1, w)) = MulAction.stabilizer FF x.1 := by
  ext f
  rw [secondFamilyCharacterStabilizer_mem]
  constructor
  · exact fun hf ↦ hf.1
  · intro hf
    have hright := (firstFamily_stabilizer_le_vectorGroup m k
      (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr x.1 x.2).1 f hf
    exact ⟨hf, by simp [hright]⟩

/-- Assuming m is positive, k is prime,
m is less than k, p is prime, p is one modulo k,
r has order k, and [w is nonzero](hyp:hw), [the stabilizer of the character
with zero vector coordinate and scalar coordinate w is the kernel of the first-family
finite quotient](goal). -/
lemma secondFamilyCharacterStabilizer_zero_nonzero (w : ℂ) (hw : w ≠ 0) :
    semidirectStabilizer (Multiplicative ((Fin k → ℂ) × ℂ)) FF ga
      (secondFamilyCharacterIdentification k (0, w)) =
    (firstFamilyFiniteQuotient m k (secondFamilyParameterProof m k h hk hmk)
      p hp hpk r hr).ker := by
  ext f
  rw [secondFamilyCharacterStabilizer_mem]
  simp only [map_zero, true_and, MonoidHom.mem_ker]
  rw [← secondFamily_phase_eq_one_iff]
  exact ⟨fun hf ↦ (mul_right_cancel₀ hw (hf.trans (one_mul w).symm)),
    fun hf ↦ by rw [hf, one_mul]⟩

/-- [The character corresponding to zero vector and scalar coordinates is the trivial
character, which takes the value one everywhere](goal). -/
lemma secondFamilyCharacterIdentification_zero :
    secondFamilyCharacterIdentification k (0, 0) =
      (1 : PontryaginDual (Multiplicative ((Fin k → ℂ) × ℂ))) := by
  apply PontryaginDual.ext
  intro t
  apply Circle.coe_injective
  exact (secondFamilyCharacterIdentification_apply k (0, 0) t.toAdd).trans
    (by simp [complexCharacterIdentification_zero])

/-- Fix [a nonzero complex coordinate vector x](hyp:x). Suppose m is positive, k is prime,
m is less than k, p is prime, p is one modulo k, and
r has order k. If [the irreducible representation lies over the character
with nonzero vector coordinate x and scalar coordinate w](hyp:hx), then [its complex
dimension is k squared times p raised to the first-family stabilizer codimension of x](goal). -/
lemma secondFamily_irreducible_finrank_of_nonzero
    (π : GroupIrreducibleRepresentation (secondFamilyGroup m h k hk hmk p hp hpk r hr))
    (x : {x : Fin k → ℂ // x ≠ 0}) (w : ℂ)
    (hx : liesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF ga π
      (secondFamilyCharacterIdentification k (x.1, w))) :
    Module.finrank ℂ π.1.H = k^2 *
      (firstFamilyPrime m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr)^
      (firstFamilyCodimension m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr x) := by
  obtain ⟨ρ, U, hU⟩ := littleGroup_exhaustion_of_liesOver
    (Multiplicative ((Fin k → ℂ) × ℂ)) FF ga π (secondFamilyCharacterIdentification k (x.1, w)) hx
  let S := semidirectStabilizer (Multiplicative ((Fin k → ℂ) × ℂ)) FF ga
    (secondFamilyCharacterIdentification k (x.1, w))
  have hS : S = MulAction.stabilizer FF x.1 :=
    secondFamilyCharacterStabilizer_nonzero m h k hk hmk p hp hpk r hr x w
  have hcomm : ∀ a b : S, a*b=b*a := by
    intro a b
    have ha : a.1 ∈ MulAction.stabilizer FF x.1 := by rw [← hS]; exact a.2
    have hb : b.1 ∈ MulAction.stabilizer FF x.1 := by rw [← hS]; exact b.2
    apply Subtype.ext
    exact congrArg (fun c : MulAction.stabilizer FF x.1 ↦ c.1)
      ((firstFamily_stabilizer_le_vectorGroup m k (secondFamilyParameterProof m k h hk hmk)
        p hp hpk r hr x.1 x.2).2 ⟨a.1, ha⟩ ⟨b.1, hb⟩)
  let : CommGroup S := { (inferInstance : Group S) with mul_comm := hcomm }
  let : FiniteDimensional ℂ ρ.1.H := finiteGroupUnitary_finiteDimensional ρ.1 ρ.2
  have hρdim : Module.finrank ℂ ρ.1.H = 1 := abelian_irreducible_finrank_eq_one ρ
  have hdim := U.toLinearEquiv.finrank_eq
  change Module.finrank ℂ (inducedCovariantSpace FF S ρ.1) = Module.finrank ℂ π.1.H at hdim
  rw [inducedCovariantSpace_finrank, hρdim, mul_one] at hdim
  exact hdim.symm.trans ((congrArg (fun T : Subgroup FF ↦ T.index) hS).trans
    (firstFamilyStabilizer_index m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr x))

/-- Suppose m is positive, k is prime,
m is less than k, p is prime, p is one modulo k, and
r has order k. If [w is nonzero](hyp:hw) and [the irreducible representation
lies over the character with zero vector coordinate and scalar coordinate w](hyp:hx),
then [its complex dimension equals k](goal). -/
lemma secondFamily_irreducible_finrank_of_zero_nonzero
    (π : GroupIrreducibleRepresentation (secondFamilyGroup m h k hk hmk p hp hpk r hr))
    (w : ℂ) (hw : w ≠ 0)
    (hx : liesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF ga π
      (secondFamilyCharacterIdentification k (0, w))) :
    Module.finrank ℂ π.1.H = k := by
  obtain ⟨ρ, U, hU⟩ := littleGroup_exhaustion_of_liesOver
    (Multiplicative ((Fin k → ℂ) × ℂ)) FF ga π (secondFamilyCharacterIdentification k (0, w)) hx
  let S := semidirectStabilizer (Multiplicative ((Fin k → ℂ) × ℂ)) FF ga
    (secondFamilyCharacterIdentification k (0, w))
  have hS : S = (firstFamilyFiniteQuotient m k (secondFamilyParameterProof m k h hk hmk)
      p hp hpk r hr).ker :=
    secondFamilyCharacterStabilizer_zero_nonzero m h k hk hmk p hp hpk r hr w hw
  have hcomm : ∀ a b : S, a*b=b*a := by
    intro a b
    apply Subtype.ext
    exact congrArg (fun c : (firstFamilyFiniteQuotient m k
      (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr).ker ↦ c.1)
      (firstFamilyFiniteQuotient_ker_commutative m k
        (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr
        ⟨a.1, by rw [← hS]; exact a.2⟩ ⟨b.1, by rw [← hS]; exact b.2⟩)
  let : CommGroup S := { (inferInstance : Group S) with mul_comm := hcomm }
  let : FiniteDimensional ℂ ρ.1.H := finiteGroupUnitary_finiteDimensional ρ.1 ρ.2
  have hρdim : Module.finrank ℂ ρ.1.H = 1 := abelian_irreducible_finrank_eq_one ρ
  have hdim := U.toLinearEquiv.finrank_eq
  change Module.finrank ℂ (inducedCovariantSpace FF S ρ.1) = Module.finrank ℂ π.1.H at hdim
  rw [inducedCovariantSpace_finrank, hρdim, mul_one] at hdim
  exact hdim.symm.trans ((congrArg (fun T : Subgroup FF ↦ T.index) hS).trans
    (firstFamilyFiniteQuotient_ker_index m k (secondFamilyParameterProof m k h hk hmk)
      p hp hpk r hr))

/-- Assume m is positive, k is prime,
m is less than k, p is prime, p is one modulo k, and
r has order k. If [the irreducible representation lies over the character
with both coordinates zero](hyp:hx), then [its complex dimension is either one or k](goal). -/
lemma secondFamily_irreducible_finrank_of_zero_zero
    (π : GroupIrreducibleRepresentation (secondFamilyGroup m h k hk hmk p hp hpk r hr))
    (hx : liesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF ga π
      (secondFamilyCharacterIdentification k (0, 0))) :
    Module.finrank ℂ π.1.H = 1 ∨ Module.finrank ℂ π.1.H = k := by
  have hx1 : liesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF ga π
      (1 : PontryaginDual (Multiplicative ((Fin k → ℂ) × ℂ))) := by
    rw [← secondFamilyCharacterIdentification_zero k]
    exact hx
  have hirr := (trivialCharacter_factor_representation
    (Multiplicative ((Fin k → ℂ) × ℂ)) FF ga π hx1).2
  exact firstFamilyFinite_irreducible_finrank_of_prime m k
    (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr hk
    ⟨restrictUnitary π.1 SemidirectProduct.inr continuous_of_discreteTopology, hirr⟩

end Papers.PedersenFellMooreRanks










