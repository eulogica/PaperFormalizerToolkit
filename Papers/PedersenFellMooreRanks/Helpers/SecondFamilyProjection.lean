module
public import Papers.PedersenFellMooreRanks.Helpers.SecondFamilyDimensions
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectOrbitTopology

/-!
# The actual split quotient from the second family to the first
The extra complex line is removed by a continuous surjective group homomorphism.
The explicit product-coordinate homeomorphism records its exact multiplication law;
the extra-coordinate phase has modulus one. All these are local concrete proofs.
-/

@[expose] public section
noncomputable section

namespace Papers.PedersenFellMooreRanks
open Set
variable (m : ℕ) (h : Assumptions.second_family_parameter m)
  (k : ℕ) (hk : k.Prime) (hmk : m < k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "HH" => secondFamilyParameterProof m k h hk hmk
local notation "FF" => SecondFamilyFiniteGroup m h k hk hmk p hp hpk r hr
local notation "GA" => secondFamilyGroupAction m h k hk hmk p hp hpk r hr
local notation "HA" => firstFamilyGroupAction m k HH p hp hpk r hr
local notation "GG" => secondFamilyGroup m h k hk hmk p hp hpk r hr
local notation "HG" => firstFamilyGroup m k HH p hp hpk r hr

/-- For [a coordinate count k](hyp:k), the [normal-subgroup projection](goal) discards
the extra complex coordinate and retains the vector of k complex coordinates. -/
noncomputable def secondFamilyNormalProjection :
    Multiplicative ((Fin k → ℂ) × ℂ) →* Multiplicative (Fin k → ℂ) where
  toFun t := Multiplicative.ofAdd t.toAdd.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [discarding the extra complex coordinate commutes
with the action of any finite-group element f](goal). -/
lemma secondFamilyNormalProjection_action (f : FF) :
    (secondFamilyNormalProjection k).comp (GA.1 f).toMonoidHom =
      (HA.1 f).toMonoidHom.comp (secondFamilyNormalProjection k) := by
  apply MonoidHom.ext
  intro t
  exact congrArg (fun z : (Fin k → ℂ) × ℂ ↦ Multiplicative.ofAdd z.1)
    (Classical.choose_spec (secondFamilyGroupAction_exists m h k hk hmk p hp hpk r hr) f t)

/-- For [a positive integer m](hyp:m,h), [a prime k larger than m](hyp:k,hk,hmk),
[a prime p](hyp:p,hp) with [p congruent to 1 modulo k](hyp:hpk), and
[a unit r modulo p](hyp:r) of [order k](hyp:hr), the [group projection from the
second family to the first](goal) discards the extra complex coordinate and preserves
the finite-group component. -/
noncomputable def secondFamilyProjection : GG →* HG :=
  SemidirectProduct.map (secondFamilyNormalProjection k) (MonoidHom.id FF)
    (secondFamilyNormalProjection_action m h k hk hmk p hp hpk r hr)

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [the projection from the second-family group to
the first-family group is continuous](goal). -/
lemma secondFamilyProjection_continuous :
    Continuous (secondFamilyProjection m h k hk hmk p hp hpk r hr) := by
  have hc : Continuous (fun g : GG ↦ (g.left, g.right)) := continuous_induced_dom
  have hp : Continuous (fun g : GG ↦ (Multiplicative.ofAdd g.left.toAdd.1, g.right)) :=
    (continuous_fst.comp hc.fst).prodMk hc.snd
  exact (semidirectHomeomorphProd (Multiplicative (Fin k → ℂ)) FF HA).symm.continuous.comp hp

/-- For [a coordinate count k](hyp:k), the [normal-subgroup section](goal) embeds
a vector of k complex coordinates by adjoining a zero extra coordinate. -/
noncomputable def secondFamilyNormalSection :
    Multiplicative (Fin k → ℂ) →* Multiplicative ((Fin k → ℂ) × ℂ) where
  toFun t := Multiplicative.ofAdd (t.toAdd, 0)
  map_one' := rfl
  map_mul' t u := by
    apply Multiplicative.toAdd.injective
    change (t.toAdd + u.toAdd, (0 : ℂ)) = (t.toAdd + u.toAdd, 0+0)
    simp

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [adjoining a zero extra coordinate commutes with
the action of any finite-group element f](goal). -/
lemma secondFamilyNormalSection_action (f : FF) :
    (secondFamilyNormalSection k).comp (HA.1 f).toMonoidHom =
      (GA.1 f).toMonoidHom.comp (secondFamilyNormalSection k) := by
  apply MonoidHom.ext
  intro t
  apply Multiplicative.toAdd.injective
  have hs := Classical.choose_spec
    (secondFamilyGroupAction_exists m h k hk hmk p hp hpk r hr)
    f (Multiplicative.ofAdd (t.toAdd, 0))
  change (GA.1 f (Multiplicative.ofAdd (t.toAdd, 0))).toAdd =
    ((HA.1 f t).toAdd, Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^
      f.right.toAdd.val * 0) at hs
  change ((HA.1 f t).toAdd, (0 : ℂ)) =
    (GA.1 f (Multiplicative.ofAdd (t.toAdd, 0))).toAdd
  simpa only [mul_zero] using hs.symm

/-- For [a positive integer m](hyp:m,h), [a prime k larger than m](hyp:k,hk,hmk),
[a prime p](hyp:p,hp) with [p congruent to 1 modulo k](hyp:hpk), and
[a unit r modulo p](hyp:r) of [order k](hyp:hr), the [group section from the
first family to the second](goal) adjoins a zero extra complex coordinate and
preserves the finite-group component. -/
noncomputable def secondFamilySection : HG →* GG :=
  SemidirectProduct.map (secondFamilyNormalSection k) (MonoidHom.id FF)
    (secondFamilyNormalSection_action m h k hk hmk p hp hpk r hr)

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [the section from the first-family group into
the second-family group is continuous](goal). -/
lemma secondFamilySection_continuous :
    Continuous (secondFamilySection m h k hk hmk p hp hpk r hr) := by
  have hc : Continuous (fun g : HG ↦ (g.left, g.right)) := continuous_induced_dom
  have hp : Continuous (fun g : HG ↦ (Multiplicative.ofAdd (g.left.toAdd, (0 : ℂ)), g.right)) :=
    (hc.fst.prodMk continuous_const).prodMk hc.snd
  exact (semidirectHomeomorphProd (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA).symm.continuous.comp hp

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [embedding any first-family element g by the section
and then projecting returns g](goal). -/
lemma secondFamilyProjection_section (g : HG) :
    secondFamilyProjection m h k hk hmk p hp hpk r hr
      (secondFamilySection m h k hk hmk p hp hpk r hr g) = g := by cases g; rfl

-- keep: Preserve the verified public secondFamilyProjection_surjective interface in SecondFamilyProjection from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [every first-family group element is the projection
of a second-family group element](goal). -/
lemma secondFamilyProjection_surjective :
    Function.Surjective (secondFamilyProjection m h k hk hmk p hp hpk r hr) :=
  fun g ↦ ⟨secondFamilySection m h k hk hmk p hp hpk r hr g,
    secondFamilyProjection_section m h k hk hmk p hp hpk r hr g⟩

-- keep: Preserve the verified public secondFamilySection_injective interface in SecondFamilyProjection from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [the section sends distinct first-family group
elements to distinct second-family group elements](goal). -/
lemma secondFamilySection_injective :
    Function.Injective (secondFamilySection m h k hk hmk p hp hpk r hr) := by
  intro g j hgj
  have hh := congrArg (secondFamilyProjection m h k hk hmk p hp hpk r hr) hgj
  simpa only [secondFamilyProjection_section] using hh

/-- For [a positive integer m](hyp:m,h), [a prime k larger than m](hyp:k,hk,hmk),
[a prime p](hyp:p,hp) with [p congruent to 1 modulo k](hyp:hpk), and
[a unit r modulo p](hyp:r) of [order k](hyp:hr), the [inclusion of the additive
complex line into the second-family group](goal) places a complex number in the
extra coordinate, with zero vector and identity finite-group component. -/
noncomputable def secondFamilyExtraInclusion : Multiplicative ℂ →* GG :=
  SemidirectProduct.inl.comp {
    toFun := fun t ↦ Multiplicative.ofAdd ((0 : Fin k → ℂ), t.toAdd)
    map_one' := rfl
    map_mul' := by
      intro t u
      apply Multiplicative.toAdd.injective
      change ((0 : Fin k → ℂ), t.toAdd + u.toAdd) = (0+0, t.toAdd + u.toAdd)
      simp }

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [every second-family element g equals the inclusion
of its extra coordinate multiplied by the section of its projection](goal). -/
lemma secondFamilyExtraInclusion_mul_section (g : GG) :
    secondFamilyExtraInclusion m h k hk hmk p hp hpk r hr
      (Multiplicative.ofAdd g.left.toAdd.2) *
      secondFamilySection m h k hk hmk p hp hpk r hr
        (secondFamilyProjection m h k hk hmk p hp hpk r hr g) = g := by
  apply SemidirectProduct.ext
  · change (Multiplicative.ofAdd ((0 : Fin k → ℂ), g.left.toAdd.2)) *
      GA.1 1 (Multiplicative.ofAdd (g.left.toAdd.1, 0)) = g.left
    rw [map_one]
    apply Multiplicative.toAdd.injective
    simp
  · change (1 : FF) * g.right = g.right
    exact one_mul _

/-- For [a positive integer m](hyp:m,h), [a prime k larger than m](hyp:k,hk,hmk),
[a prime p](hyp:p,hp) with [p congruent to 1 modulo k](hyp:hpk), and
[a unit r modulo p](hyp:r) of [order k](hyp:hr), the [extra-coordinate
homeomorphism](goal) identifies the product of the complex line and the first-family
group with the second-family group by inserting the complex number as its extra coordinate. -/
noncomputable def secondFamilyExtraCoordinateHomeomorph : Multiplicative ℂ × HG ≃ₜ GG where
  toFun z := ⟨Multiplicative.ofAdd (z.2.left.toAdd, z.1.toAdd), z.2.right⟩
  invFun g := (Multiplicative.ofAdd g.left.toAdd.2,
    secondFamilyProjection m h k hk hmk p hp hpk r hr g)
  left_inv z := by rcases z with ⟨w, g⟩; cases g; rfl
  right_inv g := by cases g; rfl
  continuous_toFun := by
    have hh : Continuous (fun g : HG ↦ (g.left, g.right)) := continuous_induced_dom
    have hc : Continuous (fun z : Multiplicative ℂ × HG ↦ (z.2.left, z.2.right)) :=
      hh.comp continuous_snd
    have hcoord : Continuous (fun z : Multiplicative ℂ × HG ↦
        (Multiplicative.ofAdd (z.2.left.toAdd, z.1.toAdd), z.2.right)) :=
      (hc.fst.prodMk continuous_fst).prodMk hc.snd
    exact (semidirectHomeomorphProd (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA).symm.continuous.comp
      hcoord
  continuous_invFun := by
    have hc : Continuous (fun g : GG ↦ (g.left, g.right)) := continuous_induced_dom
    exact (continuous_snd.comp hc.fst).prodMk
      (secondFamilyProjection_continuous m h k hk hmk p hp hpk r hr)

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [projecting the second-family element with extra
coordinate w and first-family coordinate g returns g](goal). -/
lemma secondFamilyProjection_extraCoordinate (w : Multiplicative ℂ) (g : HG) :
    secondFamilyProjection m h k hk hmk p hp hpk r hr
      (secondFamilyExtraCoordinateHomeomorph m h k hk hmk p hp hpk r hr (w, g)) = g := by
  cases g
  rfl

/-- For [a positive integer m](hyp:m,h), [a prime k larger than m](hyp:k,hk,hmk),
[a prime p](hyp:p,hp) with [p congruent to 1 modulo k](hyp:hpk),
[a unit r modulo p](hyp:r) of [order k](hyp:hr), and [a finite-group element f](hyp:f),
the [extra-coordinate phase](goal) is the exponential of 2πi divided by k, raised
to the integer representative of the cyclic component of f. -/
noncomputable def secondFamilyExtraPhase (f : FF) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ f.right.toAdd.val

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [the extra-coordinate phase of any finite-group
element f has absolute value one](goal). -/
lemma secondFamilyExtraPhase_norm (f : FF) :
    ‖secondFamilyExtraPhase m h k hk hmk p hp hpk r hr f‖ = 1 := by
  rw [secondFamilyExtraPhase, norm_pow, Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I / (k : ℂ)).re = 0 := by
    simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero, one_pow]

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [multiplying elements with product coordinates
(w, g) and (v, j) gives extra coordinate w plus v times the phase of the finite-group
component of g, and first-family coordinate g times j](goal). -/
lemma secondFamilyExtraCoordinate_mul (w v : Multiplicative ℂ) (g j : HG) :
    (secondFamilyExtraCoordinateHomeomorph m h k hk hmk p hp hpk r hr).symm
      (secondFamilyExtraCoordinateHomeomorph m h k hk hmk p hp hpk r hr (w, g) *
        secondFamilyExtraCoordinateHomeomorph m h k hk hmk p hp hpk r hr (v, j)) =
      (Multiplicative.ofAdd (w.toAdd +
        secondFamilyExtraPhase m h k hk hmk p hp hpk r hr g.right * v.toAdd), g*j) := by
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    change w.toAdd + (GA.1 g.right (Multiplicative.ofAdd (j.left.toAdd, v.toAdd))).toAdd.2 = _
    exact congrArg (fun z : (Fin k → ℂ) × ℂ ↦ w.toAdd + z.2)
      (Classical.choose_spec (secondFamilyGroupAction_exists m h k hk hmk p hp hpk r hr)
        g.right (Multiplicative.ofAdd (j.left.toAdd, v.toAdd)))
  · change secondFamilyProjection m h k hk hmk p hp hpk r hr (_ * _) = g*j
    rw [map_mul, secondFamilyProjection_extraCoordinate, secondFamilyProjection_extraCoordinate]

end Papers.PedersenFellMooreRanks





