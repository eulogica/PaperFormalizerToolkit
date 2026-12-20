module
public import Papers.PedersenFellMooreRanks.Helpers.Stabilizers
public import Papers.PedersenFellMooreRanks.Helpers.Induced
public import Papers.PedersenFellMooreRanks.Helpers.DistinguishedLinearAction
public import Papers.PedersenFellMooreRanks.Helpers.DistinguishedIrreducibility

/-!
# The distinguished representation and piece characters
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Set
-- @env: S5
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)

/-- If 0 < m < k, p is prime, p is congruent to one modulo k,
and the invertible residue r modulo p has order k, [the finite first-family group has
a strongly continuous unitary action on complex k-dimensional Euclidean space in which vector
elements act diagonally by the prescribed finite-field phases and the chosen generator acts
by the cyclic coordinate shift](goal). -/
lemma distinguishedAction_exists :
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
  exact distinguishedActionData_exists m k h p hp hpk r hr

-- @node: def:tau
/-- For [natural numbers m and k](hyp:m,k) with [0 < m < k](hyp:h),
[a prime p](hyp:p,hp) that [is congruent to one modulo k](hyp:hpk), and
[an invertible residue r modulo p](hyp:r) of [order k](hyp:hr), the
[distinguished unitary representation of the finite first-family group](goal) has
[complex k-dimensional Euclidean space as its carrier](step:1),
[the chosen diagonal-phase and cyclic-shift action as its operators](step:2),
[preservation of the identity](step:3), [preservation of multiplication](step:4),
[unitary operators](step:5), and [continuous orbit maps](step:6). -/
noncomputable def distinguishedRepresentation : GroupUnitaryRepresentation
  (FirstFamilyFiniteGroup m k h p hp hpk r hr) where
  H := EuclideanSpace ℂ (Fin k)
  op := fun g ↦ Classical.choose (distinguishedAction_exists m k h p hp hpk r hr) g
  map_one := (Classical.choose (distinguishedAction_exists m k h p hp hpk r hr)).map_one
  map_mul := (Classical.choose (distinguishedAction_exists m k h p hp hpk r hr)).map_mul
  isUnitary := (Classical.choose_spec (distinguishedAction_exists m k h p hp hpk r hr)).1
  stronglyContinuous := (Classical.choose_spec (distinguishedAction_exists m k h p hp hpk r hr)).2.1
  -- @realizes \tau(specified diagonal phase and unscaled cyclic shift)

namespace Assumptions
-- @node: helper:legacy-pin-21
/-- For [a natural number p](hyp:p) that [is positive](hyp:hp), the
[integer-representative phase convention](goal) requires the phase of every residue modulo p
to equal the complex exponential of 2πi times any integer representative divided by p. -/
def pin_21 (p : ℕ) (hp : 0 < p) : Prop :=
  ∀ (u : ZMod p) (a : ℤ), (a : ZMod p) = u →
    finiteFieldPhase p hp u = Complex.exp ((a : ℂ) * 2 * Real.pi * Complex.I / (p : ℂ))

/-- For [a natural number p](hyp:p) that [is positive](hyp:hp), the
[canonical phase convention](goal) is the requirement that the phase of every residue modulo p
equal the complex exponential of 2πi times any integer representative divided by p. -/
-- @node: ass:pin-36
def pin_36 (p : ℕ) (hp : 0 < p) : Prop := pin_21 p hp
end Assumptions

/-- If 0 < m < k, p is prime, p is congruent to one modulo k,
and the invertible residue r modulo p has order k, [the distinguished representation
of the finite first-family group is irreducible](goal). -/
lemma distinguishedRepresentation_irreducible : (distinguishedRepresentation m k h p hp hpk r
  hr).IsIrreducible :=
  by
    have hData := Classical.choose_spec (distinguishedAction_exists m k h p hp hpk r hr)
    exact distinguishedActionData_irreducible m k h p hp hpk r hr
      (Classical.choose (distinguishedAction_exists m k h p hp hpk r hr))
      hData.1 hData.2.2.1 hData.2.2.2

/-- For [natural numbers m and k](hyp:m,k) with [0 < m < k](hyp:h),
[a prime p](hyp:p,hp) that [is congruent to one modulo k](hyp:hpk),
[an invertible residue r modulo p](hyp:r) of [order k](hyp:hr), and
[a nonzero complex coordinate vector x of length k](hyp:x), a [first-family piece](goal) is a
finite set of coordinate indices that [is nonempty](step:1) and [is the full equivalence class
of one of its indices under equality of the coordinate functionals restricted to the vector
components of elements stabilizing x](step:2). -/
def FirstFamilyPiece (x : {x : Fin k → ℂ // x ≠ 0}) :=
  {C : Finset (Fin k) // C.Nonempty ∧ ∃ j ∈ C, ∀ i,
    i ∈ C ↔ ∀ n : MulAction.stabilizer (FirstFamilyFiniteGroup m k h p hp hpk r hr) x.1,
      firstFamilyV m k h p hp hpk r hr (i.1 : ℤ) n.1.left.toAdd =
        firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n.1.left.toAdd}
  -- @realizes C(nonempty full equivalence class of restricted functionals)

/-- Fix [a nonzero complex coordinate vector x](hyp:x). If 0 < m < k, p is prime, p is congruent to one modulo k,
and the invertible residue r modulo p has order k, then for every nonzero complex
coordinate vector x of length k and every first-family piece C at x, [there is a continuous
circle-valued character on the stabilizer of x whose complex value at each stabilizer element
is the prescribed finite-field phase of the coordinate functional at every index in C](goal). -/
lemma pieceCharacter_exists (x : {x : Fin k → ℂ // x ≠ 0}) (C : FirstFamilyPiece m k h p hp hpk r
  hr x) :
    ∃ χ : PontryaginDual (MulAction.stabilizer (FirstFamilyFiniteGroup m k h p hp hpk r hr) x.1),
      ∀ n j, j ∈ C.1 → (χ n : ℂ) =
        finiteFieldPhase (firstFamilyPrime m k h p hp hpk r hr) (firstFamilyPrimeFact m k h p hp
          hpk r hr).out.pos
          (firstFamilyV m k h p hp hpk r hr (j.1 : ℤ) n.1.left.toAdd) := by
  classical
  let P := firstFamilyPrime m k h p hp hpk r hr
  let N := FirstFamilyVectorGroup m k h p hp hpk r hr
  let S := MulAction.stabilizer (FirstFamilyFiniteGroup m k h p hp hpk r hr) x.1
  letI : NeZero P := ⟨(firstFamilyPrimeFact m k h p hp hpk r hr).out.ne_zero⟩
  obtain ⟨j₀, hj₀, hpiece⟩ := C.2.2
  let left : S →* Multiplicative N := {
    toFun n := n.1.left
    map_one' := rfl
    map_mul' n l := by
      have hn := (firstFamily_stabilizer_le_vectorGroup m k h p hp hpk r hr x.1 x.2).1 n.1 n.2
      change n.1.left * firstFamilyCyclicAction m k h p hp hpk r hr n.1.right l.1.left =
        n.1.left * l.1.left
      rw [hn, map_one]
      rfl }
  let ψ : AddChar N ℂ :=
    (finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos).compAddMonoidHom
      (firstFamilyV m k h p hp hpk r hr (j₀.1 : ℤ)).toAddMonoidHom
  let ψC : AddChar N Circle := AddChar.circleEquivComplex.symm ψ
  let χ : PontryaginDual S :=
    ContinuousMonoidHom.mk (ψC.toMonoidHom.comp left) continuous_of_discreteTopology
  have hformula (n : S) : (χ n : ℂ) =
      finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
        (firstFamilyV m k h p hp hpk r hr (j₀.1 : ℤ) n.1.left.toAdd) := by
    change (AddChar.circleEquivComplex ψC) n.1.left.toAdd = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  refine ⟨χ, ?_⟩
  intro n j hj
  rw [hformula]
  exact congrArg (finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos)
    (((hpiece j).mp hj) n).symm

/-- For [natural numbers m and k](hyp:m,k) with [0 < m < k](hyp:h),
[a prime p](hyp:p,hp) that [is congruent to one modulo k](hyp:hpk),
[an invertible residue r modulo p](hyp:r) of [order k](hyp:hr),
[a nonzero complex coordinate vector x of length k](hyp:x), and
[a first-family piece C at x](hyp:C), the [piece character](goal) is a chosen continuous
circle-valued character of the stabilizer of x agreeing with the prescribed finite-field
phase at every coordinate index in C. -/
noncomputable def firstFamilyPieceCharacter (x : {x : Fin k → ℂ // x ≠ 0})
    (C : FirstFamilyPiece m k h p hp hpk r hr x) :=
  Classical.choose (pieceCharacter_exists m k h p hp hpk r hr x C)
  -- @realizes \chi_C(character on the actual x-dependent stabilizer)


end Papers.PedersenFellMooreRanks
