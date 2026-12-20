module
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# C*-quotients by closed two-sided *-ideals

The module `Papers.PedersenFellMooreRanks.NonUnitalCStarQuotients` supplies a paper-specific
interface over the actual algebraic quotient by a closed two-sided ideal. A wrapper retains each
`RingCon.Quotient` class as its sole carrier field, avoiding competing quotient operations. The
remaining cited assumptions record the quotient C*-structure, canonical map and class specification,
and quotient norm formula. Kernel identification and unique factorization are proved locally from
the actual quotient classes and map specification. The positive-lift conclusion is proved in
`Helpers/PositiveLifts.lean` from quotient-class surjectivity and the quotient *-homomorphism.
Sources: Blackadar, *Operator Algebras*,
§II.5.1.1(i),(iii),(iv) and §II.5.1.2 (corrected manuscript, DOI
10.1007/3-540-28517-2).
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks

/-- A norm-closed, complex-linear, two-sided *-ideal in a possibly nonunital C*-algebra. -/
structure ClosedStarIdeal (A : Type*) [NonUnitalCStarAlgebra A] where
  ideal : TwoSidedIdeal A
  isClosed : IsClosed (ideal : Set A)
  star_mem : ∀ ⦃a : A⦄, a ∈ ideal → star a ∈ ideal
  smul_mem : ∀ (c : ℂ) ⦃a : A⦄, a ∈ ideal → c • a ∈ ideal

namespace ClosedStarIdeal

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- A carrier wrapper for the actual algebraic quotient; no new quotient relation is introduced. -/
structure CStarQuotient (I : ClosedStarIdeal A) where
  algebraicClass : I.ideal.ringCon.Quotient

/-- For [a closed two-sided *-ideal I](hyp:I) and [an algebra element a](hyp:a),
the [quotient class of a modulo I](goal) is its algebraic coset stored in the quotient carrier. -/
def quotientClass (I : ClosedStarIdeal A) (a : A) : CStarQuotient I :=
  ⟨Quotient.mk'' a⟩

/-- For [a closed two-sided *-ideal I](hyp:I), the [canonical equivalence with the algebraic
quotient](goal) extracts the coset from the quotient carrier and inserts it back in the reverse
direction. -/
def toAlgebraicQuotient (I : ClosedStarIdeal A) :
    CStarQuotient I ≃ I.ideal.ringCon.Quotient where
  toFun := CStarQuotient.algebraicClass
  invFun := fun q ↦ ⟨q⟩
  left_inv := fun q ↦ by cases q; rfl
  right_inv := fun q ↦ rfl

/-- [Every element of the quotient carrier modulo I is the quotient class of some element
of the original algebra](goal). -/
theorem quotientClass_surjective (I : ClosedStarIdeal A) :
    Function.Surjective (quotientClass I) := by
  intro q
  rcases q with ⟨q⟩
  rcases Quotient.exists_rep q with ⟨a, rfl⟩
  exact ⟨a, rfl⟩

/-- Blackadar §II.5.1.1(i),(iv): the quotient has its inherited C*-algebra structure. The wrapper
keeps its algebraic carrier tied to the `RingCon.Quotient` classes above. -/
axiom quotientCStarStructure (I : ClosedStarIdeal A) : NonUnitalCStarAlgebra (CStarQuotient I)
attribute [instance] quotientCStarStructure

/-- The quotient order is the canonical spectral order on its C*-algebra structure. -/
noncomputable instance quotientPartialOrder (I : ClosedStarIdeal A) :
    PartialOrder (CStarQuotient I) := CStarAlgebra.spectralOrder _

/-- The canonical spectral order is compatible with the involution. -/
instance quotientStarOrderedRing (I : ClosedStarIdeal A) :
    StarOrderedRing (CStarQuotient I) := CStarAlgebra.spectralOrderedRing _

/-- The canonical quotient *-homomorphism. -/
axiom quotientMap (I : ClosedStarIdeal A) : A →⋆ₙₐ[ℂ] CStarQuotient I

/-- The canonical map sends each element to its actual algebraic quotient class. -/
axiom quotientMap_spec (I : ClosedStarIdeal A) (a : A) :
  quotientMap I a = quotientClass I a
/-- [The canonical quotient *-homomorphism onto the quotient by I is surjective](goal). -/
theorem quotientMap_surjective (I : ClosedStarIdeal A) :
    Function.Surjective (quotientMap I) := by
  intro q
  obtain ⟨a, ha⟩ := quotientClass_surjective I q
  refine ⟨a, ?_⟩
  rw [quotientMap_spec]
  exact ha

/-- Blackadar §II.5.1.1(iii): the quotient norm is the infimum of norms in a coset. This fixes the
quotient topology used on its representation dual. -/
axiom quotientNorm_eq (I : ClosedStarIdeal A) (a : A) :
  ‖quotientMap I a‖ = sInf {r : ℝ | ∃ b : A, b ∈ I.ideal ∧ r = ‖a + b‖}

/-- [The elements sent to zero by the canonical quotient map are exactly the elements
of the closed ideal I](goal). -/
theorem quotientMap_ker (I : ClosedStarIdeal A) :
    {a : A | quotientMap I a = 0} = (I.ideal : Set A) := by
  ext a
  change quotientMap I a = 0 ↔ a ∈ I.ideal
  have hz : quotientClass I (0:A) = (0:CStarQuotient I) := by
    rw [← quotientMap_spec]
    exact map_zero (quotientMap I)
  rw [quotientMap_spec, ←hz]
  constructor
  · intro h
    exact Quotient.exact (congrArg CStarQuotient.algebraicClass h)
  · intro h
    apply (toAlgebraicQuotient I).injective
    exact Quotient.sound h

/-- If [the nonunital *-homomorphism φ vanishes on every element of I](hyp:hφ), then
[there is a unique nonunital *-homomorphism from the quotient by I to the target of φ
whose composition with the quotient map equals φ](goal).

This local algebraic proof supplies the conclusion of Blackadar §II.5.1.2. -/
theorem factorThroughQuotient (I : ClosedStarIdeal A) {B : Type*}
    [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B)
    (hφ : ∀ a : A, a ∈ I.ideal → φ a = 0) :
    ∃! ψ : CStarQuotient I →⋆ₙₐ[ℂ] B, ∀ a : A, ψ (quotientMap I a) = φ a := by
  classical
  let q := quotientMap I
  have hsame {a b : A} (hab : q a = q b) : φ a = φ b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hφ
    change a - b ∈ (I.ideal : Set A)
    rw [← quotientMap_ker I]
    change q (a-b) = 0
    rw [map_sub, hab, sub_self]
  let s := Function.surjInv (quotientMap_surjective I)
  have hs (x : CStarQuotient I) : q (s x) = x :=
    Function.surjInv_eq (quotientMap_surjective I) x
  let ψ : CStarQuotient I →⋆ₙₐ[ℂ] B := {
    toFun := fun x => φ (s x)
    map_zero' := by
      calc φ (s 0) = φ 0 := hsame (by simp only [hs, map_zero])
           _ = 0 := map_zero φ
    map_add' := by
      intro x y
      calc φ (s (x+y)) = φ (s x+s y) := hsame (by simp only [hs, map_add])
           _ = φ (s x) + φ (s y) := map_add φ _ _
    map_mul' := by
      intro x y
      calc φ (s (x*y)) = φ (s x*s y) := hsame (by simp only [hs, map_mul])
           _ = φ (s x) * φ (s y) := map_mul φ _ _
    map_smul' := by
      intro c x
      calc φ (s (c • x)) = φ (c • s x) := hsame (by simp only [hs, map_smul])
           _ = c • φ (s x) := map_smul φ _ _
    map_star' := by
      intro x
      calc φ (s (star x)) = φ (star (s x)) := hsame (by simp only [hs, map_star])
           _ = star (φ (s x)) := map_star φ _ }
  have hψ (a : A) : ψ (q a) = φ a := hsame (hs (q a))
  refine ⟨ψ, hψ, ?_⟩
  intro θ hθ
  apply NonUnitalStarAlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ := quotientMap_surjective I x
  exact (hθ a).trans (hψ a).symm


end ClosedStarIdeal

end Papers.PedersenFellMooreRanks



