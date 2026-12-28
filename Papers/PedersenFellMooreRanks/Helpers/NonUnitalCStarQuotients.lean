module
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Algebra.Star.TransferInstance
public import Papers.LiminaryCharacterization20261113.Helpers.ClosedIdealQuotient

/-!
# C*-quotients by closed two-sided *-ideals

The module `Papers.PedersenFellMooreRanks.NonUnitalCStarQuotients` supplies a paper-specific
interface over the actual algebraic quotient by a closed two-sided ideal. A wrapper retains each
`RingCon.Quotient` class as its sole carrier field, avoiding competing quotient operations. The
C*-structure is transported from the Banach quotient by the closed ideal, which is a C*-algebra by
`Papers.LiminaryCharacterization20261113.Helpers.ClosedIdealQuotient`. The quotient map, the norm
formula, the identification of the kernel, and unique factorization are proved from it.
The positive-lift conclusion is proved in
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

/-- For [a closed two-sided *-ideal I](hyp:I), the [Banach quotient by I](goal) is the quotient
of the underlying Banach space, with the distance to the ideal as its norm. -/
abbrev NormedQuotient (I : ClosedStarIdeal A) :=
  LiminaryCharacterization20261113.Helpers.ClosedIdealQuotient I.ideal I.isClosed

/-- For [a closed two-sided *-ideal I](hyp:I), [the algebraic quotient and the Banach quotient by
I have the same elements](goal), namely the cosets of I. -/
def toNormedQuotient (I : ClosedStarIdeal A) : CStarQuotient I ≃ NormedQuotient I where
  toFun q := Quotient.liftOn' q.algebraicClass
    (Submodule.Quotient.mk (p := LiminaryCharacterization20261113.Helpers.closedIdealSubmodule
      I.ideal I.isClosed)) fun a b h ↦ (Submodule.Quotient.eq _).mpr
        ((TwoSidedIdeal.rel_iff I.ideal a b).mp h)
  invFun q := Quotient.liftOn' q (quotientClass I) fun a b h ↦
    congrArg CStarQuotient.mk (Quotient.sound' ((TwoSidedIdeal.rel_iff I.ideal a b).mpr
      ((Submodule.quotientRel_def _).mp h)))
  left_inv := by
    rintro ⟨q⟩
    induction q using Quotient.inductionOn'
    rfl
  right_inv q := by
    induction q using Quotient.inductionOn'
    rfl

/-- For [a closed two-sided *-ideal I](hyp:I), [the quotient by I is a ring](goal), with the
operations induced from representatives. -/
noncomputable instance quotientRing (I : ClosedStarIdeal A) : NonUnitalRing (CStarQuotient I) :=
  (toNormedQuotient I).nonUnitalRing

/-- Blackadar §II.5.1.1(i),(iv): for [a closed two-sided *-ideal I](hyp:I), [the quotient by I is
a C*-algebra](goal). Its norm is the distance to the ideal. -/
noncomputable instance quotientCStarStructure (I : ClosedStarIdeal A) :
    NonUnitalCStarAlgebra (CStarQuotient I) :=
  let e := toNormedQuotient I
  letI : NonUnitalNormedRing (CStarQuotient I) :=
    NonUnitalNormedRing.induced _ _ e.ringEquiv e.injective
  letI : StarRing (CStarQuotient I) := e.starRing
  letI : Module ℂ (CStarQuotient I) := e.module ℂ
  have hsmul (c : ℂ) (x : CStarQuotient I) : e (c • x) = c • e x := e.apply_symm_apply _
  have hmul (x y : CStarQuotient I) : e (x * y) = e x * e y := e.apply_symm_apply _
  have hstar (x : CStarQuotient I) : e (star x) = star (e x) := e.apply_symm_apply _
  letI : NormedSpace ℂ (CStarQuotient I) :=
    { norm_smul_le := fun c x ↦ by
        change ‖e (c • x)‖ ≤ ‖c‖ * ‖e x‖
        rw [hsmul]
        exact norm_smul_le c (e x) }
  have hiso : Isometry e := AddMonoidHomClass.isometry_of_norm e.ringEquiv fun _ ↦ rfl
  { __ := (inferInstance : NonUnitalNormedRing (CStarQuotient I))
    __ := (inferInstance : StarRing (CStarQuotient I))
    __ := (inferInstance : NormedSpace ℂ (CStarQuotient I))
    complete := ((completeSpace_iff_isComplete_range hiso.isUniformInducing).mpr (by
      rw [e.surjective.range_eq]
      exact isComplete_univ)).complete
    norm_mul_self_le := fun x ↦ by
      change ‖e x‖ * ‖e x‖ ≤ ‖e (star x * x)‖
      rw [hmul, hstar]
      exact CStarRing.norm_mul_self_le _
    smul_assoc := fun c x y ↦ e.injective (by
      rw [smul_eq_mul, smul_eq_mul, hmul, hsmul, hsmul, hmul, smul_mul_assoc])
    smul_comm := fun c x y ↦ e.injective (by
      rw [smul_eq_mul, smul_eq_mul, hsmul, hmul, hmul, hsmul, mul_smul_comm])
    star_smul := fun c x ↦ e.injective (by
      rw [hstar, hsmul, hsmul, hstar, star_smul]) }

/-- The quotient order is the canonical spectral order on its C*-algebra structure. -/
noncomputable instance quotientPartialOrder (I : ClosedStarIdeal A) :
    PartialOrder (CStarQuotient I) := CStarAlgebra.spectralOrder _

/-- The canonical spectral order is compatible with the involution. -/
instance quotientStarOrderedRing (I : ClosedStarIdeal A) :
    StarOrderedRing (CStarQuotient I) := CStarAlgebra.spectralOrderedRing _

/-- For [a closed two-sided *-ideal I](hyp:I), the [canonical quotient *-homomorphism](goal)
sends each element to its coset. -/
def quotientMap (I : ClosedStarIdeal A) : A →⋆ₙₐ[ℂ] CStarQuotient I where
  toFun := quotientClass I
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- [The canonical map sends each element to its actual algebraic quotient class](goal). -/
theorem quotientMap_spec (I : ClosedStarIdeal A) (a : A) :
    quotientMap I a = quotientClass I a := rfl

/-- [The canonical quotient *-homomorphism onto the quotient by I is surjective](goal). -/
theorem quotientMap_surjective (I : ClosedStarIdeal A) :
    Function.Surjective (quotientMap I) := by
  intro q
  obtain ⟨a, ha⟩ := quotientClass_surjective I q
  refine ⟨a, ?_⟩
  rw [quotientMap_spec]
  exact ha

/-- Blackadar §II.5.1.1(iii): [the quotient norm is the infimum of norms in a coset](goal). This
fixes the quotient topology used on its representation dual. -/
theorem quotientNorm_eq (I : ClosedStarIdeal A) (a : A) :
    ‖quotientMap I a‖ = sInf {r : ℝ | ∃ b : A, b ∈ I.ideal ∧ r = ‖a + b‖} := by
  change ‖(Submodule.Quotient.mk a : NormedQuotient I)‖ = _
  rw [LiminaryCharacterization20261113.Helpers.norm_mk_closedIdealQuotient,
    Metric.infDist_eq_iInf, iInf]
  congr 1
  ext r
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨-b.1, neg_mem b.2, ?_⟩
    change dist a b.1 = _
    rw [dist_eq_norm, sub_eq_add_neg]
  · rintro ⟨b, hb, rfl⟩
    refine ⟨⟨-b, neg_mem hb⟩, ?_⟩
    change dist a (-b) = _
    rw [dist_eq_norm, sub_neg_eq_add]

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



