module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Tactic.NoncommRing
public import Papers.LiminaryCharacterization20261113.Helpers.ClosedIdealDistance

/-!
# Banach and star algebra structures on quotients by closed two-sided ideals

The underlying space is Mathlib's Banach quotient by a complex submodule. Multiplication
and adjoints descend from the original algebra. Only the reverse C*-norm estimate is
imported from ClosedIdealDistance; the Banach space and algebraic laws do not assume it.
-/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113.Helpers

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- In [a complex C*-algebra](hyp:A,hA), [a closed two-sided ideal](hyp:I,hI)
defines [a complex linear subspace with the same elements](goal). -/
def closedIdealSubmodule (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A)) :
    Submodule ℂ A where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  smul_mem' := smul_mem_closedTwoSidedIdeal I hI

/-- The complex subspace underlying [a closed two-sided ideal](hyp:A,hA,I,hI)
[is closed](goal). -/
instance closedIdealSubmodule_isClosed (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A)) :
    IsClosed (closedIdealSubmodule I hI : Set A) := hI

/-- For [a closed two-sided ideal in a complex C*-algebra](hyp:A,hA,I,hI), the
[quotient vector space](goal) identifies elements whose difference belongs to the ideal. -/
abbrev ClosedIdealQuotient (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A)) :=
  A ⧸ closedIdealSubmodule I hI

variable (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))

/-- For [a closed two-sided ideal in a complex C*-algebra](hyp:A,hA,I,hI), the
[quotient multiplication](goal) multiplies representatives. -/
instance closedIdealQuotient_mul : Mul (ClosedIdealQuotient I hI) where
  mul := Quotient.map₂ (· * ·) (by
    intro a b hab c d hcd
    apply (closedIdealSubmodule I hI).quotientRel_def.mpr
    have hab' := (closedIdealSubmodule I hI).quotientRel_def.mp hab
    have hcd' := (closedIdealSubmodule I hI).quotientRel_def.mp hcd
    change a * c - b * d ∈ I
    rw [show a * c - b * d = a * (c - d) + (a - b) * d by noncomm_ring]
    exact I.add_mem (I.mul_mem_left _ _ hcd') (I.mul_mem_right _ _ hab'))

/-- For [a closed two-sided ideal in a complex C*-algebra](hyp:A,hA,I,hI), the
[quotient is an associative ring without a required identity](goal). -/
instance closedIdealQuotient_nonUnitalRing : NonUnitalRing (ClosedIdealQuotient I hI) :=
  (Submodule.Quotient.mk_surjective (closedIdealSubmodule I hI)).nonUnitalRing
    Submodule.Quotient.mk rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- For [a closed two-sided ideal in a complex C*-algebra](hyp:A,hA,I,hI), the
[quotient adjoint](goal) takes the adjoint of a representative. -/
instance closedIdealQuotient_star : Star (ClosedIdealQuotient I hI) where
  star := Quotient.map star (by
    intro a b hab
    apply (closedIdealSubmodule I hI).quotientRel_def.mpr
    have hab' := (closedIdealSubmodule I hI).quotientRel_def.mp hab
    change star a - star b ∈ I
    simpa only [star_sub] using star_mem_closedTwoSidedIdeal I hI (a - b) hab')

/-- For [a closed two-sided ideal in a complex C*-algebra](hyp:A,hA,I,hI),
[the quotient adjoint is an involution reversing products and preserving sums](goal). -/
instance closedIdealQuotient_starRing : StarRing (ClosedIdealQuotient I hI) where
  star_involutive := by
    intro x
    induction x using Quotient.inductionOn with | h a =>
      exact congrArg Submodule.Quotient.mk (star_star a)
  star_mul := by
    intro x y
    induction x using Quotient.inductionOn with | h a =>
      induction y using Quotient.inductionOn with | h b =>
        exact congrArg Submodule.Quotient.mk (star_mul a b)
  star_add := by
    intro x y
    induction x using Quotient.inductionOn with | h a =>
      induction y using Quotient.inductionOn with | h b =>
        exact congrArg Submodule.Quotient.mk (star_add a b)

/-- For [a closed two-sided ideal in a complex C*-algebra](hyp:A,hA,I,hI),
[scalar multiplication on the quotient commutes with left multiplication](goal). -/
instance closedIdealQuotient_smulCommClass :
    SMulCommClass ℂ (ClosedIdealQuotient I hI) (ClosedIdealQuotient I hI) where
  smul_comm := by
    intro c x y
    induction x using Quotient.inductionOn with | h a =>
      induction y using Quotient.inductionOn with | h b =>
        exact congrArg Submodule.Quotient.mk (smul_comm c a b)

/-- For [a closed two-sided ideal in a complex C*-algebra](hyp:A,hA,I,hI),
[multiplication on the quotient respects scalar multiplication in its first factor](goal). -/
instance closedIdealQuotient_isScalarTower :
    IsScalarTower ℂ (ClosedIdealQuotient I hI) (ClosedIdealQuotient I hI) where
  smul_assoc := by
    intro c x y
    induction x using Quotient.inductionOn with | h a =>
      induction y using Quotient.inductionOn with | h b =>
        exact congrArg Submodule.Quotient.mk (smul_mul_assoc c a b)

/-- For [a closed two-sided ideal in a complex C*-algebra](hyp:A,hA,I,hI),
[the quotient adjoint conjugates complex scalars](goal). -/
instance closedIdealQuotient_starModule : StarModule ℂ (ClosedIdealQuotient I hI) where
  star_smul := by
    intro c x
    induction x using Quotient.inductionOn with | h a =>
      exact congrArg Submodule.Quotient.mk (star_smul c a)

/-- For a closed two-sided ideal in a complex C*-algebra and [an algebra element](hyp:a),
[the norm of its image in the quotient equals its distance to the ideal](goal). -/
theorem norm_mk_closedIdealQuotient (a : A) :
    ‖(Submodule.Quotient.mk a : ClosedIdealQuotient I hI)‖ = Metric.infDist a (I : Set A) :=
  QuotientAddGroup.norm_mk a

/-- For [a closed two-sided ideal in a complex C*-algebra](hyp:A,hA,I,hI),
[the quotient norm is submultiplicative](goal). -/
noncomputable instance closedIdealQuotient_nonUnitalNormedRing :
    NonUnitalNormedRing (ClosedIdealQuotient I hI) where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le x y := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have h := ((Metric.nhds_basis_ball.prod_nhds Metric.nhds_basis_ball).tendsto_iff
      Metric.nhds_basis_ball).mp (continuous_mul.tendsto (‖x‖, ‖y‖)) ε hε
    simp only [Set.mem_prod, Metric.mem_ball, and_imp, Prod.forall, Prod.exists] at h
    obtain ⟨δ₁, δ₂, ⟨h₁, h₂⟩, h⟩ := h
    obtain ⟨a, rfl, ha⟩ := Submodule.Quotient.norm_mk_lt x h₁
    obtain ⟨b, rfl, hb⟩ := Submodule.Quotient.norm_mk_lt y h₂
    simp only [Real.dist_eq, abs_sub_lt_iff] at h
    specialize h ‖a‖ ‖b‖
      ⟨by linarith, by linarith [Submodule.Quotient.norm_mk_le (closedIdealSubmodule I hI) a]⟩
      ⟨by linarith, by linarith [Submodule.Quotient.norm_mk_le (closedIdealSubmodule I hI) b]⟩
    calc
      _ ≤ ‖a‖ * ‖b‖ :=
        (Submodule.Quotient.norm_mk_le (closedIdealSubmodule I hI) (a * b)).trans
          (norm_mul_le a b)
      _ ≤ _ := (sub_lt_iff_lt_add'.mp h.1).le

/-- For [a closed two-sided ideal in a complex C*-algebra](hyp:A,hA,I,hI),
[the quotient norm satisfies the C*-identity](goal). -/
instance closedIdealQuotient_cstarRing : CStarRing (ClosedIdealQuotient I hI) :=
  CStarRing.of_le_norm_mul_star_self fun x ↦ by
    induction x using Quotient.inductionOn with | h a =>
      change ‖(Submodule.Quotient.mk a : ClosedIdealQuotient I hI)‖ *
        ‖(Submodule.Quotient.mk a : ClosedIdealQuotient I hI)‖ ≤
        ‖(Submodule.Quotient.mk (a * star a) : ClosedIdealQuotient I hI)‖
      rw [norm_mk_closedIdealQuotient, norm_mk_closedIdealQuotient, ← pow_two]
      have hstar : Metric.infDist (star a) (I : Set A) = Metric.infDist a (I : Set A) := by
        apply le_antisymm
        · apply (Metric.le_infDist ⟨0, I.zero_mem⟩).mpr
          intro b hb
          calc
            _ ≤ dist (star a) (star b) :=
              Metric.infDist_le_dist_of_mem (star_mem_closedTwoSidedIdeal I hI b hb)
            _ = dist a b := star_isometry.dist_eq a b
        · apply (Metric.le_infDist ⟨0, I.zero_mem⟩).mpr
          intro b hb
          calc
            _ ≤ dist a (star b) :=
              Metric.infDist_le_dist_of_mem (star_mem_closedTwoSidedIdeal I hI b hb)
            _ = dist (star a) b := by simpa using star_isometry.dist_eq (star a) b
      simpa only [star_star, hstar] using sq_infDist_closedIdeal_le I hI (star a)

/-- For [a closed two-sided ideal in a complex C*-algebra](hyp:A,hA,I,hI),
[its quotient, with the distance norm, is a complex C*-algebra](goal). -/
noncomputable instance closedIdealQuotient_nonUnitalCStarAlgebra :
    NonUnitalCStarAlgebra (ClosedIdealQuotient I hI) where

/-- For [a closed two-sided ideal in a complex C*-algebra](hyp:A,hA,I,hI), the
[canonical projection](goal) is a complex linear, multiplicative, adjoint-preserving map. -/
def closedIdealQuotientMap : A →⋆ₙₐ[ℂ] ClosedIdealQuotient I hI where
  toFun := Submodule.Quotient.mk
  map_zero' := rfl
  map_add' := fun _ _ ↦ rfl
  map_mul' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  map_star' := fun _ ↦ rfl

end Papers.LiminaryCharacterization20261113.Helpers
