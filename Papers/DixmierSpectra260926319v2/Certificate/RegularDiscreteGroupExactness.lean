module

public import Papers.DixmierSpectra260926319v2.Certificate.RegularExactness
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedExactnessInputs

/-!
# Exactness of the reduced crossed-product functor

Use faithful Hilbert-space representations for the coefficient algebras. The induced maps on the
regular operator closures are specified on the regular monomials. By a theorem of Kirchberg and
Wassermann, proved here, the reduced crossed products by a discrete group with exact reduced group
algebra preserve short exact sequences. -/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open scoped CStarAlgebra

universe u v w

/-- Exactness of the reduced crossed-product functor on short exact sequences
of equivariant C*-algebra maps. All three maps act on concrete regular
operator closures from faithful coefficient representations. -/
def RegularDiscreteGroupExact (Γ : Type u) [Group Γ] [DecidableEq Γ] : Prop :=
  ∀ (I D Q : Type v)
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra Q]
    (sI : FaithfulRegularSystem.{u,v,w} Γ I)
    (sD : FaithfulRegularSystem.{u,v,w} Γ D)
    (sQ : FaithfulRegularSystem.{u,v,w} Γ Q)
    (i : I →⋆ₙₐ[ℂ] D) (q : D →⋆ₙₐ[ℂ] Q),
    sI.Equivariant sD i → sD.Equivariant sQ q → CStarShortExactPair i q →
      ∃ (iR : sI.Algebra →⋆ₙₐ[ℂ] sD.Algebra) (qR : sD.Algebra →⋆ₙₐ[ℂ] sQ.Algebra),
        sI.IsInducedMap sD i iR ∧ sD.IsInducedMap sQ q qR ∧ CStarShortExactPair iR qR

namespace FaithfulRegularSystem

variable {Γ A B : Type*} [Group Γ] [DecidableEq Γ] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] (s : FaithfulRegularSystem Γ A) {t : FaithfulRegularSystem Γ B}
  {f : A →⋆ₙₐ[ℂ] B}

/-- The monomials of the reduced crossed product. -/
def monomials : CovariantMonomials s.action s.Algebra where
  toLinear g := s.finite.comp (Finsupp.lsingle g)
  mul_eq g h a b := by
    change s.finite (Finsupp.single g a) * s.finite (Finsupp.single h b) =
      s.finite (Finsupp.single _ _)
    rw [finite_single, finite_single, finite_single, monomial_mul]
  star_eq g a := by
    change star (s.finite (Finsupp.single g a)) = s.finite (Finsupp.single _ _)
    rw [finite_single, finite_single, star_monomial]

lemma monomials_toLinear (g : Γ) (a : A) : s.monomials.toLinear g a = s.monomial g a :=
  s.finite_single g a

lemma finiteSum_monomials : s.monomials.finiteSum = s.finite := Finsupp.lhom_ext fun g a ↦ by
  rw [CovariantMonomials.finiteSum_single]
  rfl

variable {s}

/-- An injective equivariant map of the coefficients induces an injective map. -/
theorem Equivariant.injective_map (hf : s.Equivariant t f) (hfi : Function.Injective f)
    {F : s.Algebra →⋆ₙₐ[ℂ] t.Algebra}
    (hF : ∀ a, F (s.finite a) = t.finite (a.mapRange f (map_zero f))) : Function.Injective F := by
  have h1 (x : s.Algebra) : ‖F x‖ = ‖x‖ := by
    refine DenseRange.induction_on (p := fun x ↦ ‖F x‖ = ‖x‖) s.denseRange_finite x ?_ fun a ↦ ?_
    · exact isClosed_eq (map_continuous F).norm continuous_norm
    · rw [hF, hf.norm_finite_mapRange hfi]
  exact (AddMonoidHomClass.isometry_of_norm F h1).injective

/-- A surjective equivariant map of the coefficients induces a surjective map. -/
theorem surjective_map (hfs : Function.Surjective f) {F : s.Algebra →⋆ₙₐ[ℂ] t.Algebra}
    (hF : ∀ a, F (s.finite a) = t.finite (a.mapRange f (map_zero f))) : Function.Surjective F := by
  have h1 : DenseRange F := by
    refine t.denseRange_finite.mono ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := Finsupp.mapRange_surjective f (map_zero f) hfs b
    exact ⟨s.finite a, hF a⟩
  exact Set.range_eq_univ.mp ((isClosed_range_starHom F).closure_eq.symm.trans h1.closure_eq)

end FaithfulRegularSystem

/-- Kirchberg and Wassermann, *Exact groups and continuous bundles of
C*-algebras*, Math. Ann. **315** (1999), 169–203, Definition on p. 170
and Theorem 5.2. This is the forward implication used in §6.2.
DOI: 10.1007/s002080050364. The proof uses the comultiplication of the reduced
crossed product, the exact sequence of its tensor products with the reduced group
algebra, and the compression to the diagonal. -/
theorem kirchbergWassermann1999_theorem_5_2_exact_regular_action_sequences
    (Γ : Type u) [Group Γ] [DecidableEq Γ]
    (hΓ : CStarExact.{u, max u w} (ReducedRegularGroupAlgebra Γ)) :
    RegularDiscreteGroupExact.{u,v,w} Γ := by
  intro I D Q _ _ _ sI sD sQ i q hi hq ⟨hinj, hsurj, hker⟩
  obtain ⟨iR, hiR⟩ := hi.exists_map
  obtain ⟨qR, hqR⟩ := hq.exists_map
  have hiRi := hi.injective_map hinj hiR
  refine ⟨iR, qR, .of_finite hiR, .of_finite hqR, hiRi, sD.surjective_map hsurj hqR,
    fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · have hnd : DenseRange sI.monomials.finiteSum := by
      rw [sI.finiteSum_monomials]
      exact sI.denseRange_finite
    have hmd : DenseRange sD.monomials.finiteSum := by
      rw [sD.finiteSum_monomials]
      exact sD.denseRange_finite
    refine CovariantMonomials.mem_range_of_apply_eq_zero (n := sI.monomials) (m := sD.monomials)
      hΓ hnd hmd (fun g b ↦ ?_) hiRi hi hsurj hker (fun c ↦ ?_) sQ hq qR (fun a ↦ ?_) hx
    · rw [sI.monomials_toLinear, sD.monomials_toLinear]
      exact FaithfulRegularSystem.IsInducedMap.of_finite hiR g b
    · let σ : sD.Algebra →⋆ₙₐ[ℂ] (RegularHilbertL2 Γ sD.H →L[ℂ] RegularHilbertL2 Γ sD.H) :=
        NonUnitalStarSubalgebraClass.subtype _
      refine CovariantMonomials.norm_diagonalPart_le sD.monomials (σ := σ)
        (π := sD.representation) Subtype.val_injective (fun g d F t ↦ ?_) c
      rw [sD.monomials_toLinear]
      rfl
    · rw [sD.finiteSum_monomials, hqR]
  · rintro ⟨y, rfl⟩
    refine DenseRange.induction_on (p := fun y ↦ qR (iR y) = 0) sI.denseRange_finite y ?_
      fun a ↦ ?_
    · exact isClosed_eq ((map_continuous qR).comp (map_continuous iR)) continuous_const
    · rw [hiR, hqR]
      have h1 : (a.mapRange i (map_zero i)).mapRange q (map_zero q) = 0 := Finsupp.ext fun g ↦ by
        rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply]
        exact (hker _).mpr ⟨_, rfl⟩
      rw [h1, map_zero]

theorem sl3Integer_regularExact [DecidableEq SL3Integer] :
    RegularDiscreteGroupExact.{0,0,0} SL3Integer :=
  kirchbergWassermann1999_theorem_5_2_exact_regular_action_sequences SL3Integer
    sl3Integer_reducedGroupAlgebra_exact

#print axioms sl3Integer_regularExact

end Papers.DixmierSpectra260926319v2.Certificate
