module

public import Papers.DixmierSpectra260926319v2.Certificate.FullGroupCStarFunctoriality
public import Papers.DixmierSpectra260926319v2.Certificate.FullGroupNonexactness
public import Toolkit.Foundations.Algebra.IntegerMatrixMean
public import Papers.DixmierSpectra260926319v2.Certificate.SpatialTensorEquivalence

/-!
# The nonexactness input for the countable free-group algebra

Functoriality of the spatial tensor map makes a split retract of an
exact C*-algebra exact. The rank-two free-group algebra is such a retract
of the countable free-group algebra. The rank-two algebra is not exact by the
argument in `FullGroupNonexactness`.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open DiscreteFullGroupCStar Toolkit.Foundations.Algebra
open scoped CStarAlgebra

universe u v w

section Retract

variable {A : Type u} {B : Type w} {D E : Type*}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]

theorem minimalCStarTensorMap_in_left_natural
    (f : A →⋆ₙₐ[ℂ] B) (g : D →⋆ₙₐ[ℂ] E) (x : MinimalCStarTensor A D) :
    minimalCStarTensorMap f (NonUnitalStarAlgHom.id ℂ E)
        (minimalCStarTensorMap (NonUnitalStarAlgHom.id ℂ A) g x) =
      minimalCStarTensorMap (NonUnitalStarAlgHom.id ℂ B) g
        (minimalCStarTensorMap f (NonUnitalStarAlgHom.id ℂ D) x) := by
  have left := congrFun (minimalCStarTensorMap_comp f (NonUnitalStarAlgHom.id ℂ E)
    (NonUnitalStarAlgHom.id ℂ A) g) x
  have right := congrFun (minimalCStarTensorMap_comp (NonUnitalStarAlgHom.id ℂ B) g
    f (NonUnitalStarAlgHom.id ℂ D)) x
  rw [NonUnitalStarAlgHom.comp_id, NonUnitalStarAlgHom.id_comp] at left
  rw [NonUnitalStarAlgHom.id_comp, NonUnitalStarAlgHom.comp_id] at right
  exact left.symm.trans right

theorem minimalCStarTensorMap_leftInverse_in_left
    (f : A →⋆ₙₐ[ℂ] B) (r : B →⋆ₙₐ[ℂ] A) (h : Function.LeftInverse r f)
    (D : Type*) [NonUnitalCStarAlgebra D] :
    Function.LeftInverse (minimalCStarTensorMap r (NonUnitalStarAlgHom.id ℂ D))
      (minimalCStarTensorMap f (NonUnitalStarAlgHom.id ℂ D)) := by
  have hr : r.comp f = NonUnitalStarAlgHom.id ℂ A :=
    NonUnitalStarAlgHom.ext h
  intro x
  simpa only [hr, NonUnitalStarAlgHom.comp_id, minimalCStarTensorMap_id,
    Function.comp_apply, id_eq] using
    (congrFun (minimalCStarTensorMap_comp r (NonUnitalStarAlgHom.id ℂ D)
      f (NonUnitalStarAlgHom.id ℂ D)) x).symm

/-- Exactness passes to a split star-algebra retract in the same test universe. -/
theorem CStarExact.of_starAlgRetract (hB : CStarExact.{w, v} B)
    (f : A →⋆ₙₐ[ℂ] B) (r : B →⋆ₙₐ[ℂ] A) (h : Function.LeftInverse r f) :
    CStarExact.{u, v} A := by
  intro I D Q _ _ _ i q hexact
  obtain ⟨hinj, hsurj, hker⟩ := hB I D Q i q hexact
  have split (X : Type v) [NonUnitalCStarAlgebra X] :=
    minimalCStarTensorMap_leftInverse_in_left f r h X
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    apply (split I).injective
    apply hinj
    rw [← minimalCStarTensorMap_in_left_natural f i,
      ← minimalCStarTensorMap_in_left_natural f i, hxy]
  · intro y
    obtain ⟨x, hx⟩ := hsurj (minimalCStarTensorMap f (NonUnitalStarAlgHom.id ℂ Q) y)
    refine ⟨minimalCStarTensorMap r (NonUnitalStarAlgHom.id ℂ D) x, ?_⟩
    rw [← minimalCStarTensorMap_in_left_natural r q, hx]
    exact split Q y
  · intro x
    constructor
    · intro hx
      have hfx :
          minimalCStarTensorMap (NonUnitalStarAlgHom.id ℂ B) q
            (minimalCStarTensorMap f (NonUnitalStarAlgHom.id ℂ D) x) = 0 := by
        rw [← minimalCStarTensorMap_in_left_natural f q, hx, minimalCStarTensorMap_zero]
      obtain ⟨z, hz⟩ := (hker _).mp hfx
      refine ⟨minimalCStarTensorMap r (NonUnitalStarAlgHom.id ℂ I) z, ?_⟩
      rw [← minimalCStarTensorMap_in_left_natural r i, hz]
      exact split D x
    · rintro ⟨z, rfl⟩
      apply (split Q).injective
      rw [minimalCStarTensorMap_in_left_natural f q,
        minimalCStarTensorMap_in_left_natural f i, minimalCStarTensorMap_zero]
      exact (hker _).mpr ⟨_, rfl⟩

end Retract

/-- Brown and Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, Corollary 3.7.12, p. 98,
at the explicitly listed finite-rank free group of rank two. The test universe contains the full
group algebra and the ideal and quotient in the corollary's witness sequence. The proof uses the
homomorphism of the free group to SL₂(ℤ) given by two unipotent matrices: exactness would give a
finitely additive probability measure on SL₂(ℤ) invariant under these matrices. -/
theorem brownOzawa2008_corollary_3_7_12_rankTwo_full_group_nonexact :
    ¬ CStarExact.{1, 1} FreeRankTwoCStar.{0} := by
  intro hA
  let p : ULift.{0} (FreeGroup (Fin 2)) →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    (FreeGroup.lift ![upperThree, lowerThree]).comp MulEquiv.ulift.toMonoidHom
  have hp (i : Fin 2) : p ⟨FreeGroup.of i⟩ = ![upperThree, lowerThree] i := FreeGroup.lift_apply_of
  obtain ⟨μ, h1, hnn, hadd, hinv⟩ := FullGroupNonexactness.exists_invariant_mean hA p fun E ↦ by
    obtain ⟨N, hN, hE⟩ := exists_injOn_reduction E
    have : NeZero N := ⟨hN.ne'⟩
    exact ⟨_, inferInstance, inferInstance, _, hE⟩
  refine false_of_invariant_mean μ h1 hnn hadd (fun S ↦ ?_) fun S ↦ ?_
  · have h2 := hinv ⟨FreeGroup.of 0⟩ S
    rwa [hp] at h2
  · have h2 := hinv ⟨FreeGroup.of 1⟩ S
    rwa [hp] at h2

/-- Nonexactness propagates from the rank-two group algebra using its
explicit retraction from the countable free-group algebra. -/
theorem freeCStar_nonexact_of_rankTwo_nonexact
    (h : ¬ CStarExact.{u + 1, v} FreeRankTwoCStar.{u}) :
    ¬ CStarExact.{u + 1, v} FreeCStar.{u} := by
  intro he
  apply h
  exact he.of_starAlgRetract freeRankTwoCStarInclusion.toNonUnitalStarAlgHom
    freeRankTwoCStarRetraction.toNonUnitalStarAlgHom freeRankTwoCStar_leftInverse

theorem freeCStar_nonexact : ¬ CStarExact.{1, 1} FreeCStar.{0} :=
  freeCStar_nonexact_of_rankTwo_nonexact
    brownOzawa2008_corollary_3_7_12_rankTwo_full_group_nonexact

#print axioms CStarExact.of_starAlgRetract
#print axioms freeCStar_nonexact

end Papers.DixmierSpectra260926319v2.Certificate
