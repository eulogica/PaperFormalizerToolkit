module

public import Toolkit.Foundations.Operator.HilbertWordCoefficientRepresentation
public import Toolkit.Foundations.Operator.HilbertWordIntertwiner

/-!
# Naturality of the word coefficient action

The representation on a nonempty word acts on the leading letter and
commutes with a bounded map on the last Hilbert-space factor. Consequently
the word-space intertwiner recovers a coefficient intertwiner on the
vacuum, even for different chosen Hilbert-space coordinates in the two sums.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped ENNReal

variable {I J₁ J₂ H K A : Type*} [DecidableEq I] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "L2" => HilbertSumL2

theorem l2Amplify_single_const {S : Type*} [DecidableEq S]
    (R : H →L[ℂ] K) (s : S) (x : H) :
    l2Amplify S R (lp.single 2 s x) = lp.single 2 s (R x) := by
  apply lp.ext
  funext t
  by_cases h : t = s
  · subst t
    simp only [l2Amplify_apply, lp.single_apply_self]
  · simp only [l2Amplify_apply,
      lp.single_apply_ne (E := fun _ : S => H) 2 s x h,
      lp.single_apply_ne (E := fun _ : S => K) 2 s (R x) h, map_zero]

theorem wordLeadingCoordinateEquiv_single (e : H ≃ₗᵢ[ℂ] L2 J₁ ℂ)
    (i : I) (w v : List I) (x : H) (j : J₁) :
    wordLeadingCoordinateEquiv e (lp.single 2 (i, w) x) v j =
      if v = w then (e x j) • lp.single 2 i (1 : ℂ) else 0 := by
  apply lp.ext
  funext k
  by_cases hv : v = w
  · subst v
    by_cases hk : k = i
    · subst k
      simp only [wordLeadingCoordinateEquiv_apply, lp.single_apply_self,
        if_true, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_one]
    · have hp : (k, w) ≠ (i, w) := fun h => hk (congrArg Prod.fst h)
      simp only [wordLeadingCoordinateEquiv_apply,
        lp.single_apply_ne (E := fun _ : I × List I => H) 2 (i, w) x hp,
        lp.single_apply_ne (E := fun _ : I => ℂ) 2 i 1 hk,
        if_true, lp.coeFn_smul, Pi.smul_apply, smul_zero, map_zero,
        lp.coeFn_zero, Pi.zero_apply]
  · have hp : (k, v) ≠ (i, w) := fun h => hv (congrArg Prod.snd h)
    simp only [wordLeadingCoordinateEquiv_apply,
      lp.single_apply_ne (E := fun _ : I × List I => H) 2 (i, w) x hp,
      if_neg hv, map_zero, lp.coeFn_zero, Pi.zero_apply]

theorem wordLeadingRepresentation_single_apply (e : H ≃ₗᵢ[ℂ] L2 J₁ ℂ)
    (ρ : A →⋆ₐ[ℂ] (L2 I ℂ →L[ℂ] L2 I ℂ)) (a : A)
    (i k : I) (w v : List I) (x : H) :
    wordLeadingRepresentation e ρ a (lp.single 2 (i, w) x) (k, v) =
      if v = w then (ρ a (lp.single 2 i (1 : ℂ)) k) • x else 0 := by
  apply e.injective
  apply lp.ext
  funext j
  rw [← wordLeadingCoordinateEquiv_apply, wordLeadingRepresentation_apply,
    wordLeadingCoordinateEquiv_single]
  by_cases hv : v = w
  · simp only [if_pos hv, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  · simp only [if_neg hv, map_zero, lp.coeFn_zero, Pi.zero_apply]

theorem wordLeadingRepresentation_natural (e : H ≃ₗᵢ[ℂ] L2 J₁ ℂ)
    (f : K ≃ₗᵢ[ℂ] L2 J₂ ℂ) (R : H →L[ℂ] K)
    (ρ : A →⋆ₐ[ℂ] (L2 I ℂ →L[ℂ] L2 I ℂ)) (a : A) :
    (l2Amplify (I × List I) R).comp (wordLeadingRepresentation e ρ a) =
      (wordLeadingRepresentation f ρ a).comp (l2Amplify (I × List I) R) := by
  apply lp.ext_continuousLinearMap (p := 2) ENNReal.ofNat_ne_top
  rintro ⟨i, w⟩
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext p
  obtain ⟨k, v⟩ := p
  change R (wordLeadingRepresentation e ρ a (lp.single 2 (i, w) x) (k, v)) =
    wordLeadingRepresentation f ρ a (l2Amplify (I × List I) R (lp.single 2 (i, w) x)) (k, v)
  rw [l2Amplify_single_const, wordLeadingRepresentation_single_apply,
    wordLeadingRepresentation_single_apply]
  split_ifs <;> simp only [map_smul, map_zero]

theorem wordPointwise_empty (R : H →L[ℂ] K) (x : H) :
    wordPointwise (I := I) R (wordEmptyEmbedding x) = wordEmptyEmbedding (R x) :=
  l2Amplify_single_const (S := List I) R [] x

theorem wordPointwise_nonempty (R : H →L[ℂ] K) (v : L2 (I × List I) H) :
    wordPointwise R (wordNonemptyEmbedding v) =
      wordNonemptyEmbedding (l2Amplify (I × List I) R v) := by
  apply lp.ext
  funext w
  cases w with
  | nil => simp only [wordPointwise_apply, wordNonemptyEmbedding_apply_nil, map_zero]
  | cons i w =>
    simp only [wordPointwise_apply, wordNonemptyEmbedding_apply_cons, l2Amplify_apply]

theorem wordPointwise_coefficient (e : H ≃ₗᵢ[ℂ] L2 J₁ ℂ)
    (f : K ≃ₗᵢ[ℂ] L2 J₂ ℂ)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (ρ : A →⋆ₐ[ℂ] (L2 I ℂ →L[ℂ] L2 I ℂ)) (R : H →L[ℂ] K)
    (hR : ∀ a x, R (π a x) = σ a (R x)) (a : A) (v : WordHilbertSum I H) :
    wordPointwise R (wordCoefficientRepresentation e π ρ a v) =
      wordCoefficientRepresentation f σ ρ a (wordPointwise R v) := by
  have hlead := DFunLike.congr_fun (wordLeadingRepresentation_natural e f R ρ a)
    ((wordNonemptyEmbedding (I := I) (H := H)).adjoint v)
  change
    l2Amplify (I × List I) R
        (wordLeadingRepresentation e ρ a ((wordNonemptyEmbedding (I := I) (H := H)).adjoint v)) =
      wordLeadingRepresentation f ρ a
        (l2Amplify (I × List I) R ((wordNonemptyEmbedding (I := I) (H := H)).adjoint v))
    at hlead
  change wordPointwise R (wordBlockOperator (π a) (wordLeadingRepresentation e ρ a) v) =
    wordBlockOperator (σ a) (wordLeadingRepresentation f ρ a) (wordPointwise R v)
  rw [wordBlockOperator_apply, wordBlockOperator_apply, map_add, wordPointwise_empty,
    wordPointwise_nonempty, hR, hlead]
  have he : (wordEmptyEmbedding (I := I) (H := K)).adjoint (wordPointwise R v) =
      R ((wordEmptyEmbedding (I := I) (H := H)).adjoint v) := by
    simp only [wordEmptyEmbedding_adjoint_apply, wordPointwise_apply]
  have hn : (wordNonemptyEmbedding (I := I) (H := K)).adjoint (wordPointwise R v) =
      l2Amplify (I × List I) R ((wordNonemptyEmbedding (I := I) (H := H)).adjoint v) := by
    apply lp.ext
    funext p
    simp only [wordNonemptyEmbedding_adjoint_apply, wordPointwise_apply, l2Amplify_apply]
  rw [he, hn]

/-- The intertwiner formula for the concrete Hilbert word-space generators. -/
theorem wordCoefficientIntertwiner_iff (e : H ≃ₗᵢ[ℂ] L2 J₁ ℂ)
    (f : K ≃ₗᵢ[ℂ] L2 J₂ ℂ)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (ρ : A →⋆ₐ[ℂ] (L2 I ℂ →L[ℂ] L2 I ℂ))
    (T : WordHilbertSum I H →L[ℂ] WordHilbertSum I K) :
    ((∀ i v, T (wordCreation i v) = wordCreation i (T v)) ∧
      (∀ i v, T ((wordCreation i).adjoint v) = (wordCreation i).adjoint (T v)) ∧
      (∀ a v, T (wordCoefficientRepresentation e π ρ a v) =
        wordCoefficientRepresentation f σ ρ a (T v))) ↔
      ∃ R : H →L[ℂ] K, T = wordPointwise R ∧ ∀ a x, R (π a x) = σ a (R x) := by
  constructor
  · rintro ⟨hcreate, hstar, hcoeff⟩
    obtain ⟨R, hT⟩ := (wordIntertwiner_iff T).mp ⟨hcreate, hstar⟩
    refine ⟨R, hT, ?_⟩
    intro a x
    have h := hcoeff a (wordEmptyEmbedding x)
    rw [hT, wordCoefficientRepresentation_vacuum, wordPointwise_empty,
      wordPointwise_empty, wordCoefficientRepresentation_vacuum] at h
    have hleft : Function.LeftInverse (wordEmptyEmbedding (I := I) (H := K)).adjoint
        (wordEmptyEmbedding (I := I) (H := K)) :=
      wordEmptyEmbedding_adjoint_leftInverse (I := I) (H := K)
    exact hleft.injective h
  · rintro ⟨R, rfl, hR⟩
    obtain ⟨hcreate, hstar⟩ := (wordIntertwiner_iff (wordPointwise (I := I) R)).mpr
      ⟨R, rfl⟩
    exact ⟨hcreate, hstar, wordPointwise_coefficient e f π σ ρ R hR⟩

#print axioms wordLeadingRepresentation_natural
#print axioms wordCoefficientIntertwiner_iff

end Toolkit.Foundations.Operator
