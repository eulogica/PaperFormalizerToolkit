module

public import Toolkit.Foundations.Operator.CreationSystemRepresentation
public import Toolkit.Foundations.Operator.ToeplitzGaugeAction

/-!
# Uniqueness of the Toeplitz algebra of a correspondence with scalar vectors

Let X be a C*-correspondence over a unital C*-algebra A, on a right Hilbert module E, and let V be a
linear map from a Hilbert space L to E with ⟨V u, V v⟩ = ⟨u, v⟩ 1 and a V(u) = V(ρ(a) u) for a
representation ρ of A on L. Suppose that the coefficients and the creation operators of the vectors
V(u) generate the universal Toeplitz algebra of X. Then a Toeplitz representation of X defines a
faithful representation of this algebra if it has a gauge action by unitaries and contains a copy of
a faithful representation of A annihilated by the adjoints of the creation operators.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra

universe u v w

variable {A : Type u} {E : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [Module Aᵐᵒᵖ E] [IsScalarTower ℂ Aᵐᵒᵖ E] [SMulCommClass ℂ Aᵐᵒᵖ E]
  [CStarModule Aᵐᵒᵖ E] {X : RightHilbertCorrespondence A E}
  {L H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (X) in
/-- Creation by the vectors V(u) in the universal Toeplitz algebra. -/
def toeplitzScalarCreation (V : L →ₗ[ℂ] E) : L →ₗ[ℂ] UniversalToeplitzAlgebra.{u, v, w} X :=
  (toeplitzCreationLinear.{u, v, w} X).comp V

variable (X) in
/-- The coefficients and the creation operators of the vectors V(u) generate the universal Toeplitz
algebra. -/
def ScalarVectorsGenerate (V : L →ₗ[ℂ] E) : Prop :=
  Dense (StarAlgebra.adjoin ℂ (Set.range (toeplitzCoefficient.{u, v, w} X) ∪
    Set.range (toeplitzScalarCreation.{u, v, w} X V)) : Set (UniversalToeplitzAlgebra.{u, v, w} X))

omit [CompleteSpace L] in
/-- If [the coefficients and the creation operators of some vectors generate the universal Toeplitz
algebra](hyp:hd) and [these vectors lie in the range of V](hyp:hf), then [the vectors V(u)
generate](goal). -/
lemma scalarVectorsGenerate_of_dense {ι : Type*} {f : ι → E}
    (hd : Dense (StarAlgebra.adjoin ℂ (Set.range (toeplitzCoefficientGenerator.{u, v, w} X) ∪
      Set.range fun i ↦ toeplitzCreationGenerator.{u, v, w} X (f i)) :
      Set (UniversalToeplitzAlgebra.{u, v, w} X)))
    {V : L →ₗ[ℂ] E} (hf : ∀ i, ∃ u, V u = f i) : ScalarVectorsGenerate.{u, v, w} X V := by
  have h1 : Set.range (toeplitzCoefficientGenerator.{u, v, w} X) ∪
      Set.range (fun i ↦ toeplitzCreationGenerator.{u, v, w} X (f i)) ⊆
        Set.range (toeplitzCoefficient.{u, v, w} X) ∪
          Set.range (toeplitzScalarCreation.{u, v, w} X V) := by
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨a, rfl⟩
    · obtain ⟨u, hu⟩ := hf i
      exact Or.inr ⟨u, congrArg (toeplitzCreationGenerator.{u, v, w} X) hu⟩
  exact hd.mono (StarAlgebra.adjoin_mono h1)

/-- [Conjugation by unitaries which act as the gauge action on the generators](hyp:hU1,hU2) [is the
gauge action on the represented universal algebra](goal). -/
lemma toeplitzLift_gauge {T : ToeplitzRepresentation X K}
    {q : UniversalToeplitzAlgebra.{u, v, w} X →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hq1 : ∀ a, q (toeplitzCoefficientGenerator X a) = T.coefficient a)
    (hq2 : ∀ x, q (toeplitzCreationGenerator X x) = T.creation x) (z : Circle) (U : K ≃ₗᵢ[ℂ] K)
    (hU1 : ∀ a, U.conjStarAlgEquiv (T.coefficient a) = T.coefficient a)
    (hU2 : ∀ x, U.conjStarAlgEquiv (T.creation x) = (z : ℂ) • T.creation x)
    (x : UniversalToeplitzAlgebra.{u, v, w} X) :
    q (toeplitzGauge X z x) = U.conjStarAlgEquiv (q x) := by
  have h1 := (toeplitz_existsUnique_lift.{u, v, w} X (T.gauge z)).unique
    (y₁ := q.comp (toeplitzGauge X z)) (y₂ := U.conjStarAlgEquiv.toStarAlgHom.comp q)
    ⟨fun a ↦ hq1 a, fun x ↦ ?_⟩ ⟨fun a ↦ ?_, fun x ↦ ?_⟩
  · exact congrArg (fun f : UniversalToeplitzAlgebra.{u, v, w} X →⋆ₐ[ℂ] (K →L[ℂ] K) ↦ f x) h1
  · change q ((z : ℂ) • toeplitzCreationGenerator X x) = (z : ℂ) • T.creation x
    rw [map_smul, hq2]
  · change U.conjStarAlgEquiv (q (toeplitzCoefficientGenerator X a)) = T.coefficient a
    rw [hq1, hU1]
  · change U.conjStarAlgEquiv (q (toeplitzCreationGenerator X x)) = (z : ℂ) • T.creation x
    rw [hq2, hU2]

/-- **Uniqueness of the Toeplitz algebra of a correspondence with scalar vectors**: suppose that the
map V has [the inner products ⟨u, v⟩ 1](hyp:hVi), that [the left action corresponds to ρ](hyp:hVl),
and that [the vectors V(u) generate](hyp:hd). If a Toeplitz representation has [a gauge action by
unitaries](hyp:hU) and [a copy of a faithful representation of A](hyp:hπ,hWC) [annihilated by the
adjoints of the creation operators](hyp:hWT), then [the corresponding representation of the
universal Toeplitz algebra is faithful](goal). -/
theorem injective_toeplitzLift {T : ToeplitzRepresentation X K}
    {q : UniversalToeplitzAlgebra.{u, v, w} X →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hq1 : ∀ a, q (toeplitzCoefficientGenerator X a) = T.coefficient a)
    (hq2 : ∀ x, q (toeplitzCreationGenerator X x) = T.creation x)
    {V : L →ₗ[ℂ] E} {ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)}
    (hVi : ∀ u v, (inner Aᵐᵒᵖ (V u) (V v)).unop = algebraMap ℂ A (inner ℂ u v))
    (hVl : ∀ a u, X.leftAction a (V u) = V (ρ a u))
    (hd : ScalarVectorsGenerate.{u, v, w} X V)
    (hU : ∀ z : Circle, ∃ U : K ≃ₗᵢ[ℂ] K,
      (∀ a, U.conjStarAlgEquiv (T.coefficient a) = T.coefficient a) ∧
        ∀ x, U.conjStarAlgEquiv (T.creation x) = (z : ℂ) • T.creation x)
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (W : H →ₗᵢ[ℂ] K)
    (hWC : ∀ a x, T.coefficient a (W x) = W (π a x))
    (hWT : ∀ x h, star (T.creation x) (W h) = 0) : Function.Injective q := by
  refine injective_of_vacuum_of_gauge (C := toeplitzCoefficient.{u, v, w} X)
    (S := toeplitzScalarCreation.{u, v, w} X V) (ρ := ρ) (fun u v ↦ ?_) (fun a u ↦ ?_) hd hπ W
    (fun a x ↦ ?_) (fun u x ↦ ?_) (γ := toeplitzGauge X) (fun z a ↦ rfl) (fun z u ↦ rfl) ?_
  · refine (toeplitzCreationGenerator_inner X (V u) (V v)).trans ?_
    rw [hVi]
    exact AlgHomClass.commutes (toeplitzCoefficient.{u, v, w} X) _
  · refine (toeplitzCoefficientGenerator_creation X a (V u)).trans ?_
    rw [hVl]
    rfl
  · exact (congrArg (fun S : K →L[ℂ] K ↦ S (W x)) (hq1 a)).trans (hWC a x)
  · exact (congrArg (fun S : K →L[ℂ] K ↦ star S (W x)) (hq2 (V u))).trans (hWT _ x)
  · intro z x hx
    obtain ⟨U, hU1, hU2⟩ := hU z
    rw [toeplitzLift_gauge hq1 hq2 z U hU1 hU2, hx, map_zero]

end Toolkit.Foundations.Operator
