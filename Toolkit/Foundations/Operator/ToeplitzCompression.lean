module

public import Toolkit.Foundations.Operator.CreationSystemCompression
public import Toolkit.Foundations.Operator.ToeplitzUniqueness

/-!
# Compression to the unit in the Toeplitz algebra of a correspondence with scalar vectors

This file restates the compression theorem for creation systems for the universal Toeplitz algebra
of a C*-correspondence over A with a linear map V from a Hilbert space L to its module, such that ⟨V
u, V v⟩ = ⟨u, v⟩ 1 and a V(u) = V(ρ(a) u). If only a = 0 acts on L by a compact operator, then every
nonzero positive element y* y of the Toeplitz algebra has the form z* y* y z = 1 for some z. -/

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

/-- **Compression to the unit in a Toeplitz algebra**: suppose that the map V has [the inner
products ⟨u, v⟩ 1](hyp:hVi), that [the left action corresponds to ρ](hyp:hVl), that [the vectors
V(u) generate](hyp:hd), and that [only a = 0 acts by a compact operator ρ(a)](hyp:hess). Let q be [a
faithful representation](hyp:hq) of the Toeplitz algebra with [a copy of a faithful representation
of A](hyp:hπ,hWC) [annihilated by the adjoints of the creation operators](hyp:hWT), whose [images
under the products of creation operators are total](hyp:htot). Then for each y with [y* y ≠
0](hyp:hy) [there is z with z* y* y z = 1](goal). -/
theorem exists_star_mul_mul_eq_one_toeplitz {T : ToeplitzRepresentation X K}
    {q : UniversalToeplitzAlgebra.{u, v, w} X →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hq1 : ∀ a, q (toeplitzCoefficientGenerator X a) = T.coefficient a)
    (hq2 : ∀ x, q (toeplitzCreationGenerator X x) = T.creation x)
    (hq : Function.Injective q) {V : L →ₗ[ℂ] E} {ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)}
    (hVi : ∀ u v, (inner Aᵐᵒᵖ (V u) (V v)).unop = algebraMap ℂ A (inner ℂ u v))
    (hVl : ∀ a u, X.leftAction a (V u) = V (ρ a u)) (hd : ScalarVectorsGenerate.{u, v, w} X V)
    (hess : ∀ a, IsCompactOperator (ρ a) → a = 0)
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (W : H →ₗᵢ[ℂ] K)
    (hWC : ∀ a x, T.coefficient a (W x) = W (π a x))
    (hWT : ∀ x h, star (T.creation x) (W h) = 0)
    (htot : ∀ R : K →L[ℂ] K,
      (∀ (l : List L) x, R ((l.map fun u ↦ T.creation (V u)).prod (W x)) = 0) → R = 0)
    {y : UniversalToeplitzAlgebra.{u, v, w} X} (hy : star y * y ≠ 0) :
    ∃ z : UniversalToeplitzAlgebra.{u, v, w} X, star z * (star y * y) * z = 1 := by
  refine exists_star_mul_mul_eq_one (C := toeplitzCoefficient.{u, v, w} X)
    (S := toeplitzScalarCreation.{u, v, w} X V) (ρ := ρ) (fun u v ↦ ?_) (fun a u ↦ ?_) hd hq hπ W
    (fun a x ↦ ?_) (fun u x ↦ ?_) (fun R hR ↦ htot R fun l x ↦ ?_) hess
    (fun h0 ↦ hy (by rw [h0, star_zero, zero_mul]))
  · refine (toeplitzCreationGenerator_inner X (V u) (V v)).trans ?_
    rw [hVi]
    exact AlgHomClass.commutes (toeplitzCoefficient.{u, v, w} X) _
  · refine (toeplitzCoefficientGenerator_creation X a (V u)).trans ?_
    rw [hVl]
    rfl
  · exact (congrArg (fun S : K →L[ℂ] K ↦ S (W x)) (hq1 a)).trans (hWC a x)
  · exact (congrArg (fun S : K →L[ℂ] K ↦ star S (W x)) (hq2 (V u))).trans (hWT _ x)
  · have h1 : q (l.map (toeplitzScalarCreation.{u, v, w} X V)).prod =
        (l.map fun u ↦ T.creation (V u)).prod := by
      rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun u _ ↦ hq2 (V u))
    rw [← h1]
    exact hR l x

end Toolkit.Foundations.Operator
