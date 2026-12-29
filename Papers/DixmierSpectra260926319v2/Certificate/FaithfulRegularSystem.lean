module

public import Toolkit.Foundations.Operator.DenseStarHom
public import Papers.DixmierSpectra260926319v2.Certificate.RegularHilbertCovariance
public import Papers.DixmierSpectra260926319v2.Certificate.RegularFiniteSections

/-!
# Reduced crossed products and the maps induced by equivariant homomorphisms

A faithful regular system consists of an action of a group on a C*-algebra and a faithful
representation. The regular operators of the finitely supported functions generate the reduced
crossed product. An equivariant *-homomorphism of the coefficients induces a *-homomorphism of the
reduced crossed products, because the norm of a finite sum is the supremum of the norms of finite
matrices over the coefficients. -/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open scoped CStarAlgebra

universe u v w

/-- A coefficient algebra, its group action and a faithful representation for
the reduced norm. The coefficient carrier is an external parameter. -/
structure FaithfulRegularSystem (Γ : Type u) (A : Type v) [Group Γ] [NonUnitalCStarAlgebra A] where
  H : Type w
  [normedAddCommGroup : NormedAddCommGroup H]
  [innerProductSpace : InnerProductSpace ℂ H]
  [completeSpace : CompleteSpace H]
  action : Γ →* (A →⋆ₙₐ[ℂ] A)
  representation : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)
  faithful : Function.Injective representation

attribute [instance] FaithfulRegularSystem.normedAddCommGroup
  FaithfulRegularSystem.innerProductSpace FaithfulRegularSystem.completeSpace

namespace FaithfulRegularSystem

variable {Γ A B : Type*} [Group Γ] [DecidableEq Γ]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The norm closure of the finite regular operator sums. -/
abbrev Algebra (s : FaithfulRegularSystem Γ A) :=
  ↥(regularHilbertOperatorClosure s.action s.representation)

/-- The operator of one coefficient supported at a single group element. -/
def monomial (s : FaithfulRegularSystem Γ A) (g : Γ) (a : A) : s.Algebra :=
  ⟨regularHilbertCoefficient s.action s.representation a * regularHilbertShift g, by
    change _ ∈ (regularHilbertFiniteRange s.action s.representation).topologicalClosure
    apply (regularHilbertFiniteRange s.action s.representation).le_topologicalClosure
    exact ⟨Finsupp.single g a, regularHilbertFiniteOperator_single s.action s.representation g a⟩⟩

/-- Coefficient maps intertwine the two actions. -/
def Equivariant (s : FaithfulRegularSystem Γ A) (t : FaithfulRegularSystem Γ B)
    (f : A →⋆ₙₐ[ℂ] B) : Prop :=
  ∀ g a, f (s.action g a) = t.action g (f a)

/-- A map of regular closures is induced by the coefficient map when it applies
that map coefficientwise to each regular monomial. -/
def IsInducedMap (s : FaithfulRegularSystem Γ A) (t : FaithfulRegularSystem Γ B)
    (f : A →⋆ₙₐ[ℂ] B) (F : s.Algebra →⋆ₙₐ[ℂ] t.Algebra) : Prop :=
  ∀ g a, F (s.monomial g a) = t.monomial g (f a)

variable (s : FaithfulRegularSystem Γ A) (t : FaithfulRegularSystem Γ B)

/-- The regular operator of a finitely supported function, as an element of the closure. -/
def finite : (Γ →₀ A) →ₗ[ℂ] s.Algebra where
  toFun a := ⟨regularHilbertFiniteOperator s.action s.representation a,
    (regularHilbertFiniteRange s.action s.representation).le_topologicalClosure ⟨a, rfl⟩⟩
  map_add' a b := Subtype.ext (map_add _ a b)
  map_smul' c a := Subtype.ext (map_smul _ c a)

lemma finite_val (a : Γ →₀ A) :
    (s.finite a).val = regularHilbertFiniteOperator s.action s.representation a := rfl

lemma finite_single (g : Γ) (a : A) : s.finite (Finsupp.single g a) = s.monomial g a :=
  Subtype.ext (regularHilbertFiniteOperator_single s.action s.representation g a)

lemma denseRange_finite : DenseRange s.finite := by
  refine fun x ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨a, rfl⟩, h⟩ := Metric.mem_closure_iff.mp x.2 ε hε
  exact ⟨s.finite a, ⟨a, rfl⟩, h⟩

lemma finite_eq_sum (a : Γ →₀ A) : s.finite a = ∑ g ∈ a.support, s.monomial g (a g) := by
  conv_lhs => rw [← a.sum_single]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun g _ ↦ s.finite_single g _

lemma monomial_mul (g h : Γ) (a b : A) :
    s.monomial g a * s.monomial h b = s.monomial (g * h) (a * s.action g b) :=
  Subtype.ext (regularHilbertMonomial_mul s.action s.representation g h a b)

lemma star_monomial (g : Γ) (a : A) :
    star (s.monomial g a) = s.monomial g⁻¹ (s.action g⁻¹ (star a)) :=
  Subtype.ext (regularHilbertMonomial_star s.action s.representation g a)

variable {s t} {f : A →⋆ₙₐ[ℂ] B}

/-- Equivariant maps of the coefficients do not increase the reduced norm. -/
theorem Equivariant.norm_finite_mapRange_le (hf : s.Equivariant t f) (a : Γ →₀ A) :
    ‖t.finite (a.mapRange f (map_zero f))‖ ≤ ‖s.finite a‖ :=
  norm_regularHilbertFiniteOperator_mapRange_le s.action s.faithful t.faithful hf a

/-- Injective equivariant maps of the coefficients preserve the reduced norm. -/
theorem Equivariant.norm_finite_mapRange (hf : s.Equivariant t f) (hfi : Function.Injective f)
    (a : Γ →₀ A) : ‖t.finite (a.mapRange f (map_zero f))‖ = ‖s.finite a‖ :=
  norm_regularHilbertFiniteOperator_mapRange s.action s.faithful t.faithful hf hfi a

/-- An equivariant *-homomorphism of the coefficients induces a *-homomorphism of the reduced
crossed products. -/
theorem Equivariant.exists_map (hf : s.Equivariant t f) :
    ∃ F : s.Algebra →⋆ₙₐ[ℂ] t.Algebra,
      ∀ a, F (s.finite a) = t.finite (a.mapRange f (map_zero f)) := by
  let T : (Γ →₀ A) →ₗ[ℂ] t.Algebra :=
    t.finite.comp (Finsupp.mapRange.linearMap (f : A →ₗ[ℂ] B))
  have hT (a : Γ →₀ A) : T a = t.finite (a.mapRange f (map_zero f)) := rfl
  have hTs (g : Γ) (a : A) : T (Finsupp.single g a) = t.monomial g (f a) := by
    rw [hT, Finsupp.mapRange_single, finite_single]
  refine exists_starHom_of_denseRange s.denseRange_finite (f := T) hf.norm_finite_mapRange_le ?_ ?_
  · intro a b
    refine ⟨∑ g ∈ a.support, ∑ h ∈ b.support,
      Finsupp.single (g * h) (a g * s.action g (b h)), ?_, ?_⟩
    · simp only [map_sum, finite_single, s.finite_eq_sum a, s.finite_eq_sum b, Finset.sum_mul,
        Finset.mul_sum, monomial_mul]
      exact Finset.sum_comm
    · have h1 (a : Γ →₀ A) : T a = ∑ g ∈ a.support, t.monomial g (f (a g)) := by
        conv_lhs => rw [← a.sum_single]
        rw [Finsupp.sum, map_sum]
        exact Finset.sum_congr rfl fun g _ ↦ hTs g _
      simp only [map_sum, hTs, h1 a, h1 b, Finset.sum_mul, Finset.mul_sum, monomial_mul, map_mul,
        hf _ _]
      exact Finset.sum_comm
  · intro a
    refine ⟨∑ g ∈ a.support, Finsupp.single g⁻¹ (s.action g⁻¹ (star (a g))), ?_, ?_⟩
    · simp only [map_sum, finite_single, s.finite_eq_sum a, star_sum, star_monomial]
    · have h1 (a : Γ →₀ A) : T a = ∑ g ∈ a.support, t.monomial g (f (a g)) := by
        conv_lhs => rw [← a.sum_single]
        rw [Finsupp.sum, map_sum]
        exact Finset.sum_congr rfl fun g _ ↦ hTs g _
      simp only [map_sum, hTs, h1 a, star_sum, star_monomial, map_star, hf _ _]

lemma IsInducedMap.of_finite {F : s.Algebra →⋆ₙₐ[ℂ] t.Algebra}
    (hF : ∀ a, F (s.finite a) = t.finite (a.mapRange f (map_zero f))) : s.IsInducedMap t f F := by
  intro g a
  rw [← finite_single, hF, Finsupp.mapRange_single, finite_single]

end FaithfulRegularSystem

end Papers.DixmierSpectra260926319v2.Certificate
