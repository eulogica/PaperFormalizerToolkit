module

public import Toolkit.Foundations.Operator.InvariantMean
public import Toolkit.Foundations.Operator.NuclearTensorNorm
public import Toolkit.Staging.CStarTensorNorms.NonNuclear
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedDiscreteAmenability
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointHaarRetraction
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap

/-!
# Nuclearity of reduced group algebras and crossed products implies amenability

Lance proved that a discrete group with nuclear reduced C*-algebra is amenable. The proof given here
uses the canonical trace, whose representation contains commuting copies of the left and right
regular representations, and applies to each C*-algebra B with an equivariant positive contraction
onto the reduced group algebra. The reduced crossed product by an action with an invariant
probability measure is such an algebra. The manuscript instead combines the theorem of Choi, Effros
and Kirchberg on completely positive approximation with Lance's theorem. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
  Toolkit.Tricks.Analysis.Normed
open scoped CStarAlgebra InnerProductSpace ComplexOrder

universe u v

section Trace

variable (Γ : Type u) [Group Γ]

local notation "H" => CrossedPointL2 Γ
local notation "Op" => CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ
local notation "G" => ReducedRegularGroupAlgebra Γ

/-- The unitaries of the regular representation, as elements of the reduced group algebra. -/
noncomputable def reducedRegularGroupUnitary : Γ →* unitary G where
  toFun g := ⟨⟨reducedRegularGroupOperator Γ g,
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩)⟩, by
      let u : unitary Op := Unitary.linearIsometryEquiv.symm (regularPointLeftShift Γ g)
      exact ⟨Subtype.ext u.2.1, Subtype.ext u.2.2⟩⟩
  map_one' := by
    refine Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun v ↦ ?_))
    exact congrArg (fun e : H ≃ₗᵢ[ℂ] H ↦ e v) (map_one (regularPointLeftShift Γ))
  map_mul' g h := by
    refine Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun v ↦ ?_))
    exact congrArg (fun e : H ≃ₗᵢ[ℂ] H ↦ e v) (map_mul (regularPointLeftShift Γ) g h)

lemma reducedRegularGroupUnitary_val (g : Γ) :
    (reducedRegularGroupUnitary Γ g : G).val = reducedRegularGroupOperator Γ g := rfl

variable {Γ}

/-- The elements of the reduced group algebra commute with the right translations. -/
theorem regularPointRightShift_comm (g : Γ) (T : G) (v : H) :
    regularPointRightShift g (T.val v) = T.val (regularPointRightShift g v) := by
  let R : unitary Op := Unitary.linearIsometryEquiv.symm (regularPointRightShift g)
  let C : StarSubalgebra ℂ Op := StarSubalgebra.centralizer ℂ {(R : Op)}
  have hC : IsClosed (C : Set Op) := Set.isClosed_centralizer _
  have hgen : Set.range (reducedRegularGroupOperator Γ) ⊆ C := by
    rintro _ ⟨h, rfl⟩
    have h1 : Commute (R : Op) (reducedRegularGroupOperator Γ h) := by
      refine ContinuousLinearMap.ext fun v ↦ lp.ext (funext fun t ↦ ?_)
      change v (h⁻¹ * (t * g)) = v (h⁻¹ * t * g)
      rw [mul_assoc]
    refine (StarSubalgebra.mem_centralizer_iff ℂ).mpr ?_
    rintro _ rfl
    exact ⟨h1, Commute.units_inv_left (u := Unitary.toUnits R) h1⟩
  have h1 : T.val ∈ C :=
    StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le hgen) hC T.2
  have h2 := ((StarSubalgebra.mem_centralizer_iff ℂ).mp h1 _ rfl).1
  exact congrArg (fun S : Op ↦ S v) h2

variable (Γ) in
/-- The unit vector of ℓ²(Γ) at the identity of the group. -/
noncomputable def regularUnitVector : H :=
  let _ := Classical.decEq Γ
  lp.single 2 (1 : Γ) (1 : ℂ)

variable (Γ) in
lemma norm_regularUnitVector : ‖regularUnitVector Γ‖ = 1 := by
  classical
  unfold regularUnitVector
  rw [lp.norm_single (by norm_num), norm_one]

/-- The canonical trace of the reduced group algebra is invariant under conjugation by the unitaries
of the regular representation. -/
theorem inner_conj_regularUnitVector (g : Γ) (T : G) :
    ⟪regularUnitVector Γ, (reducedRegularGroupUnitary Γ g * T *
      star (reducedRegularGroupUnitary Γ g : G) : G).val (regularUnitVector Γ)⟫_ℂ =
        ⟪regularUnitVector Γ, T.val (regularUnitVector Γ)⟫_ℂ := by
  classical
  let U : Op := reducedRegularGroupOperator Γ g
  let δ := regularUnitVector Γ
  have hU : star U = reducedRegularGroupOperator Γ g⁻¹ :=
    (congrArg (fun u : unitary G ↦ (u : G).val) (map_inv (reducedRegularGroupUnitary Γ) g)).symm
  have h1 : star U δ = regularPointRightShift g δ := by
    rw [hU]
    refine lp.ext (funext fun t ↦ ?_)
    change δ (g⁻¹⁻¹ * t) = δ (t * g)
    change (lp.single 2 (1 : Γ) (1 : ℂ) : H) _ = (lp.single 2 (1 : Γ) (1 : ℂ) : H) _
    rw [lp.single_apply, lp.single_apply, inv_inv]
    have h2 : g * t = 1 ↔ t * g = 1 := mul_eq_one_comm
    simp only [Pi.single_apply, h2]
  change ⟪δ, U (T.val (star U δ))⟫_ℂ = ⟪δ, T.val δ⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, h1,
    ← regularPointRightShift_comm, LinearIsometryEquiv.inner_map_map]

end Trace

section Nuclear

/-- A completely positive map carries b* b to an element of the same form. -/
lemma exists_star_mul_self_of_completelyPositive {B E : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E] (r : B →CP E)
    (b : B) :
    ∃ c, r (star b * b) = star c * c :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (map_nonneg r (star_mul_self_nonneg b))

variable {Γ : Type u} [Group Γ]

local notation "G" => ReducedRegularGroupAlgebra Γ

/-- **Amenability from nuclearity**: let B be a unital C*-algebra with a *-homomorphism ι from the
reduced group algebra and a completely positive contraction r onto the reduced group algebra that is
equivariant for conjugation by the group unitaries. If the C*-norms on the tensor products of B are
unique, then the group is amenable. -/
theorem discreteGroupAmenable_of_nuclear_of_equivariant {B : Type v} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [PartialOrder G] [StarOrderedRing G] (ι : G →⋆ₐ[ℂ] B)
    (r : B →CP G) (hr : ∀ b, ‖r b‖ ≤ ‖b‖) (hr1 : r 1 = 1)
    (hconj : ∀ g b, r (ι (reducedRegularGroupUnitary Γ g) * b *
      star (ι (reducedRegularGroupUnitary Γ g))) = reducedRegularGroupUnitary Γ g * r b *
        star (reducedRegularGroupUnitary Γ g : G))
    (hB : HasUniqueCStarTensorNorm.{v, v} B) : DiscreteGroupAmenable Γ := by
  let π : G →⋆ₙₐ[ℂ] (CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ) :=
    (reducedRegularGroupSubalgebra Γ).subtype.toNonUnitalStarAlgHom
  have hδ := norm_regularUnitVector Γ
  -- The invariant state.
  let τ : WeakDual ℂ G := vectorFunctional π (regularUnitVector Γ)
  have hτ : τ ∈ quasiStateSpace G := vectorFunctional_mem π hδ.le
  let f₀ : B →ₗ[ℂ] ℂ :=
    { toFun := fun b ↦ τ (r b)
      map_add' := fun b c ↦ by rw [map_add, map_add]
      map_smul' := fun c b ↦ by rw [map_smul, map_smul]; rfl }
  have hf₀ (b : B) : ‖f₀ b‖ ≤ 1 * ‖b‖ := by
    rw [one_mul]
    refine (τ.toStrongDual.le_opNorm (r b)).trans ?_
    exact (mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)).trans ((one_mul _).trans_le (hr b))
  let f : WeakDual ℂ B := StrongDual.toWeakDual (f₀.mkContinuous 1 hf₀)
  have hf : f ∈ quasiStateSpace B := by
    refine ⟨fun b ↦ ?_, f₀.mkContinuous_norm_le zero_le_one hf₀⟩
    obtain ⟨c, hc⟩ := exists_star_mul_self_of_completelyPositive r b
    have h2 := hτ.1 c
    rw [← hc] at h2
    exact h2
  let u : Γ →* unitary B :=
    { toFun := fun g ↦ ⟨ι (reducedRegularGroupUnitary Γ g),
        Unitary.map_mem ι (reducedRegularGroupUnitary Γ g).2⟩
      map_one' := Subtype.ext (by
        change ι (reducedRegularGroupUnitary Γ 1 : G) = 1
        rw [map_one, OneMemClass.coe_one, map_one])
      map_mul' := fun g h ↦ Subtype.ext (by
        change ι (reducedRegularGroupUnitary Γ (g * h) : G) = _
        rw [map_mul, Submonoid.coe_mul, map_mul]
        rfl) }
  refine exists_invariant_mean fun Q ε hε ↦ ?_
  refine exists_almost_invariant_of_nuclear (π := π) Subtype.val_injective
    (l := fun g ↦ (reducedRegularGroupUnitary Γ g : G)) (fun g v ↦ rfl) ι.toNonUnitalStarAlgHom
    (u := u) (fun g ↦ rfl) hf ?_ (fun g b ↦ ?_) hB Q hε
  · change τ (r 1) = 1
    rw [hr1]
    change ⟪regularUnitVector Γ, regularUnitVector Γ⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, hδ]
    norm_num
  · change τ (r (ι (reducedRegularGroupUnitary Γ g) * b *
      star (ι (reducedRegularGroupUnitary Γ g)))) = τ (r b)
    rw [hconj]
    exact inner_conj_regularUnitVector g (r b)

/-- Lance, *On nuclear C*-algebras*, Theorem 4.2, the direction used in the paper: a discrete group
whose reduced C*-algebra is nuclear is amenable. The group algebra is realized by the norm closure
of the left regular operators. DOI: 10.1016/0022-1236(73)90021-9. -/
theorem lance1973_theorem_4_2_amenable_of_reduced_nuclear (Γ : Type u) [Group Γ]
    (h : HasUniqueCStarTensorNorm.{u, u} (ReducedRegularGroupAlgebra Γ)) :
    DiscreteGroupAmenable Γ := by
  let _ := CStarAlgebra.spectralOrder (ReducedRegularGroupAlgebra Γ)
  let _ := CStarAlgebra.spectralOrderedRing (ReducedRegularGroupAlgebra Γ)
  let r : ReducedRegularGroupAlgebra Γ →CP ReducedRegularGroupAlgebra Γ :=
    CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
      (NonUnitalStarAlgHom.id ℂ (ReducedRegularGroupAlgebra Γ))
  exact discreteGroupAmenable_of_nuclear_of_equivariant
    (StarAlgHom.id ℂ (ReducedRegularGroupAlgebra Γ)) r (fun b ↦ le_rfl) rfl (fun g b ↦ rfl) h

end Nuclear

section CrossedProduct

variable {Γ X : Type u} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [CompactSpace X]
  [ContinuousConstSMul Γ X] [MeasurableSpace X] [BorelSpace X]

local notation "B" => ReducedPointCrossedProduct Γ X
local notation "G" => ReducedRegularGroupAlgebra Γ

set_option maxHeartbeats 1800000 in
/-- A contraction of the reduced crossed product onto the reduced group algebra that integrates the
coefficients with respect to an invariant probability measure is equivariant. -/
theorem expectation_conj (μ : Measure X)
    (hInv : ∀ t : Γ, MeasurePreserving (fun x : X => t • x) μ μ)
    (r : B →ₗ[ℂ] G) (hr : ∀ b, ‖r b‖ ≤ ‖b‖)
    (hform : ∀ (f : C(X, ℂ)) (g : Γ),
      (r (reducedPointCrossedCoefficient Γ X f * reducedPointCrossedGenerator Γ X g)).val =
        (∫ x, f x ∂μ) • reducedRegularGroupOperator Γ g) (g : Γ) (b : B) :
    r (reducedRegularGroupInclusion Γ X (reducedRegularGroupUnitary Γ g) * b *
      star (reducedRegularGroupInclusion Γ X (reducedRegularGroupUnitary Γ g))) =
        reducedRegularGroupUnitary Γ g * r b * star (reducedRegularGroupUnitary Γ g : G) := by
  let u : B := reducedRegularGroupInclusion Γ X (reducedRegularGroupUnitary Γ g)
  let l : G := reducedRegularGroupUnitary Γ g
  have hrc : Continuous r := AddMonoidHomClass.continuous_of_bound r 1 fun b ↦ by
    rw [one_mul]
    exact hr b
  let S : Submodule ℂ B :=
    { carrier := {b | r (u * b * star u) = l * r b * star l}
      add_mem' := fun {a b} ha hb ↦ by
        change r (u * (a + b) * star u) = l * r (a + b) * star l
        rw [mul_add, add_mul, map_add, map_add, mul_add, add_mul]
        exact congrArg₂ _ ha hb
      zero_mem' := by
        change r (u * 0 * star u) = l * r 0 * star l
        simp only [mul_zero, zero_mul, map_zero]
      smul_mem' := fun c b hb ↦ by
        change r (u * (c • b) * star u) = l * r (c • b) * star l
        rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, mul_smul_comm, smul_mul_assoc]
        exact congrArg _ hb }
  have hS : IsClosed (S : Set B) := isClosed_eq (by fun_prop) (by fun_prop)
  have hmono : Submodule.span ℂ (pointMonomials Γ X) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, h, rfl⟩
    have h1 : u * (reducedPointCrossedCoefficient Γ X f * reducedPointCrossedGenerator Γ X h) *
        star u = reducedPointCrossedCoefficient Γ X (crossedPointCoefficientTranslate g f) *
          reducedPointCrossedGenerator Γ X (g * h * g⁻¹) := by
      refine Subtype.ext ?_
      change (reducedPointCrossedShift Γ X g).val * (reducedPointCrossedCoefficients Γ X f *
        (reducedPointCrossedShift Γ X h).val) * star (reducedPointCrossedShift Γ X g).val =
          reducedPointCrossedCoefficients Γ X (crossedPointCoefficientTranslate g f) *
            (reducedPointCrossedShift Γ X (g * h * g⁻¹)).val
      have hmul (a b : Γ) : (reducedPointCrossedShift Γ X (a * b)).val =
          (reducedPointCrossedShift Γ X a).val * (reducedPointCrossedShift Γ X b).val :=
        reducedPointCrossedShift_mul a b
      have hstar : star (reducedPointCrossedShift Γ X g).val =
          (reducedPointCrossedShift Γ X g⁻¹).val := reducedPointCrossedShift_star g
      have hcov : (reducedPointCrossedShift Γ X g).val * reducedPointCrossedCoefficients Γ X f =
          reducedPointCrossedCoefficients Γ X (crossedPointCoefficientTranslate g f) *
            (reducedPointCrossedShift Γ X g).val := reducedPointCrossedShift_covariant g f
      rw [← mul_assoc, hcov, hstar, hmul, hmul]
      simp only [mul_assoc]
    have h2 : ∫ x, crossedPointCoefficientTranslate g f x ∂μ = ∫ x, f x ∂μ :=
      (hInv g⁻¹).integral_comp (Homeomorph.smul (α := X) g⁻¹).measurableEmbedding (f : X → ℂ)
    change r _ = l * r _ * star l
    rw [h1]
    refine Subtype.ext ?_
    rw [hform, h2]
    change _ = l.val * (r _).val * star l.val
    rw [hform, mul_smul_comm, smul_mul_assoc]
    congr 1
    have h3 : (reducedRegularGroupUnitary Γ (g * h * g⁻¹) : G) =
        l * reducedRegularGroupUnitary Γ h * star l := by
      rw [map_mul, map_mul, map_inv]
      rfl
    exact congrArg Subtype.val h3
  exact closure_minimal hmono hS (pointMonomialSpan_dense Γ X b)

/-- **Nuclear crossed products**: if the group is not amenable, then the reduced crossed product by
an action with an invariant probability measure is not nuclear. The hypothesis on r is the content
of Exercise 4.1.4 in the book of Brown and Ozawa. -/
theorem not_hasUniqueCStarTensorNorm_of_expectation [PartialOrder B] [StarOrderedRing B]
    [PartialOrder G] [StarOrderedRing G] (hΓ : ¬ DiscreteGroupAmenable Γ) (μ : Measure X)
    (hInv : ∀ t : Γ, MeasurePreserving (fun x : X => t • x) μ μ) (r : B →CP G)
    (hr : ∀ b, ‖r b‖ ≤ ‖b‖) (hri : ∀ a, r (reducedRegularGroupInclusion Γ X a) = a)
    (hform : ∀ (f : C(X, ℂ)) (g : Γ),
      (r (reducedPointCrossedCoefficient Γ X f * reducedPointCrossedGenerator Γ X g)).val =
        (∫ x, f x ∂μ) • reducedRegularGroupOperator Γ g) :
    ¬ HasUniqueCStarTensorNorm.{u, u} B := by
  refine fun hB ↦ hΓ (discreteGroupAmenable_of_nuclear_of_equivariant
    (reducedRegularGroupInclusion Γ X) r hr ?_ ?_ hB)
  · have h1 := hri 1
    rwa [map_one] at h1
  · exact expectation_conj μ hInv r.toLinearMap hr hform

end CrossedProduct

end Papers.DixmierSpectra260926319v2.Certificate
