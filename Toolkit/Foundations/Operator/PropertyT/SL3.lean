module

public import Toolkit.Foundations.Operator.PropertyT.SL3Certificate
public import Toolkit.Foundations.Operator.PropertyT.SL3Generation

/-!
# Kazhdan's property (T) for SL₃(ℤ)

D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed subgroups*,
Funct. Anal. Appl. 1 (1967). The proof here is the one by sums of squares: the certificate of
`SL3Certificate` gives ε Σ ‖s v - v‖² ≤ ‖Σ (v - s v)‖² for the twelve elementary matrices s and all
vectors v in all unitary representations. These matrices generate the group, so the spectral gap
criterion of `SpectralGap` applies. The method is due to N. Ozawa and to T. Netzer and A. Thom. -/

@[expose] public section

namespace Toolkit.Foundations.Operator.PropertyT

open Matrix Matrix.SpecialLinearGroup
open scoped InnerProductSpace

namespace IntMatrix3

/-- The matrix with the given entries. -/
def toMatrix (x : IntMatrix3) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![x.a, x.b, x.c; x.d, x.e, x.f; x.g, x.h, x.i]

lemma toMatrix_injective : Function.Injective toMatrix := by
  intro x y h
  have h1 : ∀ i j, x.toMatrix i j = y.toMatrix i j := fun i j ↦ by rw [h]
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := x
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := y
  rw [IntMatrix3.mk.injEq]
  exact ⟨h1 0 0, h1 0 1, h1 0 2, h1 1 0, h1 1 1, h1 1 2, h1 2 0, h1 2 1, h1 2 2⟩

lemma toMatrix_mul (x y : IntMatrix3) : (mul x y).toMatrix = x.toMatrix * y.toMatrix := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> rfl

lemma toMatrix_one : one.toMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma det_toMatrix (x : IntMatrix3) : x.toMatrix.det = x.det := by
  rw [Matrix.det_fin_three]
  change x.a * x.e * x.i - x.a * x.f * x.h - x.b * x.d * x.i + x.b * x.f * x.g + x.c * x.d * x.h -
    x.c * x.e * x.g = x.a * (x.e * x.i - x.f * x.h) - x.b * (x.d * x.i - x.f * x.g) +
      x.c * (x.d * x.h - x.e * x.g)
  ring

/-- The element of SL₃(ℤ) with the given entries, and 1 if the determinant is not 1. -/
def toSL (x : IntMatrix3) : SpecialLinearGroup (Fin 3) ℤ :=
  if h : x.det = 1 then ⟨x.toMatrix, x.det_toMatrix.trans h⟩ else 1

lemma coe_toSL {x : IntMatrix3} (h : x.det = 1) : x.toSL.1 = x.toMatrix := by
  have h1 : x.toSL = ⟨x.toMatrix, x.det_toMatrix.trans h⟩ := dif_pos h
  rw [h1]

lemma toSL_one : one.toSL = 1 := Subtype.ext ((coe_toSL rfl).trans toMatrix_one)

lemma toSL_mul {x y : IntMatrix3} (hx : x.det = 1) (hy : y.det = 1) :
    (mul x y).toSL = x.toSL * y.toSL := by
  have h : (mul x y).det = 1 := by
    rw [← det_toMatrix, toMatrix_mul, Matrix.det_mul, det_toMatrix, det_toMatrix, hx, hy, one_mul]
  apply Subtype.ext
  rw [coe_toSL h, coe_mul, coe_toSL hx, coe_toSL hy, toMatrix_mul]

/-- The elementary matrix with the entry 1 at (i, j). -/
def elementary (i j : Fin 3) : IntMatrix3 :=
  let t : Fin 3 → Fin 3 → ℤ := fun k l ↦ if k = i ∧ l = j then 1 else 0
  ⟨1, t 0 1, t 0 2, t 1 0, 1, t 1 2, t 2 0, t 2 1, 1⟩

lemma toMatrix_elementary : ∀ i j : Fin 3, i ≠ j →
    (elementary i j).toMatrix = Matrix.transvection i j 1 := by
  decide +kernel

end IntMatrix3

/-- [All entries of the certificate have determinant 1 and correct inverses](goal). -/
lemma sl3Certificate_valid : ∀ x ∈ sl3Certificate, x.key.det = 1 ∧ x.inv.det = 1 ∧
    x.inv.mul x.key = IntMatrix3.one := by
  decide +kernel

lemma sl3CertificateGenerators_subset {x : CertificateEntry IntMatrix3}
    (hx : x ∈ sl3CertificateGenerators) : x ∈ sl3Certificate :=
  List.mem_append_left _ hx

lemma toSL_inv {x : CertificateEntry IntMatrix3} (hx : x ∈ sl3Certificate) :
    x.inv.toSL = x.key.toSL⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := sl3Certificate_valid x hx
  rw [← mul_eq_one_iff_eq_inv, ← IntMatrix3.toSL_mul h2 h1, h3, IntMatrix3.toSL_one]

/-- The twelve elementary matrices E(i, j)^{±1} in SL₃(ℤ). -/
def sl3Generators : Finset (SpecialLinearGroup (Fin 3) ℤ) :=
  (sl3CertificateGenerators.map fun x ↦ x.key.toSL).toFinset

lemma mem_sl3Generators {g : SpecialLinearGroup (Fin 3) ℤ} :
    g ∈ sl3Generators ↔ ∃ x ∈ sl3CertificateGenerators, x.key.toSL = g := by
  rw [sl3Generators, List.mem_toFinset, List.mem_map]

lemma nodup_sl3CertificateGenerators :
    (sl3CertificateGenerators.map fun x ↦ x.key.toSL).Nodup := by
  have h1 : (sl3CertificateGenerators.map fun x ↦ x.key).Nodup := by decide +kernel
  have h2 := h1.map_on (f := IntMatrix3.toSL) fun x hx y hy h ↦ by
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    apply IntMatrix3.toMatrix_injective
    rw [← IntMatrix3.coe_toSL (sl3Certificate_valid _ (sl3CertificateGenerators_subset hx')).1,
      ← IntMatrix3.coe_toSL (sl3Certificate_valid _ (sl3CertificateGenerators_subset hy')).1, h]
  rwa [List.map_map] at h2

lemma sum_sl3Generators {A : Type*} [AddCommMonoid A]
    (f : SpecialLinearGroup (Fin 3) ℤ → A) :
    ∑ s ∈ sl3Generators, f s = (sl3CertificateGenerators.map fun x ↦ f x.key.toSL).sum := by
  rw [sl3Generators, List.sum_toFinset f nodup_sl3CertificateGenerators, List.map_map]
  rfl

lemma inv_mem_sl3Generators {g : SpecialLinearGroup (Fin 3) ℤ} (hg : g ∈ sl3Generators) :
    g⁻¹ ∈ sl3Generators := by
  obtain ⟨x, hx, rfl⟩ := mem_sl3Generators.mp hg
  have h1 : ∀ x ∈ sl3CertificateGenerators, ∃ y ∈ sl3CertificateGenerators, y.key = x.inv := by
    decide +kernel
  obtain ⟨y, hy, hxy⟩ := h1 x hx
  exact mem_sl3Generators.mpr ⟨y, hy, by
    rw [hxy, toSL_inv (sl3CertificateGenerators_subset hx)]⟩

/-- [The twelve elementary matrices generate SL₃(ℤ)](goal). -/
lemma closure_sl3Generators :
    Subgroup.closure (sl3Generators : Set (SpecialLinearGroup (Fin 3) ℤ)) = ⊤ := by
  refine eq_top_of_transvection_mem _ fun i j hij ↦ Subgroup.subset_closure ?_
  have h1 : ∀ i j : Fin 3, i ≠ j →
      ∃ x ∈ sl3CertificateGenerators, x.key = IntMatrix3.elementary i j := by
    decide +kernel
  obtain ⟨x, hx, hxy⟩ := h1 i j hij
  refine Finset.mem_coe.mpr (mem_sl3Generators.mpr ⟨x, hx, Subtype.ext ?_⟩)
  rw [IntMatrix3.coe_toSL (sl3Certificate_valid _ (sl3CertificateGenerators_subset hx)).1, hxy,
    IntMatrix3.toMatrix_elementary i j hij]
  rfl

lemma card_sl3Generators : sl3Generators.card = 12 := by
  rw [sl3Generators, List.toFinset_card_of_nodup nodup_sl3CertificateGenerators, List.length_map]
  rfl

lemma sum_map_coeff {A : Type*} [AddCommMonoid A] (f : CertificateEntry IntMatrix3 → A)
    (h1 : ∀ x ∈ sl3Certificate, x.d = 0 → f x = 0) :
    (sl3Certificate.map f).sum = (sl3CertificateGenerators.map f).sum := by
  have h2 : ∀ x ∈ sl3CertificateRest1 ++ (sl3CertificateRest2 ++ sl3CertificateRest3), x.d = 0 := by
    decide +kernel
  rw [sl3Certificate, List.map_append, List.sum_append]
  have h3 : ((sl3CertificateRest1 ++ (sl3CertificateRest2 ++ sl3CertificateRest3)).map f).sum = 0 :=
    List.sum_eq_zero fun a ha ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact h1 x (List.mem_append_right _ hx) (h2 x hx)
  rw [h3, add_zero]

lemma d_sl3CertificateGenerators : ∀ x ∈ sl3CertificateGenerators, x.d = 1 := by decide +kernel

section Representation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma two_mul_re_inner_sub {Γ : Type*} [Group Γ] (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (g h : Γ) (v : E) :
    2 * (⟪π g v - v, π h v - v⟫_ℂ).re =
      ‖π g v - v‖ ^ 2 + ‖π h v - v‖ ^ 2 - ‖π (g⁻¹ * h) v - v‖ ^ 2 := by
  have h1 := @norm_sub_sq ℂ E _ _ _ (π g v - v) (π h v - v)
  have h2 : ‖π (g⁻¹ * h) v - v‖ = ‖(π g v - v) - (π h v - v)‖ := by
    have h3 : π g (π (g⁻¹ * h) v - v) = π h v - π g v := by
      rw [map_sub]
      change (π g * π (g⁻¹ * h)) v - _ = _
      rw [← map_mul, mul_inv_cancel_left]
    rw [← (π g).norm_map, h3, norm_sub_rev, sub_sub_sub_cancel_right]
  rw [h2, h1]
  change 2 * _ = _ - (_ - 2 * (⟪π g v - v, π h v - v⟫_ℂ).re + _)
  ring

/-- **The spectral gap of SL₃(ℤ)**: [in all unitary representations, a positive multiple of Σ ‖s v -
v‖² is at most ‖Σ (v - s v)‖²](goal), where s runs over the elementary matrices E(i, j)^{±1}. -/
theorem sl3_spectralGap (π : SpecialLinearGroup (Fin 3) ℤ →* (E ≃ₗᵢ[ℂ] E)) (v : E) :
    (23826827 / 2500000000 : ℝ) * energy sl3Generators π v ≤
      ‖laplacian sl3Generators π v‖ ^ 2 := by
  let θ : IntMatrix3 → ℝ := fun x ↦ ‖π x.toSL v - v‖ ^ 2
  have h0 : θ IntMatrix3.one = 0 := by
    change ‖π IntMatrix3.one.toSL v - v‖ ^ 2 = 0
    rw [IntMatrix3.toSL_one, map_one]
    change ‖v - v‖ ^ 2 = 0
    rw [sub_self, norm_zero, zero_pow two_ne_zero]
  have h1 := le_of_certificate (θ := θ) (fun _ ↦ sq_nonneg _) h0 sl3Certificate
    (fun x ↦ π x.toSL v - v) (fun x hx y hy ↦ by
      obtain ⟨-, h2, -⟩ := sl3Certificate_valid x hx
      obtain ⟨h3, -, -⟩ := sl3Certificate_valid y hy
      change _ = ‖_‖ ^ 2 + ‖_‖ ^ 2 - ‖π (x.inv.mul y.key).toSL v - v‖ ^ 2
      rw [IntMatrix3.toSL_mul h2 h3, toSL_inv hx]
      exact two_mul_re_inner_sub π _ _ v)
    (fun x hx ↦ by
      change ‖π x.inv.toSL v - v‖ ^ 2 = ‖π x.key.toSL v - v‖ ^ 2
      have h2 : π x.key.toSL (π x.key.toSL⁻¹ v - v) = v - π x.key.toSL v := by
        rw [map_sub]
        change (π x.key.toSL * π x.key.toSL⁻¹) v - _ = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [toSL_inv hx, ← (π x.key.toSL).norm_map, h2, norm_sub_rev])
    check_sl3Certificate
  have h4 : (sl3Certificate.map fun x ↦ (x.d : ℝ) * θ x.key).sum = energy sl3Generators π v := by
    rw [sum_map_coeff _ fun x _ hx ↦ by rw [hx, Int.cast_zero, zero_mul], energy, sum_sl3Generators]
    refine congrArg List.sum (List.map_congr_left fun x hx ↦ ?_)
    rw [d_sl3CertificateGenerators x hx, Int.cast_one, one_mul]
  have h5 : (sl3Certificate.map fun x ↦ (x.d : ℂ) • (π x.key.toSL v - v)).sum =
      -laplacian sl3Generators π v := by
    rw [sum_map_coeff _ fun x _ hx ↦ by rw [hx, Int.cast_zero, zero_smul], laplacian,
      ← Finset.sum_neg_distrib, sum_sl3Generators]
    refine congrArg List.sum (List.map_congr_left fun x hx ↦ ?_)
    rw [d_sl3CertificateGenerators x hx, Int.cast_one, one_smul, neg_sub]
  rw [h4, h5, norm_neg] at h1
  push_cast at h1
  linarith

/-- **Kazhdan's property (T) for SL₃(ℤ)**: [a unitary representation of SL₃(ℤ) with a unit vector
that all elementary matrices E(i, j)^{±1} move by less than a fixed constant has a nonzero invariant
vector](goal). -/
theorem sl3_exists_invariant [CompleteSpace E]
    (π : SpecialLinearGroup (Fin 3) ℤ →* (E ≃ₗᵢ[ℂ] E)) {ξ : E} (hξ : ‖ξ‖ = 1)
    (hξS : ∀ s ∈ sl3Generators, ‖π s ξ - ξ‖ ≤ 1 / 3000) : ∃ η : E, η ≠ 0 ∧ ∀ g, π g η = η := by
  have h0 : sl3Generators.Nonempty := Finset.card_pos.mp (by rw [card_sl3Generators]; norm_num)
  refine exists_invariant_of_spectralGap (fun s ↦ inv_mem_sl3Generators) closure_sl3Generators h0
    (by norm_num) ?_ (sl3_spectralGap π) hξ fun s hs ↦ (hξS s hs).trans ?_
  · rw [card_sl3Generators]
    norm_num
  · rw [card_sl3Generators]
    norm_num

end Representation

end Toolkit.Foundations.Operator.PropertyT
