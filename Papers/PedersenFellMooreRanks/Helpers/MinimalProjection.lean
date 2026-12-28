module
public import Papers.PedersenFellMooreRanks.Helpers.HereditaryIdeals
public import Papers.PedersenFellMooreRanks.Helpers.CitedPrimitiveSpectrumSource

/-!
# Minimal projections in the image of a prime representation

Let φ be a nonzero representation of a C*-algebra A on a Hilbert space whose image is prime: for a
and b in A, if φ(axb) = 0 for all x then φ(a) = 0 or φ(b) = 0. The image contains a nonzero
projection p such that pφ(b)p is a multiple of p for all b in A, in two cases.

* A is separable and of type I. By Baire's theorem the closed set of the irreducible
  representations whose kernels contain that of φ has a generic point: a prime separable
  C*-algebra is primitive. So φ has the same kernel as an irreducible representation, and p
  corresponds to a projection of rank one.
* All irreducible representations of A have finite dimension; A need not be separable. By Baire's
  theorem the number of pairwise orthogonal nonzero self-adjoint elements of the image is bounded.
  If their number is maximal, the spectral theorem gives p as a multiple of the cube of one of them.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open Topology Set
open scoped InnerProductSpace CStarAlgebra

variable {A : Type u} [NonUnitalCStarAlgebra A] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- [Every closed subset of the dual of a C*-algebra](hyp:hC) [is a Baire space](goal). -/
lemma algebraDual_baireSpace {C : Set (AlgebraDual.{u, u} A)} (hC : IsClosed C) : BaireSpace C := by
  let e := dualHomeomorphLiminary.{u, u} A
  have h1 : BaireSpace (e '' C) :=
    LiminaryCharacterization20261113.spectrum_fellHereditarilyBaire _ (e.isClosedMap _ hC)
  exact (e.image C).symm.baireSpace

variable (φ) in
/-- For [a representation φ of a C*-algebra](hyp:φ), the [set of the classes of irreducible
representations whose kernels contain the kernel of φ](goal). -/
def kernelHull : Set (AlgebraDual.{u, u} A) := {t | ∀ a, φ a = 0 → a ∈ algebraKernel t}

/-- [A representation φ kills an element a](goal) if and only if every irreducible representation
whose kernel contains the kernel of φ does. -/
lemma apply_eq_zero_iff_kernelHull (a : A) :
    φ a = 0 ↔ ∀ t ∈ kernelHull φ, a ∈ algebraKernel t := by
  have hK : ((TwoSidedIdeal.ker φ : TwoSidedIdeal A) : Set A) = φ ⁻¹' {0} := by
    ext x
    exact TwoSidedIdeal.mem_ker φ
  have hKc : IsClosed ((TwoSidedIdeal.ker φ : TwoSidedIdeal A) : Set A) := by
    rw [hK]
    exact isClosed_singleton.preimage (map_continuous φ)
  have h1 := mem_closedStarIdeal_iff (ClosedStarIdeal.ofClosed _ hKc) a
  refine (TwoSidedIdeal.mem_ker φ).symm.trans (h1.trans ?_)
  refine forall_congr' fun t ↦ imp_congr_left ⟨fun h b hb ↦ h ?_, fun h b hb ↦ h b ?_⟩
  · exact (TwoSidedIdeal.mem_ker φ).mpr hb
  · exact (TwoSidedIdeal.mem_ker φ).mp hb

/-- [If φ(a) is nonzero](hyp:ha), [the set of points of the hull of the kernel at which a does not
vanish is nonempty](goal). -/
lemma kernelHull_inter_nonempty {a : A} (ha : φ a ≠ 0) :
    (kernelHull φ ∩ kernelOpen a).Nonempty := by
  by_contra h
  refine ha ((apply_eq_zero_iff_kernelHull a).mpr fun t ht ↦ ?_)
  by_contra hat
  exact h ⟨t, ht, hat⟩

lemma isClosed_kernelHull : IsClosed (kernelHull φ) := by
  have h1 : kernelHull φ = ⋂ a ∈ {a | φ a = 0}, (kernelOpen a)ᶜ := by
    ext t
    simp only [mem_iInter, mem_compl_iff]
    exact forall₂_congr fun a _ ↦ not_not.symm
  rw [h1]
  exact isClosed_biInter fun a _ ↦
    (TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩ : IsOpen (kernelOpen a)).isClosed_compl

/-- [An open set that contains a point t of the dual](hyp:hU,ht) [contains the set of the points at
which some element does not vanish, and t is such a point](goal). -/
lemma exists_kernelOpen_subset {U : Set (AlgebraDual.{u, u} A)} (hU : IsOpen U)
    {t : AlgebraDual.{u, u} A} (ht : t ∈ U) : ∃ a, t ∈ kernelOpen a ∧ kernelOpen a ⊆ U := by
  let e := dualHomeomorphLiminary.{u, u} A
  obtain ⟨a, h1, h2⟩ := LiminaryCharacterization20261113.spectrum_open_kernelOpen_refinement
    (e.isOpenMap _ hU) (mem_image_of_mem e ht)
  have h3 (s : AlgebraDual.{u, u} A) :
      e s ∈ LiminaryCharacterization20261113.Helpers.kernelOpen a ↔ s ∈ kernelOpen a := by
    change a ∉ LiminaryCharacterization20261113.Helpers.algebraKernel (dualToLiminary A s) ↔ _
    rw [algebraKernel_dualToLiminary]
    rfl
  refine ⟨a, (h3 t).mp h1, fun s hs ↦ ?_⟩
  exact e.injective.mem_set_image.mp (h2 ((h3 s).mpr hs))

/-- [If the image of φ is prime](hyp:hφ), then [two nonempty relatively open subsets of the hull of
its kernel meet](goal). -/
lemma isPreirreducible_kernelHull
    (hφ : ∀ a b, (∀ x, φ (a * x * b) = 0) → φ a = 0 ∨ φ b = 0) :
    IsPreirreducible (kernelHull φ) := by
  rintro U V hU hV ⟨s, hs, hsU⟩ ⟨t, ht, htV⟩
  obtain ⟨a, hsa, haU⟩ := exists_kernelOpen_subset hU hsU
  obtain ⟨b, htb, hbV⟩ := exists_kernelOpen_subset hV htV
  have h1 : ∃ x, φ (a * x * b) ≠ 0 := by
    by_contra h
    push Not at h
    exact (hφ a b h).elim (fun h ↦ hsa (hs a h)) fun h ↦ htb (ht b h)
  obtain ⟨x, hx⟩ := h1
  obtain ⟨r, hr, hrx⟩ := kernelHull_inter_nonempty hx
  induction r using Quotient.inductionOn with
  | h π =>
    refine ⟨_, hr, haU fun h ↦ hrx ?_, hbV fun h ↦ hrx ?_⟩
    · change π.1.ρ (a * x * b) = 0
      rw [map_mul, map_mul, show π.1.ρ a = 0 from h, zero_mul, zero_mul]
    · change π.1.ρ (a * x * b) = 0
      rw [map_mul, show π.1.ρ b = 0 from h, mul_zero]

/-- [A nonzero representation with prime image](hyp:h0,hφ) of [a separable C*-algebra](hyp:hA) [has
the same kernel as some irreducible representation](goal). -/
theorem exists_irreducible_kernel_eq
    (hφ : ∀ a b, (∀ x, φ (a * x * b) = 0) → φ a = 0 ∨ φ b = 0) (h0 : ∃ a, φ a ≠ 0)
    (hA : TopologicalSpace.SeparableSpace A) :
    ∃ π : IrreducibleHilbertRepresentation.{u, u} A, ∀ a, φ a = 0 ↔ π.1.ρ a = 0 := by
  have h2 : SecondCountableTopology (AlgebraDual.{u, u} A) := by
    have := LiminaryCharacterization20261113.spectrum_secondCountable_of_separable hA
    exact (dualHomeomorphLiminary.{u, u} A).isInducing.secondCountableTopology
  let C := kernelHull φ
  have hB : BaireSpace C := algebraDual_baireSpace isClosed_kernelHull
  have hC : Nonempty C := by
    obtain ⟨a, ha⟩ := h0
    obtain ⟨t, ht, _⟩ := kernelHull_inter_nonempty ha
    exact ⟨⟨t, ht⟩⟩
  let S := {V ∈ TopologicalSpace.countableBasis (AlgebraDual.{u, u} A) | (C ∩ V).Nonempty}
  have h3 : Dense (⋂ V ∈ S, ((↑) : C → AlgebraDual.{u, u} A) ⁻¹' V) := by
    refine dense_biInter_of_isOpen (fun V hV ↦ ?_)
      ((TopologicalSpace.countable_countableBasis _).mono fun V hV ↦ hV.1) fun V hV ↦ ?_
    · exact (TopologicalSpace.isOpen_of_mem_countableBasis hV.1).preimage continuous_subtype_val
    · refine dense_iff_inter_open.mpr ?_
      rintro _ ⟨W, hW, rfl⟩ ⟨t, ht⟩
      obtain ⟨s, hs, hsW, hsV⟩ := isPreirreducible_kernelHull hφ W V hW
        (TopologicalSpace.isOpen_of_mem_countableBasis hV.1) ⟨t, t.2, ht⟩ hV.2
      exact ⟨⟨s, hs⟩, hsW, hsV⟩
  obtain ⟨⟨t, ht⟩, h4⟩ := h3.nonempty
  have h5 (a : A) (ha : a ∈ algebraKernel t) : φ a = 0 := by
    by_contra h
    obtain ⟨s, hs, hsa⟩ := kernelHull_inter_nonempty h
    obtain ⟨V, hV, hsV, hVa⟩ :=
      (TopologicalSpace.isBasis_countableBasis _).exists_subset_of_mem_open hsa
        (TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩ : IsOpen (kernelOpen a))
    exact hVa (mem_iInter₂.mp h4 V ⟨hV, s, hs, hsV⟩) ha
  induction t using Quotient.inductionOn with
  | h π => exact ⟨π, fun a ↦ ⟨fun h ↦ ht a h, fun h ↦ h5 a h⟩⟩

/-- [A nonzero representation with prime image](hyp:h0,hφ) of [a separable C*-algebra of type
I](hyp:hA,hI) [has a nonzero projection p in its image such that pφ(b)p is a multiple of p for every
b](goal). -/
theorem exists_minimalProjection_of_separable
    (hφ : ∀ a b, (∀ x, φ (a * x * b) = 0) → φ a = 0 ∨ φ b = 0) (h0 : ∃ a, φ a ≠ 0)
    (hA : TopologicalSpace.SeparableSpace A) (hI : IsTypeIAlgebra A) :
    ∃ a, φ a ≠ 0 ∧ IsSelfAdjoint (φ a) ∧ φ a * φ a = φ a ∧
      ∀ b, ∃ w : ℂ, φ a * φ b * φ a = w • φ a := by
  obtain ⟨π, hπ⟩ := exists_irreducible_kernel_eq hφ h0 hA
  have hπ' {a b : A} (h : π.1.ρ a = π.1.ρ b) : φ a = φ b := by
    rw [← sub_eq_zero, ← map_sub, hπ, map_sub, h, sub_self]
  have := π.2.1
  obtain ⟨ξ, hξ⟩ := exists_unit_vector_of_nontrivial π.1.H
  let T : π.1.H →L[ℂ] π.1.H := InnerProductSpace.rankOne ℂ ξ ξ
  have hT (x : π.1.H) : T x = ⟪ξ, x⟫_ℂ • ξ := InnerProductSpace.rankOne_apply ..
  have hTs : IsStarProjection T := InnerProductSpace.isStarProjection_rankOne_self hξ
  have hTc : IsCompactOperator T := Toolkit.Foundations.Operator.isCompactOperator_rankOne ξ ξ
  obtain ⟨a, ha⟩ := hI π T hTc
  refine ⟨a, fun h ↦ ?_, ?_, ?_, fun b ↦ ⟨⟪ξ, π.1.ρ b ξ⟫_ℂ, ?_⟩⟩
  · have h1 : T ξ = 0 := by
      rw [← ha, (hπ a).mp h]
      rfl
    rw [hT, inner_self_eq_norm_sq_to_K, hξ] at h1
    have h2 : ξ = 0 := by simpa using h1
    rw [h2, norm_zero] at hξ
    exact zero_ne_one hξ
  · change star (φ a) = φ a
    rw [← map_star]
    refine hπ' ?_
    rw [map_star, ha]
    exact hTs.isSelfAdjoint
  · rw [← map_mul]
    refine hπ' ?_
    rw [map_mul, ha]
    exact hTs.isIdempotentElem
  · rw [← map_mul, ← map_mul, ← map_smul]
    refine hπ' ?_
    rw [map_mul, map_mul, map_smul, ha]
    ext x
    change T (π.1.ρ b (T x)) = ⟪ξ, π.1.ρ b ξ⟫_ℂ • T x
    rw [hT, hT, map_smul, inner_smul_right, mul_smul, smul_comm]

section Spectral

/-- [If for any two continuous functions with product zero one of the functions t ↦ t k(t) and
t ↦ t l(t) vanishes at the self-adjoint operator Y](hyp:hY,h), then [the square of Y is a real
multiple of Y](goal). -/
lemma exists_mul_self_eq_smul {Y : H →L[ℂ] H} (hY : IsSelfAdjoint Y)
    (h : ∀ k l : ℝ → ℝ, Continuous k → Continuous l → (∀ t, k t * l t = 0) →
      cfc (fun t ↦ t * k t) Y = 0 ∨ cfc (fun t ↦ t * l t) Y = 0) :
    ∃ s : ℝ, Y * Y = (s : ℂ) • Y := by
  have h1 (k : ℝ → ℝ) (hk : Continuous k) (h0 : cfc (fun t ↦ t * k t) Y = 0) :
      ∀ t ∈ spectrum ℝ Y, t * k t = 0 := by
    have h2 : cfc (fun t ↦ t * k t) Y = cfc (fun _ : ℝ ↦ (0 : ℝ)) Y := by
      rw [h0, cfc_const_zero]
    exact fun t ht ↦ eqOn_of_cfc_eq_cfc h2 (by fun_prop) (by fun_prop) hY ht
  have h2 (r s : ℝ) (hr : r ∈ spectrum ℝ Y) (hs : s ∈ spectrum ℝ Y) (hrs : r < s) :
      r = 0 ∨ s = 0 := by
    let m := (r + s) / 2
    refine (h (fun t ↦ max (m - t) 0) (fun t ↦ max (t - m) 0) (by fun_prop) (by fun_prop)
      fun t ↦ ?_).imp (fun h3 ↦ ?_) fun h3 ↦ ?_
    · rcases le_total t m with h3 | h3
      · rw [max_eq_right (sub_nonpos.mpr h3), mul_zero]
      · rw [max_eq_right (sub_nonpos.mpr h3), zero_mul]
    · refine (mul_eq_zero.mp (h1 _ (by fun_prop) h3 r hr)).resolve_right (ne_of_gt ?_)
      exact lt_max_of_lt_left (by simp only [m]; linarith)
    · refine (mul_eq_zero.mp (h1 _ (by fun_prop) h3 s hs)).resolve_right (ne_of_gt ?_)
      exact lt_max_of_lt_left (by simp only [m]; linarith)
  have h3 : ∃ s : ℝ, ∀ t ∈ spectrum ℝ Y, t * t = s * t := by
    by_cases h4 : ∃ s ∈ spectrum ℝ Y, s ≠ 0
    · obtain ⟨s, hs, hs0⟩ := h4
      refine ⟨s, fun t ht ↦ ?_⟩
      rcases lt_trichotomy t s with h5 | h5 | h5
      · rw [(h2 t s ht hs h5).resolve_right hs0, mul_zero, mul_zero]
      · rw [h5]
      · rw [(h2 s t hs ht h5).resolve_left hs0, mul_zero, mul_zero]
    · push Not at h4
      exact ⟨0, fun t ht ↦ by rw [h4 t ht, mul_zero]⟩
  obtain ⟨s, hs⟩ := h3
  refine ⟨s, ?_⟩
  have h4 : cfc (fun t : ℝ ↦ t * t) Y = cfc (fun t : ℝ ↦ s * t) Y := cfc_congr fun t ht ↦ hs t ht
  rw [cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) Y, cfc_const_mul s (fun t : ℝ ↦ t) Y,
    cfc_id' ℝ Y] at h4
  rw [h4, Complex.coe_smul]

omit [CompleteSpace H] in
/-- [If P is a nonzero element with P² = P](hyp:hP0,hP) and [D an element with PD = DP =
D](hyp:hPD,hDP), and [the square of D + rP is a multiple of D + rP for every real number
r](hyp:h), then [D is a multiple of P](goal). -/
lemma exists_eq_smul_of_mul_self {P D : H →L[ℂ] H} (hP0 : P ≠ 0) (hP : P * P = P)
    (hPD : P * D = D) (hDP : D * P = D)
    (h : ∀ r : ℝ, ∃ s : ℝ, (D + (r : ℂ) • P) * (D + (r : ℂ) • P) = (s : ℂ) • (D + (r : ℂ) • P)) :
    ∃ w : ℂ, D = w • P := by
  obtain ⟨s, hs⟩ := h 0
  have h1 : D * D = (s : ℂ) • D := by simpa using hs
  have h2 (r : ℝ) : ∃ t : ℝ, ((s : ℂ) + 2 * r - t) • D = ((r : ℂ) * (t - r)) • P := by
    obtain ⟨t, ht⟩ := h r
    refine ⟨t, ?_⟩
    have h3 : (D + (r : ℂ) • P) * (D + (r : ℂ) • P) =
        ((s : ℂ) + 2 * r) • D + ((r : ℂ) * r) • P := by
      rw [add_mul, mul_add, mul_add, h1, smul_mul_smul_comm, hP, mul_smul_comm, smul_mul_assoc,
        hDP, hPD]
      module
    rw [h3] at ht
    rw [← sub_eq_zero] at ht ⊢
    exact Eq.trans (by module) ht
  have h4 (r t : ℝ) (h5 : (s : ℂ) + 2 * r - t ≠ 0)
      (h6 : ((s : ℂ) + 2 * r - t) • D = ((r : ℂ) * (t - r)) • P) : ∃ w : ℂ, D = w • P := by
    refine ⟨((s : ℂ) + 2 * r - t)⁻¹ * ((r : ℂ) * (t - r)), ?_⟩
    rw [mul_smul, ← h6, inv_smul_smul₀ h5]
  obtain ⟨t, ht⟩ := h2 1
  obtain ⟨t', ht'⟩ := h2 2
  by_cases h5 : (s : ℂ) + 2 * (1 : ℝ) - t = 0
  · by_cases h6 : (s : ℂ) + 2 * (2 : ℝ) - t' = 0
    · exfalso
      rw [h5, zero_smul, eq_comm, smul_eq_zero, or_iff_left hP0] at ht
      rw [h6, zero_smul, eq_comm, smul_eq_zero, or_iff_left hP0] at ht'
      have h7 : s + 2 * 1 - t = 0 := by exact_mod_cast h5
      have h8 : s + 2 * 2 - t' = 0 := by exact_mod_cast h6
      have h9 : 1 * (t - 1) = 0 := by exact_mod_cast ht
      have h10 : 2 * (t' - 2) = 0 := by exact_mod_cast ht'
      linarith
    · exact h4 2 t' h6 ht'
  · exact h4 1 t h5 ht

end Spectral

section Finite

/-- For [a representation φ](hyp:φ) and [a family of elements of the algebra](hyp:x): the images
are [self-adjoint and have pairwise zero products](goal). -/
def OrthogonalImages {ι : Type*} (φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (x : ι → A) : Prop :=
  (∀ i, IsSelfAdjoint (φ (x i))) ∧ ∀ i j, i ≠ j → φ (x i) * φ (x j) = 0

/-- [If the image of φ is prime](hyp:hφ) and [φ is not zero](hyp:h0) and [every irreducible
representation of the algebra has finite dimension](hyp:hfin), then [for some n every family of n +
1 elements with self-adjoint images and pairwise zero products contains an element that φ
kills](goal). -/
theorem exists_bound_orthogonalImages
    (hφ : ∀ a b, (∀ x, φ (a * x * b) = 0) → φ a = 0 ∨ φ b = 0) (h0 : ∃ a, φ a ≠ 0)
    (hfin : IsPreliminaryAlgebra A) :
    ∃ n : ℕ, ∀ x : Fin (n + 1) → A, OrthogonalImages φ x → ∃ i, φ (x i) = 0 := by
  classical
  let C := kernelHull φ
  have hB : BaireSpace C := algebraDual_baireSpace isClosed_kernelHull
  have hCn : C.Nonempty := by
    obtain ⟨a, ha⟩ := h0
    obtain ⟨t, ht, _⟩ := kernelHull_inter_nonempty ha
    exact ⟨t, ht⟩
  have : Nonempty C := hCn.to_subtype
  -- F n is the set of the points at which every family of n + 1 elements has a zero.
  let F (n : ℕ) : Set C := {t | ∀ x : Fin (n + 1) → A, OrthogonalImages φ x →
    ∃ i, x i ∈ algebraKernel t.1}
  have hF (n : ℕ) : IsClosed (F n) := by
    have h1 : F n = ⋂ (x : Fin (n + 1) → A) (_ : OrthogonalImages φ x), ⋃ i,
        ((↑) : C → AlgebraDual.{u, u} A) ⁻¹' (kernelOpen (x i))ᶜ := by
      ext t
      simp only [F, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_preimage, mem_compl_iff]
      exact forall₂_congr fun x _ ↦ exists_congr fun i ↦ not_not.symm
    rw [h1]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_iUnion_of_finite fun i ↦
      ((TopologicalSpace.isOpen_generateFrom_of_mem ⟨x i, rfl⟩ :
        IsOpen (kernelOpen (x i))).isClosed_compl).preimage continuous_subtype_val
  have hcover : ⋃ n, F n = univ := by
    refine eq_univ_iff_forall.mpr fun ⟨t, ht⟩ ↦ ?_
    induction t using Quotient.inductionOn with
    | h π =>
      have := hfin π
      refine mem_iUnion.mpr ⟨Module.finrank ℂ π.1.H, fun x hx ↦ ?_⟩
      by_contra hcon
      push Not at hcon
      have h1 (i) : ∃ v, π.1.ρ (x i) v ≠ 0 := by
        by_contra h
        push Not at h
        exact hcon i (ContinuousLinearMap.ext h)
      choose v hv using h1
      have h2 : LinearIndependent ℂ fun i ↦ π.1.ρ (x i) (v i) := by
        refine linearIndependent_of_ne_zero_of_inner_eq_zero hv fun i j hij ↦ ?_
        have h3 : π.1.ρ (star (x i) * x j) = 0 := ht _ (by
          rw [map_mul, map_star, (hx.1 i).star_eq, hx.2 i j hij])
        have h4 := congrArg (fun T : π.1.H →L[ℂ] π.1.H ↦ ⟪v i, T (v j)⟫_ℂ) h3
        rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint] at h4
        exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm.trans
          (h4.trans (inner_zero_right _))
      have h3 := h2.fintype_card_le_finrank
      rw [Fintype.card_fin] at h3
      omega
  obtain ⟨n, ⟨t, ht⟩⟩ := nonempty_interior_of_iUnion_of_closed hF hcover
  obtain ⟨V, hVF, ⟨V', hV', rfl⟩, htV⟩ := mem_interior.mp ht
  refine ⟨n, fun x hx ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  -- The open set V' and the sets where the xᵢ do not vanish have a common point.
  obtain ⟨s, hs, hsU⟩ := isIrreducible_iff_sInter.mp ⟨hCn, isPreirreducible_kernelHull hφ⟩
    (insert V' (Finset.univ.image fun i ↦ kernelOpen (x i))) (by
      intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hU
      · exact hV'
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hU
        exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨x i, rfl⟩) (by
      intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hU
      · exact ⟨t.1, t.2, htV⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hU
        exact kernelHull_inter_nonempty (hcon i))
  have h1 : (⟨s, hs⟩ : C) ∈ F n := hVF (hsU V' (by simp))
  obtain ⟨i, hi⟩ := h1 x hx
  exact hsU (kernelOpen (x i)) (by simp) hi

/-- [Every continuous function that vanishes at 0 of a self-adjoint element of the image of
φ](hyp:hy,hf,hf0) [is in the image of φ](goal). -/
lemma exists_apply_eq_cfc {y : A} (hy : IsSelfAdjoint (φ y)) {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : f 0 = 0) : ∃ a, φ a = cfc f (φ y) := by
  let y' : A := (realPart y : A)
  have h1 : φ y' = φ y := by
    have h2 : φ y' = (realPart (φ y) : H →L[ℂ] H) := by
      simp only [y', realPart_apply_coe]
      rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_add, map_star]
    rw [h2, hy.coe_realPart]
  refine ⟨cfcₙ f y', ?_⟩
  refine (NonUnitalStarAlgHom.map_cfcₙ (S := ℂ) φ f y' (by fun_prop) hf0 (map_continuous φ)
    (realPart y).2 (by rw [h1]; exact hy)).trans ?_
  rw [h1, cfcₙ_eq_cfc]

/-- [A nonzero representation with prime image](hyp:h0,hφ) of [a C*-algebra whose irreducible
representations all have finite dimension](hyp:hfin) [has a nonzero projection p in its image such
that pφ(b)p is a multiple of p for every b](goal). -/
theorem exists_minimalProjection_of_finite
    (hφ : ∀ a b, (∀ x, φ (a * x * b) = 0) → φ a = 0 ∨ φ b = 0) (h0 : ∃ a, φ a ≠ 0)
    (hfin : IsPreliminaryAlgebra A) :
    ∃ a, φ a ≠ 0 ∧ IsSelfAdjoint (φ a) ∧ φ a * φ a = φ a ∧
      ∀ b, ∃ w : ℂ, φ a * φ b * φ a = w • φ a := by
  classical
  -- A family of the largest size.
  let P (n : ℕ) : Prop := ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ x : ι → A,
    OrthogonalImages φ x → ∃ i, φ (x i) = 0
  have hP : ∃ n, P n := by
    obtain ⟨n, hn⟩ := exists_bound_orthogonalImages hφ h0 hfin
    refine ⟨n + 1, fun ι _ hι x hx ↦ ?_⟩
    let e := (Fintype.equivFinOfCardEq hι).symm
    obtain ⟨i, hi⟩ := hn (x ∘ e) ⟨fun i ↦ hx.1 (e i), fun i j hij ↦
      hx.2 (e i) (e j) (e.injective.ne hij)⟩
    exact ⟨e i, hi⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m, P m ∧ ∀ k < m, ¬P k :=
    ⟨Nat.find hP, Nat.find_spec hP, fun k ↦ Nat.find_min hP⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := by
    rcases m with _ | _ | k
    · obtain ⟨i, -⟩ := hm Empty rfl (fun i ↦ i.elim) ⟨fun i ↦ i.elim, fun i ↦ i.elim⟩
      exact i.elim
    · obtain ⟨a, ha⟩ := h0
      obtain ⟨-, h1⟩ := hm Unit rfl (fun _ ↦ star a * a) ⟨fun _ ↦ by
        rw [map_mul, map_star]
        exact .star_mul_self _, fun i j hij ↦ (hij rfl).elim⟩
      rw [map_mul, map_star, CStarRing.star_mul_self_eq_zero_iff] at h1
      exact (ha h1).elim
    · exact ⟨k, rfl⟩
  obtain ⟨ι, _, hι, x, hx, hx0⟩ : ∃ (ι : Type) (_ : Fintype ι) (_ : Fintype.card ι = k + 1)
      (x : ι → A), OrthogonalImages φ x ∧ ∀ i, φ (x i) ≠ 0 := by
    have h1 := hmin (k + 1) (Nat.lt_succ_self _)
    simp only [P] at h1
    push Not at h1
    obtain ⟨ι, hι, h2, x, hx, h3⟩ := h1
    exact ⟨ι, hι, h2, x, hx, h3⟩
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  -- An element orthogonal to all but one of them has at most one nonzero point in its spectrum.
  have hone (y : A) (hy : IsSelfAdjoint (φ y)) (hyx : ∀ i, i ≠ i₀ → φ y * φ (x i) = 0) :
      ∃ s : ℝ, φ y * φ y = (s : ℂ) • φ y := by
    refine exists_mul_self_eq_smul hy fun f g hf hg hfg ↦ ?_
    obtain ⟨u, hu⟩ := exists_apply_eq_cfc hy (f := fun t ↦ t * f t) (by fun_prop) (zero_mul _)
    obtain ⟨v, hv⟩ := exists_apply_eq_cfc hy (f := fun t ↦ t * g t) (by fun_prop) (zero_mul _)
    have hus : IsSelfAdjoint (φ u) := hu ▸ cfc_predicate _ _
    have hvs : IsSelfAdjoint (φ v) := hv ▸ cfc_predicate _ _
    have huv : φ u * φ v = 0 := by
      rw [hu, hv, ← cfc_mul (fun t ↦ t * f t) (fun t ↦ t * g t) (φ y)]
      have h1 (t : ℝ) : t * f t * (t * g t) = 0 := by
        rw [mul_mul_mul_comm, hfg, mul_zero]
      simp only [h1]
      exact cfc_const_zero ℝ _
    have hcx (h : ℝ → ℝ) (hh : Continuous h) (i : ι) (hi : i ≠ i₀) :
        cfc (fun t ↦ t * h t) (φ y) * φ (x i) = 0 := by
      have h1 : cfc (fun t ↦ t * h t) (φ y) = cfc h (φ y) * φ y := by
        have h2 : (fun t ↦ t * h t) = fun t ↦ h t * t := funext fun t ↦ mul_comm _ _
        rw [h2, cfc_mul h (fun t ↦ t) (φ y), cfc_id' ℝ (φ y)]
      rw [h1, mul_assoc, hyx i hi, mul_zero]
    have hstar {S T : H →L[ℂ] H} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (h : S * T = 0) :
        T * S = 0 := by
      have h1 := congrArg star h
      rwa [star_mul, star_zero, hS.star_eq, hT.star_eq] at h1
    let x' : Option (Option {i // i ≠ i₀}) → A
      | none => u
      | some none => v
      | some (some i) => x i
    have hx' : OrthogonalImages φ x' := by
      constructor
      · rintro (_ | _ | i)
        exacts [hus, hvs, hx.1 i]
      · rintro (_ | _ | i) (_ | _ | j) hij
        · exact (hij rfl).elim
        · exact huv
        · change φ u * φ (x j) = 0
          rw [hu]
          exact hcx f hf j j.2
        · exact hstar hus hvs huv
        · exact (hij rfl).elim
        · change φ v * φ (x j) = 0
          rw [hv]
          exact hcx g hg j j.2
        · refine hstar hus (hx.1 i) ?_
          rw [hu]
          exact hcx f hf i i.2
        · refine hstar hvs (hx.1 i) ?_
          rw [hv]
          exact hcx g hg i i.2
        · exact hx.2 i j fun h ↦ hij (congrArg (some ∘ some) (Subtype.ext h))
    have hcard : Fintype.card (Option (Option {i // i ≠ i₀})) = k + 2 := by
      rw [Fintype.card_option, Fintype.card_option, Fintype.card_subtype_compl, hι,
        Fintype.card_unique]
      omega
    obtain ⟨i, hi⟩ := hm _ hcard x' hx'
    match i, hi with
    | none, hi => exact Or.inl (hu ▸ hi)
    | some none, hi => exact Or.inr (hv ▸ hi)
    | some (some i), hi => exact (hx0 i hi).elim
  -- The projection is a multiple of the cube of the remaining element.
  let X := φ (x i₀)
  have hX : IsSelfAdjoint X := hx.1 i₀
  have hX2 : X * X ≠ 0 := fun h ↦ hx0 i₀ (by
    rw [← CStarRing.star_mul_self_eq_zero_iff, hX.star_eq]
    exact h)
  have hX3 : X * X * X ≠ 0 := fun h ↦ hX2 (by
    rw [← CStarRing.star_mul_self_eq_zero_iff, star_mul, hX.star_eq, ← mul_assoc, h, zero_mul])
  have hYs : IsSelfAdjoint (X * X * X) := by
    rw [IsSelfAdjoint, star_mul, star_mul, hX.star_eq, mul_assoc]
  have hYx (i : ι) (hi : i ≠ i₀) : X * X * X * φ (x i) = 0 := by
    rw [mul_assoc, hx.2 i₀ i hi.symm, mul_zero]
  have hY : φ (x i₀ * x i₀ * x i₀) = X * X * X := by rw [map_mul, map_mul]
  obtain ⟨s, hs⟩ := hone (x i₀ * x i₀ * x i₀) (by rw [hY]; exact hYs) (by rw [hY]; exact hYx)
  rw [hY] at hs
  have hs0 : s ≠ 0 := fun h ↦ hX3 (by
    rw [← CStarRing.star_mul_self_eq_zero_iff, hYs.star_eq, hs, h, Complex.ofReal_zero, zero_smul])
  have hs0' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
  obtain ⟨a, ha⟩ : ∃ a, φ a = ((s⁻¹ : ℝ) : ℂ) • (X * X * X) :=
    ⟨((s⁻¹ : ℝ) : ℂ) • (x i₀ * x i₀ * x i₀), by rw [map_smul, hY]⟩
  have ha0 : φ a ≠ 0 := by
    rw [ha]
    exact smul_ne_zero (by exact_mod_cast inv_ne_zero hs0) hX3
  have has : IsSelfAdjoint (φ a) := by
    rw [ha, IsSelfAdjoint, star_smul, hYs.star_eq, ← starRingEnd_apply, Complex.conj_ofReal]
  have haa : φ a * φ a = φ a := by
    rw [ha, smul_mul_smul_comm, hs, smul_smul]
    congr 1
    push_cast
    field_simp
  have hax (i : ι) (hi : i ≠ i₀) : φ a * φ (x i) = 0 := by
    rw [ha, smul_mul_assoc, hYx i hi, smul_zero]
  have hsa (b : A) (hb : IsSelfAdjoint (φ b)) : ∃ w : ℂ, φ a * φ b * φ a = w • φ a := by
    refine exists_eq_smul_of_mul_self ha0 haa ?_ ?_ fun r ↦ ?_
    · rw [← mul_assoc, ← mul_assoc, haa]
    · rw [mul_assoc, haa]
    · have h1 : φ (a * b * a + (r : ℂ) • a) = φ a * φ b * φ a + (r : ℂ) • φ a := by
        rw [map_add, map_mul, map_mul, map_smul]
      rw [← h1]
      refine hone _ ?_ fun i hi ↦ ?_
      · rw [h1]
        refine .add ?_ ?_
        · rw [IsSelfAdjoint, star_mul, star_mul, has.star_eq, hb.star_eq, mul_assoc]
        · rw [IsSelfAdjoint, star_smul, has.star_eq, ← starRingEnd_apply, Complex.conj_ofReal]
      · rw [h1, add_mul, mul_assoc, hax i hi, mul_zero, smul_mul_assoc, hax i hi, smul_zero,
          add_zero]
  refine ⟨a, ha0, has, haa, fun b ↦ ?_⟩
  have hre (c : selfAdjoint A) : IsSelfAdjoint (φ c) := by
    rw [IsSelfAdjoint, ← map_star, c.2.star_eq]
  obtain ⟨w, hw⟩ := hsa (realPart b) (hre _)
  obtain ⟨w', hw'⟩ := hsa (imaginaryPart b) (hre _)
  refine ⟨w + Complex.I * w', ?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart b]
  rw [map_add, map_smul, mul_add, add_mul, hw, mul_smul_comm, smul_mul_assoc, hw', smul_smul,
    add_smul]

end Finite

end Papers.PedersenFellMooreRanks
