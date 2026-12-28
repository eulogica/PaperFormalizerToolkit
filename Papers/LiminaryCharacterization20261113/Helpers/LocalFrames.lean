module

public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumNorms
public import Papers.LiminaryCharacterization20261113.Helpers.FiniteRepresentationImage
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Local frames for homogeneous C*-algebras

At a point of the spectrum of an n-homogeneous C*-algebra, the functional calculus of one
self-adjoint element gives n elements with pairwise orthogonal ranges. Near that point they are
nonzero in each irreducible representation, so they have rank one and determine an orthonormal
basis of the representation space, up to one common phase.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113.Helpers

open Set Filter Topology
open scoped InnerProductSpace CStarAlgebra

universe u

section Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- In a space whose [dimension is the size of a finite index set](hyp:hdim), let P be a family of
[nonzero](hyp:hP0) [self-adjoint](hyp:hP) operators with [zero products for different
indices](hyp:hPP). Then [each P i is a multiple of the projection onto a unit vector](goal). -/
lemma exists_unit_vector_of_orthogonal_family [FiniteDimensional ℂ H]
    (hdim : Module.finrank ℂ H = Fintype.card ι) (P : ι → H →L[ℂ] H)
    (hP : ∀ i, IsSelfAdjoint (P i)) (hPP : ∀ i j, i ≠ j → P i * P j = 0) (hP0 : ∀ i, P i ≠ 0)
    (i : ι) : ∃ ξ : H, ‖ξ‖ = 1 ∧ ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, P i v = (μ * ⟪ξ, v⟫_ℂ) • ξ := by
  classical
  have hex (j : ι) : ∃ w, P j w ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 j (ContinuousLinearMap.ext h)
  choose w hw using hex
  have hinner (j k : ι) (x y : H) (hjk : j ≠ k) : ⟪P j x, P k y⟫_ℂ = 0 := by
    have h1 : ⟪P j x, P k y⟫_ℂ = ⟪x, (P j * P k) y⟫_ℂ :=
      (hP j).isSymmetric x (P k y)
    rw [h1, hPP j k hjk, zero_apply, inner_zero_right]
  have : Nonempty ι := ⟨i⟩
  let e : ι → H := fun j ↦ ((‖P j (w j)‖⁻¹ : ℝ) : ℂ) • P j (w j)
  have he : Orthonormal ℂ e := by
    refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw j))]
    · change ⟪e j, e k⟫_ℂ = 0
      rw [inner_smul_left, inner_smul_right, hinner j k _ _ hjk, mul_zero, mul_zero]
  let b : OrthonormalBasis ι ℂ H := OrthonormalBasis.mk he (by
    rw [he.linearIndependent.span_eq_top_of_card_eq_finrank hdim.symm])
  have hb (j : ι) : b j = e j := by simp [b]
  have hPe (j : ι) (hj : j ≠ i) : P i (b j) = 0 := by
    have h1 : P i (P j (w j)) = (P i * P j) (w j) := rfl
    rw [hb, map_smul, h1, hPP i j hj.symm, zero_apply, smul_zero]
  have hPi : P i (b i) = ⟪b i, P i (b i)⟫_ℂ • b i := by
    conv_lhs => rw [← b.sum_repr (P i (b i))]
    rw [Finset.sum_eq_single i]
    · rw [b.repr_apply_apply]
    · intro j _ hj
      have h1 : ⟪b j, P i (b i)⟫_ℂ = 0 := by
        rw [hb j, inner_smul_left, hinner j i _ _ hj, mul_zero]
      rw [b.repr_apply_apply, h1, zero_smul]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have hform (v : H) : P i v = (⟪b i, P i (b i)⟫_ℂ * ⟪b i, v⟫_ℂ) • b i := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [map_smul, b.repr_apply_apply, hPi, smul_smul, mul_comm]
      simp only [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp
    · intro j _ hj
      rw [map_smul, hPe j hj, smul_zero]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  refine ⟨b i, b.orthonormal.1 i, _, fun h0 ↦ ?_, hform⟩
  apply hP0 i
  ext v
  rw [hform v, h0, zero_mul, zero_smul, zero_apply]

omit [DecidableEq ι] in
/-- Let P be a family as in the previous lemma, let i₀ be an index, and let X be operators such
that [each P i X i P i₀ is nonzero](hyp:hY). Then there are [a unit vector ξ](goal) and [an
orthonormal basis b](goal) such that [P i₀ is a multiple of the projection onto ξ](goal) and
[P i X i P i₀ maps ξ to its norm times b i and vanishes on the vectors orthogonal to ξ](goal). -/
lemma exists_orthonormalBasis_of_orthogonal_family [FiniteDimensional ℂ H]
    (hdim : Module.finrank ℂ H = Fintype.card ι) (P X : ι → H →L[ℂ] H)
    (hP : ∀ i, IsSelfAdjoint (P i)) (hPP : ∀ i j, i ≠ j → P i * P j = 0) (i₀ : ι)
    (hY : ∀ i, P i * X i * P i₀ ≠ 0) :
    ∃ (ξ : H) (b : OrthonormalBasis ι ℂ H), ‖ξ‖ = 1 ∧
      (∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, P i₀ v = (μ * ⟪ξ, v⟫_ℂ) • ξ) ∧
      ∀ i v, (P i * X i * P i₀) v = ((‖P i * X i * P i₀‖ : ℂ) * ⟪ξ, v⟫_ℂ) • b i := by
  classical
  have hP0 (i : ι) : P i ≠ 0 := by
    intro h
    exact hY i (by rw [h, zero_mul, zero_mul])
  obtain ⟨ξ, hξ, μ, hμ, hform⟩ :=
    exists_unit_vector_of_orthogonal_family hdim P hP hPP hP0 i₀
  let Y : ι → H →L[ℂ] H := fun i ↦ P i * X i * P i₀
  have hξξ : ⟪ξ, ξ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ]; simp
  have hYv (i : ι) (v : H) : Y i v = ⟪ξ, v⟫_ℂ • Y i ξ := by
    have h1 (u : H) : Y i u = P i (X i (P i₀ u)) := rfl
    rw [h1, h1, hform v, hform ξ, hξξ]
    simp only [map_smul, smul_smul]
    congr 1
    ring
  have hYnorm (i : ι) : ‖Y i‖ = ‖Y i ξ‖ := by
    have h1 : Y i = InnerProductSpace.rankOne ℂ (Y i ξ) ξ := by
      ext v
      rw [InnerProductSpace.rankOne_apply]
      exact hYv i v
    conv_lhs => rw [h1]
    rw [InnerProductSpace.norm_rankOne, hξ, mul_one]
  have hYξ (i : ι) : Y i ξ ≠ 0 := by
    rw [← norm_ne_zero_iff, ← hYnorm]
    exact norm_ne_zero_iff.mpr (hY i)
  have : Nonempty ι := ⟨i₀⟩
  let e : ι → H := fun j ↦ ((‖Y j ξ‖⁻¹ : ℝ) : ℂ) • Y j ξ
  have he : Orthonormal ℂ e := by
    refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hYξ j))]
    · have h1 : ⟪Y j ξ, Y k ξ⟫_ℂ = 0 := by
        have h2 : ⟪Y j ξ, Y k ξ⟫_ℂ =
            ⟪X j (P i₀ ξ), (P j * P k) (X k (P i₀ ξ))⟫_ℂ :=
          (hP j).isSymmetric (X j (P i₀ ξ)) (P k (X k (P i₀ ξ)))
        rw [h2, hPP j k hjk, zero_apply, inner_zero_right]
      change ⟪e j, e k⟫_ℂ = 0
      rw [inner_smul_left, inner_smul_right, h1, mul_zero, mul_zero]
  let b : OrthonormalBasis ι ℂ H := OrthonormalBasis.mk he (by
    rw [he.linearIndependent.span_eq_top_of_card_eq_finrank hdim.symm])
  have hb (j : ι) : b j = e j := by simp [b]
  refine ⟨ξ, b, hξ, ⟨μ, hμ, hform⟩, fun i v ↦ ?_⟩
  change Y i v = ((‖Y i‖ : ℂ) * ⟪ξ, v⟫_ℂ) • b i
  rw [hYv i v, hb, hYnorm, smul_smul, mul_comm, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hYξ i)), Complex.ofReal_one, one_mul]

end Pointwise

section Elements

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- In a finite-dimensional complex Hilbert space with [an orthonormal basis indexed by the numbers
below n](hyp:b), there is [a self-adjoint operator whose real quasispectrum contains the numbers
1, …, n](goal). -/
lemma exists_isSelfAdjoint_with_spectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H) :
    ∃ D : H →L[ℂ] H, IsSelfAdjoint D ∧ ∀ i : Fin n, ((i : ℝ) + 1) ∈ quasispectrum ℝ D := by
  let D : H →L[ℂ] H := ∑ i : Fin n, ((i : ℝ) + 1 : ℝ) • InnerProductSpace.rankOne ℂ (b i) (b i)
  have hDb (i : Fin n) : D (b i) = ((i : ℝ) + 1 : ℝ) • b i := by
    simp only [D, sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
    rw [Finset.sum_eq_single i]
    · rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp
    · intro j _ hj
      rw [b.orthonormal.2 hj, zero_smul, smul_zero]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  refine ⟨D, ?_, fun i ↦ ?_⟩
  · refine isSelfAdjoint_sum _ fun i _ ↦ IsSelfAdjoint.smul (IsSelfAdjoint.all _) ?_
    exact (InnerProductSpace.isPositive_rankOne_self (b i)).isSelfAdjoint
  · rw [quasispectrum_eq_spectrum_union_zero]
    left
    rintro ⟨w, hw⟩
    have h1 : (w : H →L[ℂ] H) (b i) = 0 := by
      rw [hw, sub_apply, hDb, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        sub_self]
    have h2 : ((↑w⁻¹ : H →L[ℂ] H) * (w : H →L[ℂ] H)) (b i) = b i := by
      rw [Units.inv_mul]
      rfl
    have h3 : b i = 0 := by
      rw [← h2]
      change (↑w⁻¹ : H →L[ℂ] H) ((w : H →L[ℂ] H) (b i)) = 0
      rw [h1, map_zero]
    exact b.orthonormal.ne_zero i h3

/-- Let π be [an irreducible representation of finite dimension n](hyp:hdim), and let i₀ be an
index below n. Then [there are self-adjoint elements p i with zero products for different indices,
and elements x i, such that each p i x i p i₀ has norm larger than one in the
representation](goal). -/
theorem exists_orthogonal_family (π : HilbertRepresentation.{u, u} A) [FiniteDimensional ℂ π.H]
    {n : ℕ} (hdim : Module.finrank ℂ π.H = n) (i₀ : Fin n) :
    ∃ p x : Fin n → A, (∀ i, IsSelfAdjoint (p i)) ∧ (∀ i j, i ≠ j → p i * p j = 0) ∧
      ∀ i, 1 < ‖π.ρ (p i * x i * p i₀)‖ := by
  have hsurj := finiteDimensional_representation_surjective π
  obtain ⟨D, hD, hDσ⟩ := exists_isSelfAdjoint_with_spectrum
    ((stdOrthonormalBasis ℂ π.H).reindex (finCongr hdim))
  obtain ⟨h', hh'⟩ := hsurj D
  let h : A := (1 / 2 : ℂ) • (h' + star h')
  have hh : IsSelfAdjoint h := by
    change star h = h
    simp only [h, star_smul, star_add, star_star]
    rw [add_comm]
    congr 1
    norm_num
  have hπh : π.ρ h = D := by
    simp only [h, map_smul, map_add, map_star, hh', hD.star_eq]
    rw [← two_smul ℂ D, smul_smul]
    norm_num
  let f : Fin n → ℝ → ℝ := fun i r ↦ max 0 (1 / 4 - |r - ((i : ℝ) + 1)|)
  have hf (i : Fin n) : Continuous (f i) := by fun_prop
  have hf0 (i : Fin n) : f i 0 = 0 := by
    have h1 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h2 : |0 - ((i : ℝ) + 1)| = (i : ℝ) + 1 := by
      rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]
    simp only [f, h2]
    exact max_eq_left (by linarith)
  have hff (i j : Fin n) (hij : i ≠ j) (r : ℝ) : f i r * f j r = 0 := by
    by_contra hne
    have h1 : 0 < 1 / 4 - |r - ((i : ℝ) + 1)| := by
      by_contra h2
      exact hne (by simp only [f]; rw [max_eq_left (not_lt.mp h2), zero_mul])
    have h2 : 0 < 1 / 4 - |r - ((j : ℝ) + 1)| := by
      by_contra h2
      exact hne (by simp only [f]; rw [max_eq_left (b := 1 / 4 - |r - ((j : ℝ) + 1)|)
        (not_lt.mp h2), mul_zero])
    have h3 : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| < 1 := by
      have h4 := abs_sub_le ((i : ℝ) + 1) r ((j : ℝ) + 1)
      rw [abs_sub_comm ((i : ℝ) + 1) r] at h4
      have h5 : ((i : ℝ) + 1) - ((j : ℝ) + 1) = (i : ℝ) - j := by ring
      rw [h5] at h4
      linarith
    have h4 : |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| < 1 := by exact_mod_cast h3
    have h5 := Int.abs_lt_one_iff.mp h4
    exact hij (Fin.ext (by omega))
  let p : Fin n → A := fun i ↦ cfcₙ (f i) h
  have hp (i : Fin n) : IsSelfAdjoint (p i) := cfcₙ_predicate (f i) h
  have hpp (i j : Fin n) (hij : i ≠ j) : p i * p j = 0 := by
    change cfcₙ (f i) h * cfcₙ (f j) h = 0
    rw [← cfcₙ_mul (f i) (f j) h (hf i).continuousOn (hf0 i) (hf j).continuousOn (hf0 j),
      cfcₙ_congr (g := fun _ ↦ 0) fun r _ ↦ hff i j hij r, cfcₙ_const_zero]
  have hπp (i : Fin n) : π.ρ (p i) ≠ 0 := by
    intro h0
    have h1 : π.ρ (p i) = cfcₙ (f i) D := by
      rw [← hπh]
      exact π.ρ.map_cfcₙ (f i) h (hf i).continuousOn (hf0 i) (map_continuous π.ρ) hh
        (hh.map π.ρ)
    have h2 : (1 / 4 : ℝ) ∈ quasispectrum ℝ (cfcₙ (f i) D) := by
      rw [cfcₙ_map_quasispectrum (f i) D (hf i).continuousOn (hf0 i)]
      exact ⟨_, hDσ i, by simp [f]⟩
    rw [← h1, h0, CFC.quasispectrum_zero_eq] at h2
    norm_num at h2
  have hx (i : Fin n) : ∃ x : A, 1 < ‖π.ρ (p i * x * p i₀)‖ := by
    obtain ⟨v, hv⟩ : ∃ v, π.ρ (p i₀) v ≠ 0 := by
      by_contra h
      push Not at h
      exact hπp i₀ (ContinuousLinearMap.ext h)
    obtain ⟨w, hw⟩ : ∃ w, π.ρ (p i) w ≠ 0 := by
      by_contra h
      push Not at h
      exact hπp i (ContinuousLinearMap.ext h)
    obtain ⟨x, hx⟩ := hsurj (InnerProductSpace.rankOne ℂ w (π.ρ (p i₀) v))
    have hne : π.ρ (p i * x * p i₀) ≠ 0 := by
      intro h0
      have h1 : π.ρ (p i * x * p i₀) v =
          ⟪π.ρ (p i₀) v, π.ρ (p i₀) v⟫_ℂ • π.ρ (p i) w := by
        rw [map_mul, map_mul, hx]
        change π.ρ (p i) (InnerProductSpace.rankOne ℂ w (π.ρ (p i₀) v) (π.ρ (p i₀) v)) = _
        rw [InnerProductSpace.rankOne_apply, map_smul]
      rw [h0, zero_apply] at h1
      exact smul_ne_zero (inner_self_ne_zero.mpr hv) hw h1.symm
    let N : ℝ := ‖π.ρ (p i * x * p i₀)‖
    have hN : 0 < N := norm_pos_iff.mpr hne
    refine ⟨((2 / N : ℝ) : ℂ) • x, ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    change 1 < 2 / N * N
    rw [div_mul_cancel₀ _ hN.ne']
    norm_num
  choose x hx using hx
  exact ⟨p, x, hp, hpp, hx⟩

end Elements

section Frames

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- A [local frame](goal) of size n over a set V of points of the spectrum of a C*-algebra consists
of [n elements](step:y) and, in each irreducible representation belonging to V, [a unit
vector](step:ξ) and [an orthonormal basis](step:b) such that [the i-th element maps the unit vector
to a multiple of the i-th basis vector and vanishes on its orthogonal complement](step:y_apply);
[the multiples, which are the norms of the elements, are larger than one](step:one_lt). -/
structure LocalFrame (n : ℕ) (V : Set (Spectrum A)) where
  y : Fin n → A
  ξ : ∀ t : V, (Quotient.out t.1).H
  b : ∀ t : V, OrthonormalBasis (Fin n) ℂ (Quotient.out t.1).H
  norm_ξ : ∀ t : V, ‖ξ t‖ = 1
  y_apply : ∀ (t : V) (i : Fin n) (v : (Quotient.out t.1).H), (Quotient.out t.1).ρ (y i) v =
    ((‖(Quotient.out t.1).ρ (y i)‖ : ℂ) * ⟪ξ t, v⟫_ℂ) • b t i
  one_lt : ∀ (t : V) (i : Fin n), 1 < ‖(Quotient.out t.1).ρ (y i)‖

/-- If [all irreducible representations have finite dimension n](hyp:hdim) and [n is
positive](hyp:hn), then [every point of an open set U](hyp:hU,ht) [has an open neighbourhood
inside U that carries a local frame of size n](goal). -/
theorem exists_localFrame {n : ℕ} (hn : 1 ≤ n)
    (hdim : ∀ t : Spectrum A, FiniteDimensional ℂ (Quotient.out t).H ∧
      Module.finrank ℂ (Quotient.out t).H = n)
    {U : Set (Spectrum A)} (hU : IsOpen U) {t₀ : Spectrum A} (ht : t₀ ∈ U) :
    ∃ V : Set (Spectrum A), IsOpen V ∧ t₀ ∈ V ∧ V ⊆ U ∧ Nonempty (LocalFrame n V) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have := (hdim t₀).1
  obtain ⟨p, x, hp, hpp, hx⟩ := exists_orthogonal_family (Quotient.out t₀) (hdim t₀).2 i₀
  let y : Fin n → A := fun i ↦ p i * x i * p i₀
  let V : Set (Spectrum A) := U ∩ ⋂ i, {t | 1 < ‖(Quotient.out t).ρ (y i)‖}
  have hV (t : V) (i : Fin n) : 1 < ‖(Quotient.out t.1).ρ (y i)‖ := mem_iInter.mp t.2.2 i
  have hex (t : V) : ∃ (ξ : (Quotient.out t.1).H) (b : OrthonormalBasis (Fin n) ℂ
      (Quotient.out t.1).H), ‖ξ‖ = 1 ∧ ∀ i v, (Quotient.out t.1).ρ (y i) v =
        ((‖(Quotient.out t.1).ρ (y i)‖ : ℂ) * ⟪ξ, v⟫_ℂ) • b i := by
    have := (hdim t.1).1
    let π := Quotient.out t.1
    obtain ⟨ξ, b, hξ, -, hb⟩ := exists_orthonormalBasis_of_orthogonal_family
      (by rw [(hdim t.1).2, Fintype.card_fin]) (fun i ↦ π.ρ (p i)) (fun i ↦ π.ρ (x i))
      (fun i ↦ (hp i).map π.ρ) (fun i j hij ↦ by rw [← map_mul, hpp i j hij, map_zero]) i₀
      (fun i h ↦ by
        have h1 := hV t i
        have h2 : π.ρ (y i) = 0 := by rw [map_mul, map_mul]; exact h
        rw [h2, norm_zero] at h1
        linarith)
    refine ⟨ξ, b, hξ, fun i v ↦ ?_⟩
    have h1 := hb i v
    rw [← map_mul, ← map_mul] at h1
    exact h1
  choose ξ b hξ hb using hex
  exact ⟨V, hU.inter (isOpen_iInter_of_finite fun i ↦ isOpen_norm_out_gt _ _),
    ⟨ht, mem_iInter.mpr hx⟩, inter_subset_left, ⟨⟨y, ξ, b, hξ, hb, hV⟩⟩⟩

namespace LocalFrame

variable {n : ℕ} {V : Set (Spectrum A)} (F : LocalFrame n V)

/-- [The adjoint of the i-th element of a local frame maps a vector to a multiple of the unit
vector](goal). -/
lemma star_y_apply (t : V) (i : Fin n) (v : (Quotient.out t.1).H) :
    (Quotient.out t.1).ρ (star (F.y i)) v =
      ((‖(Quotient.out t.1).ρ (F.y i)‖ : ℂ) * ⟪F.b t i, v⟫_ℂ) • F.ξ t := by
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    F.y_apply, inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm]
  ring

/-- [The matrix of an element](goal) in the irreducible representation at a point t of V is taken
with respect to the orthonormal basis of the frame; [this is a star homomorphism into the n by n
complex matrices](goal). -/
noncomputable def matrix (t : V) : A →⋆ₙₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ where
  toFun a := CStarMatrix.ofMatrix fun i j ↦ ⟪F.b t i, (Quotient.out t.1).ρ a (F.b t j)⟫_ℂ
  map_smul' c a := by
    ext i j
    change ⟪F.b t i, (Quotient.out t.1).ρ (c • a) (F.b t j)⟫_ℂ =
      c * ⟪F.b t i, (Quotient.out t.1).ρ a (F.b t j)⟫_ℂ
    rw [map_smul, smul_apply, inner_smul_right]
  map_zero' := by
    ext i j
    change ⟪F.b t i, (Quotient.out t.1).ρ 0 (F.b t j)⟫_ℂ = 0
    rw [map_zero, zero_apply, inner_zero_right]
  map_add' a c := by
    ext i j
    change ⟪F.b t i, (Quotient.out t.1).ρ (a + c) (F.b t j)⟫_ℂ =
      ⟪F.b t i, (Quotient.out t.1).ρ a (F.b t j)⟫_ℂ +
        ⟪F.b t i, (Quotient.out t.1).ρ c (F.b t j)⟫_ℂ
    rw [map_add, add_apply, inner_add_right]
  map_mul' a c := by
    ext i j
    rw [CStarMatrix.mul_apply]
    change ⟪F.b t i, (Quotient.out t.1).ρ (a * c) (F.b t j)⟫_ℂ =
      ∑ k, ⟪F.b t i, (Quotient.out t.1).ρ a (F.b t k)⟫_ℂ *
        ⟪F.b t k, (Quotient.out t.1).ρ c (F.b t j)⟫_ℂ
    rw [map_mul]
    change ⟪F.b t i, (Quotient.out t.1).ρ a ((Quotient.out t.1).ρ c (F.b t j))⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, ← (F.b t).sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
  map_star' a := by
    ext i j
    rw [CStarMatrix.star_apply]
    change ⟪F.b t i, (Quotient.out t.1).ρ (star a) (F.b t j)⟫_ℂ =
      starRingEnd ℂ ⟪F.b t j, (Quotient.out t.1).ρ a (F.b t i)⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_conj_symm]

/-- [The entries of the matrix of an element are its matrix coefficients](goal). -/
lemma matrix_apply (t : V) (a : A) (i j : Fin n) :
    F.matrix t a i j = ⟪F.b t i, (Quotient.out t.1).ρ a (F.b t j)⟫_ℂ := rfl

/-- [The entries of the matrix of an element are bounded by its norm in the
representation](goal). -/
lemma norm_matrix_apply_le (t : V) (a : A) (i j : Fin n) :
    ‖F.matrix t a i j‖ ≤ ‖(Quotient.out t.1).ρ a‖ := by
  rw [matrix_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(F.b t).orthonormal.1 i, one_mul]
  refine ((Quotient.out t.1).ρ a).le_opNorm (F.b t j) |>.trans ?_
  rw [(F.b t).orthonormal.1 j, mul_one]

/-- [An element whose matrix at t is zero](hyp:h) [vanishes in the representation at t](goal). -/
lemma out_eq_zero_of_matrix_eq_zero (t : V) {a : A} (h : F.matrix t a = 0) :
    (Quotient.out t.1).ρ a = 0 := by
  apply ContinuousLinearMap.coe_injective
  refine (F.b t).toBasis.ext fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis]
  change (Quotient.out t.1).ρ a (F.b t j) = 0
  rw [← (F.b t).sum_repr ((Quotient.out t.1).ρ a (F.b t j))]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : F.matrix t a i j = 0 := by rw [h]; rfl
  rw [(F.b t).repr_apply_apply, ← matrix_apply, h1, zero_smul]

/-- [The matrix of y i times a times the adjoint of y j has a single entry, the product of the
norms of y i and y j and the matrix coefficient of a at the unit vector](goal). -/
lemma matrix_mul_mul_star (t : V) (a : A) (i j k l : Fin n) :
    F.matrix t (F.y i * a * star (F.y j)) k l = if k = i ∧ l = j then
      (‖(Quotient.out t.1).ρ (F.y i)‖ : ℂ) * ‖(Quotient.out t.1).ρ (F.y j)‖ *
        ⟪F.ξ t, (Quotient.out t.1).ρ a (F.ξ t)⟫_ℂ else 0 := by
  rw [matrix_apply, map_mul, map_mul]
  change ⟪F.b t k, (Quotient.out t.1).ρ (F.y i) ((Quotient.out t.1).ρ a
    ((Quotient.out t.1).ρ (star (F.y j)) (F.b t l)))⟫_ℂ = _
  rw [F.star_y_apply, map_smul, F.y_apply, inner_smul_right, inner_smul_right,
    orthonormal_iff_ite.mp (F.b t).orthonormal, orthonormal_iff_ite.mp (F.b t).orthonormal]
  by_cases hk : k = i <;> by_cases hl : l = j
  · simp [hk, hl]
    ring
  · simp [hl, Ne.symm hl]
  · simp [hk]
  · simp [hk]

/-- [If the spectrum is Hausdorff](hyp:hT), then [the entries of the matrices of a fixed element are
continuous functions on V](goal). -/
theorem continuous_matrix_apply [hT : T2Space (Spectrum A)] (a : A) (i j : Fin n) :
    Continuous fun t : V ↦ F.matrix t a i j := by
  let N : Fin n → V → ℝ := fun k t ↦ ‖(Quotient.out t.1).ρ (F.y k)‖
  have hN (k : Fin n) : Continuous (N k) :=
    (continuous_norm_out (F.y k)).comp continuous_subtype_val
  have hN0 (k : Fin n) (t : V) : (N k t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (F.one_lt t k)).ne'
  let g : V → ℂ := fun t ↦ (N i t : ℂ) * N j t * F.matrix t a i j
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro s
    let κ : ℂ := g s / (N i s : ℂ) ^ 2
    let z : A := star (F.y i) * a * F.y j - κ • (star (F.y i) * F.y i)
    have hz (t : V) : ‖g t - κ * (N i t : ℂ) ^ 2‖ = ‖(Quotient.out t.1).ρ z‖ := by
      have h1 : (Quotient.out t.1).ρ z = (g t - κ * (N i t : ℂ) ^ 2) •
          InnerProductSpace.rankOne ℂ (F.ξ t) (F.ξ t) := by
        ext v
        have h2 : (Quotient.out t.1).ρ (star (F.y i) * a * F.y j) v =
            (g t * ⟪F.ξ t, v⟫_ℂ) • F.ξ t := by
          rw [map_mul, map_mul]
          change (Quotient.out t.1).ρ (star (F.y i)) ((Quotient.out t.1).ρ a
            ((Quotient.out t.1).ρ (F.y j) v)) = _
          rw [F.y_apply, map_smul, F.star_y_apply, inner_smul_right]
          congr 1
          simp only [g, matrix_apply]
          ring
        have h3 : (Quotient.out t.1).ρ (star (F.y i) * F.y i) v =
            ((N i t : ℂ) ^ 2 * ⟪F.ξ t, v⟫_ℂ) • F.ξ t := by
          rw [map_mul]
          change (Quotient.out t.1).ρ (star (F.y i)) ((Quotient.out t.1).ρ (F.y i) v) = _
          rw [F.y_apply, F.star_y_apply, inner_smul_right, inner_self_eq_norm_sq_to_K,
            (F.b t).orthonormal.1 i]
          congr 1
          simp only [N]
          simp
          ring
        rw [map_sub, map_smul, sub_apply, smul_apply, h2, h3, smul_apply,
          InnerProductSpace.rankOne_apply, smul_smul, smul_smul, ← sub_smul]
        congr 1
        ring
      rw [h1, norm_smul, InnerProductSpace.norm_rankOne, F.norm_ξ, mul_one, mul_one]
    have h1 : Tendsto (fun t : V ↦ g t - κ * (N i t : ℂ) ^ 2) (𝓝 s) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [hz]
      have h2 := ((continuous_norm_out z).comp continuous_subtype_val).tendsto s
      have h3 : ((fun t : Spectrum A ↦ ‖(Quotient.out t).ρ z‖) ∘ Subtype.val) s = 0 := by
        change ‖(Quotient.out s.1).ρ z‖ = 0
        rw [← hz s]
        simp only [κ]
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 (hN0 i s)), sub_self, norm_zero]
      rw [h3] at h2
      exact h2
    have h2 : Tendsto (fun t : V ↦ κ * (N i t : ℂ) ^ 2) (𝓝 s) (𝓝 (κ * (N i s : ℂ) ^ 2)) := by
      have h3 : Continuous fun t : V ↦ κ * (N i t : ℂ) ^ 2 := by
        have := hN i
        fun_prop
      exact h3.tendsto s
    have h3 := h1.add h2
    simp only [sub_add_cancel, zero_add] at h3
    have h4 : κ * (N i s : ℂ) ^ 2 = g s := div_mul_cancel₀ _ (pow_ne_zero 2 (hN0 i s))
    rw [h4] at h3
    exact h3
  have h1 : (fun t : V ↦ F.matrix t a i j) = fun t ↦ g t / ((N i t : ℂ) * N j t) := by
    funext t
    simp only [g]
    rw [mul_div_cancel_left₀ _ (mul_ne_zero (hN0 i t) (hN0 j t))]
  rw [h1]
  have h2 := hN i
  have h3 := hN j
  exact hg.div (by fun_prop) fun t ↦ mul_ne_zero (hN0 i t) (hN0 j t)

end LocalFrame

end Frames

end Papers.LiminaryCharacterization20261113.Helpers
