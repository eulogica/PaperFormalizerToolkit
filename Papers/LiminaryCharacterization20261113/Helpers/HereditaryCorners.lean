module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Papers.LiminaryCharacterization20261113.Helpers.RankCutoffs

/-!
# Hereditary algebras of positive elements

The norm closure of `a A a`, for a positive element `a` of a C*-algebra `A`, is a hereditary
C*-subalgebra that contains `a`, and a separable C*-algebra is the closure of `h A h` for some
positive element `h`. These are Propositions II.3.4.2(ii) and II.4.2.4, with the paragraph after
it, of B. Blackadar, *Operator Algebras* (2006). Both are proved here from Mathlib.
-/

@[expose] public section

open Set
open scoped CStarAlgebra NNReal Topology

universe u

namespace Papers.LiminaryCharacterization20261113.Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- For [a star subalgebra B of A](hyp:B), [heredity means that every positive element
of A dominated by a positive element of B also belongs to B](goal). -/
def IsHereditarySubalgebra (B : NonUnitalStarSubalgebra ℂ A) : Prop :=
  ∀ ⦃x y : A⦄, Positive x → Positive y →
    (CStarAlgebra.spectralOrder A).le y x → x ∈ B → y ∈ B

private lemma positive_sq_le_nnnorm {A : Type*} [NonUnitalCStarAlgebra A] {y : A}
    (hy : Positive y) :
    (CStarAlgebra.spectralOrder A).le (y * y) (‖y‖₊ • y) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  have hA := CStarAlgebra.spectralOrderedRing A
  have hy0 : 0 ≤ y := hy
  calc
    y * y = cfcₙ (fun t : ℝ≥0 ↦ t * t) y := by
      rw [cfcₙ_mul (fun t : ℝ≥0 ↦ t) (fun t : ℝ≥0 ↦ t) y
        (by fun_prop) rfl (by fun_prop) rfl,
        cfcₙ_id' ℝ≥0 y]
    _ ≤ cfcₙ (fun t : ℝ≥0 ↦ ‖y‖₊ * t) y := by
      apply cfcₙ_mono (R := ℝ≥0) (a := y)
      intro t ht
      have htNorm : t ≤ ‖y‖₊ := CStarAlgebra.le_nnnorm_of_mem_quasispectrum ht
      exact mul_le_mul_of_nonneg_right htNorm (show 0 ≤ t from bot_le)
    _ = ‖y‖₊ • y := by
      rw [cfcₙ_const_mul_id (‖y‖₊) y]

private lemma unitization_corner_residual_bound {A : Type*} [NonUnitalCStarAlgebra A]
    {x y e : A} (hx : Positive x) (hy : Positive y)
    (hxy : (CStarAlgebra.spectralOrder A).le y x) (he : Positive e)
    (he_norm : ‖e‖ ≤ 1) :
    ‖(1 - (e : A⁺¹)) * (y : A⁺¹) * (1 - e)‖ ≤ ‖x - e * x‖ := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  have hA := CStarAlgebra.spectralOrderedRing A
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have he0 : 0 ≤ e := he
  have hxU : 0 ≤ (x : A⁺¹) := Unitization.inr_nonneg_iff.mpr hx0
  have hyU : 0 ≤ (y : A⁺¹) := Unitization.inr_nonneg_iff.mpr hy0
  have heU : 0 ≤ (e : A⁺¹) := Unitization.inr_nonneg_iff.mpr he0
  have hxSA : IsSelfAdjoint x := hx0.isSelfAdjoint
  have hySA : IsSelfAdjoint y := hy0.isSelfAdjoint
  have heSA : IsSelfAdjoint e := he0.isSelfAdjoint
  have heU_le_one : (e : A⁺¹) ≤ 1 :=
    CStarAlgebra.norm_le_one_iff_of_nonneg _ heU |>.mp (by
      simpa only [Unitization.norm_inr] using he_norm)
  have hu0 : 0 ≤ (1 : A⁺¹) - e := sub_nonneg.mpr heU_le_one
  have huSA : IsSelfAdjoint ((1 : A⁺¹) - e) := hu0.isSelfAdjoint
  have hu_le_one : (1 : A⁺¹) - e ≤ 1 := by
    rw [sub_le_iff_le_add]
    simpa using heU
  have hu_norm : ‖(1 : A⁺¹) - e‖ ≤ 1 :=
    CStarAlgebra.norm_le_one_iff_of_nonneg _ hu0 |>.mpr hu_le_one
  have hyxU : (y : A⁺¹) ≤ x :=
    (Unitization.inr_le_iff y x hySA hxSA).mpr hxy
  have hSandwichNorm :
      ‖((1 : A⁺¹) - e) * (y : A⁺¹) * ((1 : A⁺¹) - e)‖ ≤
        ‖((1 : A⁺¹) - e) * (x : A⁺¹) * ((1 : A⁺¹) - e)‖ := by
    apply CStarAlgebra.norm_le_norm_of_nonneg_of_le
    · simpa [huSA.star_eq] using star_left_conjugate_nonneg hyU ((1 : A⁺¹) - e)
    · simpa [huSA.star_eq] using
        star_left_conjugate_le_conjugate hyxU ((1 : A⁺¹) - e)
  have hEq :
      ((1 : A⁺¹) - e) * (x : A⁺¹) * ((1 : A⁺¹) - e) =
        ((x - e * x : A) : A⁺¹) * ((1 : A⁺¹) - e) := by
    rw [Unitization.inr_sub, Unitization.inr_mul]
    noncomm_ring
  calc
    ‖((1 : A⁺¹) - e) * (y : A⁺¹) * ((1 : A⁺¹) - e)‖ ≤
        ‖((1 : A⁺¹) - e) * (x : A⁺¹) * ((1 : A⁺¹) - e)‖ := hSandwichNorm
    _ = ‖((x - e * x : A) : A⁺¹) * ((1 : A⁺¹) - e)‖ := by rw [hEq]
    _ ≤ ‖((x - e * x : A) : A⁺¹)‖ * ‖(1 : A⁺¹) - e‖ := norm_mul_le _ _
    _ ≤ ‖x - e * x‖ := by
      rw [Unitization.norm_inr]
      exact (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)).trans_eq (mul_one _)

private lemma unitization_left_corner_norm_sq_bound {A : Type*} [NonUnitalCStarAlgebra A]
    {y e : A} (hy : Positive y) (he : Positive e) (he_norm : ‖e‖ ≤ 1)
    {δ : ℝ} (hres : ‖(1 - (e : A⁺¹)) * (y : A⁺¹) * (1 - e)‖ ≤ δ) :
    ‖(1 - (e : A⁺¹)) * (y : A⁺¹)‖ ^ 2 ≤ ‖y‖ * δ := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  have hA := CStarAlgebra.spectralOrderedRing A
  have hy0 : 0 ≤ y := hy
  have he0 : 0 ≤ e := he
  let u : A⁺¹ := 1 - (e : A⁺¹)
  let yu : A⁺¹ := y
  let a : A⁺¹ := u * yu
  have hu0 : 0 ≤ u := by
    dsimp [u]
    apply sub_nonneg.mpr
    have heU : 0 ≤ (e : A⁺¹) := Unitization.inr_nonneg_iff.mpr he0
    exact CStarAlgebra.norm_le_one_iff_of_nonneg _ heU |>.mp (by
      simpa only [Unitization.norm_inr] using he_norm)
  have huSA : IsSelfAdjoint u := hu0.isSelfAdjoint
  have hyU : 0 ≤ yu := Unitization.inr_nonneg_iff.mpr hy0
  have hyUSA : IsSelfAdjoint yu := hyU.isSelfAdjoint
  have hSqU : yu * yu ≤ ‖y‖₊ • yu := by
    have hSqA := positive_sq_le_nnnorm (A := A) hy
    have hSqA' : (CStarAlgebra.spectralOrder A).le (y * y) (‖y‖₊ • y) := hSqA
    have hSq' : ((y * y : A) : A⁺¹) ≤ ((‖y‖₊ • y : A) : A⁺¹) :=
      (Unitization.inr_le_iff (y * y) (‖y‖₊ • y)).mpr hSqA'
    simpa only [Unitization.inr_mul, Unitization.inr_smul] using hSq'
  have hConj : u * yu * yu * u ≤ u * (‖y‖₊ • yu) * u := by
    simpa [huSA.star_eq, mul_assoc] using
      (star_left_conjugate_le_conjugate hSqU u)
  have hSqNonneg : 0 ≤ yu * yu := by
    simpa [hyUSA.star_eq] using star_mul_self_nonneg yu
  have hANonneg : 0 ≤ a * star a := by
    change 0 ≤ (u * yu) * star (u * yu)
    rw [star_mul, huSA.star_eq, hyUSA.star_eq]
    simpa [huSA.star_eq, mul_assoc] using star_left_conjugate_nonneg hSqNonneg u
  have hProd : a * star a = u * yu * yu * u := by
    change (u * yu) * star (u * yu) = _
    rw [star_mul, huSA.star_eq, hyUSA.star_eq]
    noncomm_ring
  have hNormSq : ‖a‖ ^ 2 = ‖a * star a‖ := by
    rw [pow_two]
    simpa only [star_star, norm_star] using
      (CStarRing.norm_star_mul_self (x := star a)).symm
  have hNormConj : ‖a * star a‖ ≤ ‖u * (‖y‖₊ • yu) * u‖ := by
    apply CStarAlgebra.norm_le_norm_of_nonneg_of_le hANonneg
    simpa [hProd] using hConj
  have hSmul : u * (‖y‖₊ • yu) * u = ‖y‖₊ • (u * yu * u) := by
    rw [NNReal.smul_def, NNReal.smul_def, mul_smul_comm, smul_mul_assoc]
  have hNormSmul : ‖‖y‖₊ • (u * yu * u)‖ = ‖y‖ * ‖u * yu * u‖ := by
    rw [NNReal.smul_def, norm_smul]
    rw [coe_nnnorm, Real.norm_of_nonneg (norm_nonneg y)]
  have hres' : ‖u * yu * u‖ ≤ δ := by
    simpa [u, yu] using hres
  calc
    ‖(1 - (e : A⁺¹)) * (y : A⁺¹)‖ ^ 2 = ‖a‖ ^ 2 := by rfl
    _ = ‖a * star a‖ := hNormSq
    _ ≤ ‖u * (‖y‖₊ • yu) * u‖ := hNormConj
    _ = ‖y‖ * ‖u * yu * u‖ := by rw [hSmul, hNormSmul]
    _ ≤ ‖y‖ * δ := mul_le_mul_of_nonneg_left hres' (norm_nonneg _)

private lemma unitization_corner_approximation_bound {A : Type*} [NonUnitalCStarAlgebra A]
    {y e : A} (hy : Positive y) (he : Positive e) (he_norm : ‖e‖ ≤ 1)
    {δ : ℝ} (hres : ‖(1 - (e : A⁺¹)) * (y : A⁺¹) * (1 - e)‖ ≤ δ) :
    ‖(y : A⁺¹) - (e : A⁺¹) * y * e‖ ≤ 2 * Real.sqrt (‖y‖ * δ) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  have hA := CStarAlgebra.spectralOrderedRing A
  have hy0 : 0 ≤ y := hy
  have he0 : 0 ≤ e := he
  let u : A⁺¹ := 1 - (e : A⁺¹)
  let yu : A⁺¹ := y
  let eu : A⁺¹ := e
  have hu0 : 0 ≤ u := by
    dsimp [u]
    apply sub_nonneg.mpr
    have heU : 0 ≤ (e : A⁺¹) := Unitization.inr_nonneg_iff.mpr he0
    exact CStarAlgebra.norm_le_one_iff_of_nonneg _ heU |>.mp (by
      simpa only [Unitization.norm_inr] using he_norm)
  have huSA : IsSelfAdjoint u := hu0.isSelfAdjoint
  have hyU : 0 ≤ yu := Unitization.inr_nonneg_iff.mpr hy0
  have hyUSA : IsSelfAdjoint yu := hyU.isSelfAdjoint
  have heU_norm : ‖eu‖ ≤ 1 := by
    simpa [eu, Unitization.norm_inr] using he_norm
  have hleftSq : ‖u * yu‖ ^ 2 ≤ ‖y‖ * δ :=
    unitization_left_corner_norm_sq_bound hy he he_norm (by simpa [u, yu] using hres)
  have hleft : ‖u * yu‖ ≤ Real.sqrt (‖y‖ * δ) := by
    exact Real.le_sqrt_of_sq_le hleftSq
  have herror : yu - eu * yu * eu = u * yu + eu * yu * u := by
    dsimp [u, eu, yu]
    noncomm_ring
  have hsecond : ‖eu * yu * u‖ ≤ ‖u * yu‖ := by
    calc
      ‖eu * yu * u‖ = ‖eu * (yu * u)‖ := by rw [mul_assoc]
      _ ≤ ‖eu‖ * ‖yu * u‖ := norm_mul_le _ _
      _ ≤ 1 * ‖yu * u‖ := mul_le_mul_of_nonneg_right heU_norm (norm_nonneg _)
      _ = ‖yu * u‖ := one_mul _
      _ = ‖u * yu‖ := by
        rw [← norm_star (yu * u), star_mul, hyUSA.star_eq, huSA.star_eq]
  calc
    ‖yu - eu * yu * eu‖ = ‖u * yu + eu * yu * u‖ := by rw [herror]
    _ ≤ ‖u * yu‖ + ‖eu * yu * u‖ := norm_add_le _ _
    _ ≤ ‖u * yu‖ + ‖u * yu‖ := add_le_add le_rfl hsecond
    _ = 2 * ‖u * yu‖ := by ring
    _ ≤ 2 * Real.sqrt (‖y‖ * δ) :=
      mul_le_mul_of_nonneg_left hleft (by norm_num)

/-- If [B is closed](hyp:hB_closed) and [every product b z c belongs to B whenever
b and c belong to B and z belongs to A](hyp:hcorner), then [B contains every positive
element of A dominated by a positive element of B](goal). -/
lemma closed_corner_implies_positive_hereditary {A : Type*} [NonUnitalCStarAlgebra A]
    (B : NonUnitalStarSubalgebra ℂ A) (hB_closed : IsClosed (B : Set A))
    (hcorner : ∀ ⦃b c z : A⦄, b ∈ B → c ∈ B → b * z * c ∈ B) :
    IsHereditarySubalgebra B := by
  letI : IsClosed (B : Set A) := hB_closed
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  have hA := CStarAlgebra.spectralOrderedRing A
  intro x y hx hy hxy hxB
  have hApprox : Filter.Tendsto (fun m : ℕ ↦ rankCutoffElement x m * x)
      Filter.atTop (𝓝 x) :=
    rankCutoffElement_mul_tendsto hx
  have hResidual : Filter.Tendsto (fun m : ℕ ↦ ‖x - rankCutoffElement x m * x‖)
      Filter.atTop (𝓝 0) := by
    have h := (tendsto_iff_norm_sub_tendsto_zero).mp hApprox
    simpa only [norm_sub_rev] using h
  have hProduct : Filter.Tendsto
      (fun m : ℕ ↦ ‖y‖ * ‖x - rankCutoffElement x m * x‖) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hResidual)
  have hSqrt : Filter.Tendsto
      (fun m : ℕ ↦ Real.sqrt (‖y‖ * ‖x - rankCutoffElement x m * x‖)) Filter.atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hProduct
    change Filter.Tendsto
      (fun m : ℕ ↦ Real.sqrt (‖y‖ * ‖x - rankCutoffElement x m * x‖))
      Filter.atTop (𝓝 (Real.sqrt 0)) at h
    simpa only [Real.sqrt_zero] using h
  have hMajor : Filter.Tendsto
      (fun m : ℕ ↦ 2 * Real.sqrt (‖y‖ * ‖x - rankCutoffElement x m * x‖))
      Filter.atTop (𝓝 0) := by
    have htwo : Filter.Tendsto (fun _ : ℕ ↦ (2 : ℝ)) Filter.atTop (𝓝 2) :=
      tendsto_const_nhds
    simpa only [mul_zero] using htwo.mul hSqrt
  have hconverges : Filter.Tendsto
      (fun m : ℕ ↦ rankCutoffElement x m * y * rankCutoffElement x m)
        Filter.atTop (𝓝 y) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).mpr
    apply squeeze_zero (fun m ↦ norm_nonneg _)
      (fun m ↦ ?_) hMajor
    have he : Positive (rankCutoffElement (A := A) x m) := rankCutoffElement_positive x m
    have hnorm : ‖rankCutoffElement (A := A) x m‖ ≤ 1 :=
      rankCutoffElement_norm_le_one x m
    have hres :
        ‖((1 : A⁺¹) - (rankCutoffElement (A := A) x m : A⁺¹)) * y *
          ((1 : A⁺¹) - (rankCutoffElement (A := A) x m : A⁺¹))‖ ≤
          ‖x - rankCutoffElement (A := A) x m * x‖ :=
      unitization_corner_residual_bound (A := A) (x := x) (y := y)
        (e := rankCutoffElement (A := A) x m) hx hy hxy he hnorm
    have hbound := unitization_corner_approximation_bound (A := A) (y := y)
      (e := rankCutoffElement (A := A) x m) hy he hnorm
      (δ := ‖x - rankCutoffElement (A := A) x m * x‖) hres
    have hboundA :
        ‖y - rankCutoffElement (A := A) x m * y * rankCutoffElement (A := A) x m‖ ≤
          2 * Real.sqrt (‖y‖ * ‖x - rankCutoffElement (A := A) x m * x‖) := by
      simpa only [← Unitization.inr_sub, ← Unitization.inr_mul, Unitization.norm_inr]
        using hbound
    simpa only [norm_sub_rev] using hboundA
  have hmem (m : ℕ) : rankCutoffElement x m * y * rankCutoffElement x m ∈ B := by
    have he : rankCutoffElement x m ∈ B := by
      have hx0 : 0 ≤ x := hx
      change cfcₙ (rankCutoff ⟨m + 1, Nat.succ_pos m⟩) x ∈ B
      rw [cfcₙ_nnreal_eq_real (rankCutoff ⟨m + 1, Nat.succ_pos m⟩) x hx0]
      exact cfcₙ_mem (fun s : ℝ ↦ (rankCutoff ⟨m + 1, Nat.succ_pos m⟩ s.toNNReal : ℝ)) hxB
    exact hcorner he he
  exact hB_closed.mem_of_tendsto hconverges (Filter.Eventually.of_forall hmem)

/-- If [a is self-adjoint](hyp:ha), then [the closed hereditary algebra generated by a is the
norm closure of the set of products a c a](goal). -/
lemma hereditaryAlgebra_coe_eq_closure_sandwiches_corner
    {A : Type*} [NonUnitalCStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    (hereditaryAlgebra a : Set A) = closure (Set.range fun c : A ↦ a * c * a) := by
  let S : NonUnitalStarSubalgebra ℂ A :=
    { carrier := Set.range fun c : A ↦ a * c * a
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
        exact ⟨c + d, by noncomm_ring⟩
      mul_mem' := by
        rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
        exact ⟨c * a * a * d, by noncomm_ring⟩
      smul_mem' := by
        rintro r _ ⟨c, rfl⟩
        exact ⟨r • c, by simp only [mul_smul_comm, smul_mul_assoc]⟩
      star_mem' := by
        rintro _ ⟨c, rfl⟩
        exact ⟨star c, by simp only [star_mul, ha.star_eq, mul_assoc]⟩ }
  have heq : NonUnitalStarAlgebra.adjoin ℂ (Set.range fun c : A ↦ a * c * a) = S :=
    le_antisymm (NonUnitalStarAlgebra.adjoin_le (fun _ hx ↦ hx))
      (NonUnitalStarAlgebra.subset_adjoin ℂ _)
  change closure (↑(NonUnitalStarAlgebra.adjoin ℂ (Set.range fun c : A ↦ a * c * a)) :
    Set A) = _
  rw [heq]
  rfl
/-- If [a is positive](hyp:ha), then [multiplying any two elements b and c of the
hereditary algebra generated by a with any ambient element x between them gives another
element of that hereditary algebra](goal). -/
lemma hereditaryAlgebra_corner {A : Type*} [NonUnitalCStarAlgebra A]
    {a : A} (ha : Positive a) (b c : hereditaryAlgebra a) (x : A) :
    (b : A) * x * (c : A) ∈ hereditaryAlgebra a := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  have hA := CStarAlgebra.spectralOrderedRing A
  have hself : IsSelfAdjoint a := (show 0 ≤ a from ha).isSelfAdjoint
  have hset : (hereditaryAlgebra a : Set A) =
      closure (Set.range fun s : A ↦ a * s * a) :=
    hereditaryAlgebra_coe_eq_closure_sandwiches_corner hself
  have hb : (b : A) ∈ closure (Set.range fun s : A ↦ a * s * a) := by
    rw [← hset]
    exact b.property
  have hc : (c : A) ∈ closure (Set.range fun s : A ↦ a * s * a) := by
    rw [← hset]
    exact c.property
  change (b : A) * x * (c : A) ∈ (hereditaryAlgebra a : Set A)
  rw [hset]
  have hcore (r : A) : ∀ d ∈ closure (Set.range fun s : A ↦ a * s * a),
      (a * r * a) * x * d ∈ closure (Set.range fun s : A ↦ a * s * a) := by
    intro d hd
    have hclosed : IsClosed (closure (Set.range fun s : A ↦ a * s * a)) := isClosed_closure
    have hp : IsClosed {d : A | (a * r * a) * x * d ∈
        closure (Set.range fun s : A ↦ a * s * a)} :=
      hclosed.preimage (continuous_const.mul continuous_id)
    apply (closure_minimal (s := Set.range fun s : A ↦ a * s * a) ?_ hp) hd
    rintro _ ⟨s, rfl⟩
    change (a * r * a) * x * (a * s * a) ∈ closure (Set.range fun q : A ↦ a * q * a)
    have hsand : a * (r * a * x * a * s) * a ∈ hereditaryAlgebra a := by
      apply NonUnitalStarSubalgebra.le_topologicalClosure
      exact NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨r * a * x * a * s, rfl⟩
    change (a * (r * a * x * a * s) * a) ∈ (hereditaryAlgebra a : Set A) at hsand
    rw [hset] at hsand
    simpa only [mul_assoc] using hsand
  have hclosed : IsClosed (closure (Set.range fun s : A ↦ a * s * a)) := isClosed_closure
  have hp : IsClosed {b : A | b * x * (c : A) ∈
      closure (Set.range fun s : A ↦ a * s * a)} :=
    hclosed.preimage ((continuous_id.mul continuous_const).mul continuous_const)
  have hresult : (b : A) * x * (c : A) ∈ closure (Set.range fun s : A ↦ a * s * a) := by
    apply (closure_minimal (s := Set.range fun s : A ↦ a * s * a) ?_ hp) hb
    rintro _ ⟨r, rfl⟩
    exact hcore r (c : A) hc
  exact hresult

/-- If [a is positive](hyp:ha), then [the closed hereditary algebra generated by a is a
hereditary subalgebra](goal). -/
theorem hereditaryAlgebra_isHereditary {a : A} (ha : Positive a) :
    IsHereditarySubalgebra (hereditaryAlgebra a) :=
  closed_corner_implies_positive_hereditary (hereditaryAlgebra a)
    (NonUnitalStarSubalgebra.isClosed_topologicalClosure _)
    (fun b c z hb hc ↦ hereditaryAlgebra_corner ha ⟨b, hb⟩ ⟨c, hc⟩ z)

/-- If [a is positive](hyp:ha), then [a belongs to the closed hereditary algebra it
generates](goal). -/
theorem self_mem_hereditaryAlgebra {a : A} (ha : Positive a) : a ∈ hereditaryAlgebra a := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have hA := CStarAlgebra.spectralOrderedRing A
  have ha0 : 0 ≤ a := ha
  have hclosed : IsClosed (hereditaryAlgebra a : Set A) :=
    NonUnitalStarSubalgebra.isClosed_topologicalClosure _
  have hlim : Filter.Tendsto (fun e : A ↦ a * e * a) (CStarAlgebra.approximateUnit A)
      (𝓝 (a * a)) :=
    ((CStarAlgebra.increasingApproximateUnit A).tendsto_mul_left a).mul_const a
  have hsq : a * a ∈ hereditaryAlgebra a :=
    hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun x ↦
      NonUnitalStarSubalgebra.le_topologicalClosure _
        (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨x, rfl⟩))
  have hsq0 : 0 ≤ a * a := by
    simpa only [ha0.isSelfAdjoint.star_eq] using star_mul_self_nonneg a
  have hroot : cfcₙ Real.sqrt (a * a) = a := by
    rw [← CFC.sqrt_eq_real_sqrt (a * a) hsq0, CFC.sqrt_mul_self a ha0]
  have hmem := cfcₙ_mem Real.sqrt hsq
  rwa [hroot] at hmem

end Papers.LiminaryCharacterization20261113.Helpers

namespace Papers.LiminaryCharacterization20261113

open Helpers

/-- Every [separable C*-algebra A](hyp:hSep) has [a positive element h for which h A h is
dense](goal). If (a n) is dense in A, a convergent sum of positive multiples of the elements
(a n)* (a n) is such an element: each summand lies below h, hence in the hereditary algebra of h,
and these elements approximate every positive element of A. This is Blackadar, *Operator Algebras*,
II.4.2.4 and the paragraph after it. -/
-- @node: blackadar_separable_dense_sandwich_exists
theorem blackadar_separable_dense_sandwich_exists {A : Type u} [NonUnitalCStarAlgebra A]
    (hSep : Separability A) :
    ∃ h : A, Positive h ∧
      closure (Set.range fun x : A ↦ h * x * h) = Set.univ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have hA := CStarAlgebra.spectralOrderedRing A
  have hS : TopologicalSpace.SeparableSpace A := hSep
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq A
  let b : ℕ → A := fun n ↦ star (a n) * a n
  have hb (n : ℕ) : 0 ≤ b n := star_mul_self_nonneg _
  let r : ℕ → ℝ := fun n ↦ (1 / 2) ^ n * (1 + ‖b n‖)⁻¹
  have hr (n : ℕ) : 0 < r n := by positivity
  have hrb (n : ℕ) : ‖r n • b n‖ ≤ (1 / 2 : ℝ) ^ n := by
    have h1 : (0 : ℝ) < 1 + ‖b n‖ := by positivity
    rw [norm_smul, Real.norm_of_nonneg (hr n).le, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_iff₀ h1]
    linarith
  have hsum : Summable fun n ↦ r n • b n :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hrb
  have hpos (n : ℕ) : 0 ≤ r n • b n := smul_nonneg (hr n).le (hb n)
  let h : A := ∑' n, r n • b n
  have hh : Positive h := tsum_nonneg hpos
  have hbmem (n : ℕ) : b n ∈ hereditaryAlgebra h := by
    have h1 : r n • b n ∈ hereditaryAlgebra h :=
      hereditaryAlgebra_isHereditary hh (x := h) (y := r n • b n) hh (hpos n)
        (hsum.le_tsum n fun j _ ↦ hpos j) (self_mem_hereditaryAlgebra hh)
    have h2 := SMulMemClass.smul_mem (((r n)⁻¹ : ℝ) : ℂ) h1
    rwa [Complex.coe_smul, inv_smul_smul₀ (hr n).ne'] at h2
  have hposmem (p : A) (hp : 0 ≤ p) : p ∈ hereditaryAlgebra h := by
    have hcl : IsClosed {x : A | star x * x ∈ hereditaryAlgebra h} :=
      (NonUnitalStarSubalgebra.isClosed_topologicalClosure _).preimage (by fun_prop)
    have hq : CFC.sqrt p ∈ {x : A | star x * x ∈ hereditaryAlgebra h} :=
      hcl.closure_subset_iff.2 (by rintro _ ⟨n, rfl⟩; exact hbmem n) (ha (CFC.sqrt p))
    have hs : star (CFC.sqrt p) = CFC.sqrt p := (CFC.sqrt_nonneg p).isSelfAdjoint.star_eq
    change star (CFC.sqrt p) * CFC.sqrt p ∈ hereditaryAlgebra h at hq
    rwa [hs, CFC.sqrt_mul_sqrt_self p hp] at hq
  refine ⟨h, hh, ?_⟩
  rw [← hereditaryAlgebra_coe_eq_closure_sandwiches_corner (show 0 ≤ h from hh).isSelfAdjoint]
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hx : x ∈ Submodule.span ℂ {p : A | 0 ≤ p} := by
    rw [CStarAlgebra.span_nonneg]
    trivial
  exact (Submodule.span_le (p := (hereditaryAlgebra h).toSubmodule)).2 hposmem hx

end Papers.LiminaryCharacterization20261113
