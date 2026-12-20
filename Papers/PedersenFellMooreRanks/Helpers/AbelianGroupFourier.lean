module
public import Papers.PedersenFellMooreRanks.Helpers.HaarOAIAlgebra
public import Papers.PedersenFellMooreRanks.Helpers.CStarPowerBounds
public import Papers.PedersenFellMooreRanks.Helpers.External.OAI.Pontryagin.UnitizationSpectrum
public import Papers.PedersenFellMooreRanks.Helpers.External.OAI.Pontryagin.FourierDense
public import Papers.PedersenFellMooreRanks.Helpers.GroupAlgebras
public import Papers.PedersenFellMooreRanks.Helpers.IntegratedOperatorContinuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-! # Canonical Fourier identification for the actual full abelian group C*-algebra

The proved OAI spectrum bounds convolution power roots. The C*-identity bounds every
integrated operator by the Fourier sup norm; one-dimensional character representations
give the converse. Extending the Fourier map to the actual universal null completion is
therefore isometric, and the proved dense Cc Fourier range makes it surjective.

OAI uses the conjugate-character convention. The integrated form of the positive character
χ therefore evaluates the Fourier function at χ inverse, explicitly in the final lemma.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace ZeroAtInfty CStarAlgebra BoundedContinuousFunction
namespace Papers.PedersenFellMooreRanks
universe u v
variable (B : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
local notation "μ" => (Measure.haar (G := B))
open OAI.Topology.Pontryagin.Algebra.MeasureTheory
section GenericBound
variable {A : Type v} [NormedRing A] [NormedSpace ℂ A] [StarRing A]
  [CStarRing A] [NormedStarGroup A] [CompleteSpace A]
  [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]

omit [NormedStarGroup A] [CompleteSpace A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ A A] [StarModule ℂ A] in
/-- Given [a complex-linear, multiplicative, involution-preserving map from the integrable
convolution algebra into a C*-algebra](hyp:ρ) that [does not increase norms](hyp:hρ),
[the norm of the image of an integrable function f is at most the supremum norm of its
Fourier transform](goal), for [any such function f](hyp:f) on
the locally compact Hausdorff abelian group B. -/
lemma oai_starHom_norm_le_fourier (ρ : L1G μ →⋆ₙₐ[ℂ] A)
    (hρ : ∀ f, ‖ρ f‖ ≤ ‖f‖) (f : L1G μ) : ‖ρ f‖ ≤ ‖L1G.fourierC0 μ f‖ := by
  let C : ℝ := ‖L1G.fourierC0 μ f‖
  let d : L1G μ := star f * f
  let u (n : ℕ) : ℝ := ‖L1G.npow μ d n‖
  have hC : 0 ≤ C := norm_nonneg _
  have hnpow (a : L1G μ) (n : ℕ) :
      ρ (L1G.npow μ a n) = (ρ a) ^ (n + 1) := by
    induction n with
    | zero => simp only [L1G.npow_zero, Nat.zero_add, pow_one]
    | succ n ih =>
      rw [L1G.npow_succ, map_mul, ih]
      exact (pow_succ' _ _).symm
  have hd : ρ d = star (ρ f) * ρ f := (map_mul ρ _ _).trans (by rw [map_star])
  have hdom (n : ℕ) : ‖(star (ρ f) * ρ f) ^ (n + 1)‖ ≤ u n := by
    rw [← hd, ← hnpow]
    exact hρ _
  have hfourier (χ : PontryaginDual B) : ‖L1G.fourier μ d χ‖ ≤ C * C := by
    change ‖L1G.fourier μ (star f * f) χ‖ ≤ C * C
    rw [L1G.fourier_mul, L1G.fourier_star, norm_mul, Complex.norm_conj]
    have hb : ‖L1G.fourier μ f χ‖ ≤ C := by
      change ‖(L1G.fourierC0 μ f) χ‖ ≤ ‖L1G.fourierC0 μ f‖
      exact ((L1G.fourierC0 μ f).toBCF.norm_coe_le_norm χ).trans_eq
        ZeroAtInftyContinuousMap.norm_toBCF_eq_norm
    exact mul_self_le_mul_self (norm_nonneg _) hb
  exact norm_le_of_star_mul_self_dominated_power_roots (ρ f) u C hC hdom
    (fun ε hε ↦ L1G.exists_norm_npow_rpow_le μ d (mul_nonneg hC hC) hfourier hε)


end GenericBound

/-- For [a locally compact Hausdorff abelian group B](hyp:B),
[Haar integrable group-algebra data](hyp:L1), and
[a strongly continuous unitary representation π](hyp:π), the
[integrated involution-preserving algebra map](goal) sends an integrable function in the
convolution algebra to its integrated operator in π. -/
noncomputable def oaiIntegratedStarHom (L1 : HaarL1GroupAlgebraData B)
    (π : StronglyContinuousUnitaryRepresentation.{u, v} B) :
    L1G μ →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) :=
  (HaarUniversal.integratedStarHom B L1 π).comp
    (haarOAIAlgebraEquiv B L1).symm.toNonUnitalStarAlgHom

/-- For a locally compact Hausdorff abelian group B,
[Haar integrable group-algebra data](hyp:L1),
[a strongly continuous unitary representation π](hyp:π), and
[an integrable function f](hyp:f), [the operator norm of the integrated action of f in π is
at most the supremum norm of the Fourier transform of f](goal). -/
lemma integratedL1_norm_le_fourier (L1 : HaarL1GroupAlgebraData B)
    (π : StronglyContinuousUnitaryRepresentation.{u, v} B) (f : HaarL1 B) :
    ‖integratedL1FormFor B L1 π f‖ ≤ ‖L1G.fourierC0 μ (L1G.ofLp μ f)‖ := by
  exact oai_starHom_norm_le_fourier B (oaiIntegratedStarHom B L1 π)
    (fun a ↦ by
      change ‖integratedL1FormFor B L1 π (L1G.toLp μ a)‖ ≤ ‖a‖
      exact_mod_cast (Classical.choice (blackadar_integrated_l1_form_exists B L1 π)).norm_le
        (L1G.toLp μ a)) (L1G.ofLp μ f)

/-- For a locally compact Hausdorff abelian group B,
[Haar integrable group-algebra data](hyp:L1), and [an integrable function f](hyp:f),
[the universal group C*-seminorm of f is at most the supremum norm of its Fourier
transform](goal). -/
lemma haarUniversal_seminorm_le_fourier (L1 : HaarL1GroupAlgebraData B) (f : HaarL1 B) :
    HaarUniversal.seminorm B L1 f ≤ ‖L1G.fourierC0 μ (L1G.ofLp μ f)‖ :=
  HaarUniversal.seminorm_le B L1 (norm_nonneg _) (fun π ↦ integratedL1_norm_le_fourier B L1 π f)

/-- For [a locally compact Hausdorff abelian group B](hyp:B) and
[a continuous unit-circle-valued character χ of B](hyp:χ), the
[associated one-dimensional strongly continuous unitary representation](goal) acts on the
complex numbers by multiplication by χ at each group element. -/
noncomputable def pontryaginUnitary (χ : PontryaginDual B) :
    StronglyContinuousUnitaryRepresentation.{u, 0} B where
  H := ℂ
  op b := (χ b : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  map_one := by simp
  map_mul b c := by simp [smul_smul, mul_comm]
  isUnitary b := by
    have hleft : star (χ b : ℂ) * (χ b : ℂ) = 1 := by
      change (starRingEnd ℂ) (χ b : ℂ) * (χ b : ℂ) = 1
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    constructor
    · rw [star_smul, star_one]
      apply ContinuousLinearMap.ext
      intro z
      change star (χ b : ℂ) * ((χ b : ℂ) * z) = z
      rw [← mul_assoc, hleft, one_mul]
    · rw [star_smul, star_one]
      apply ContinuousLinearMap.ext
      intro z
      change (χ b : ℂ) * (star (χ b : ℂ) * z) = z
      rw [← mul_assoc, mul_comm (χ b : ℂ), hleft, one_mul]
  stronglyContinuous ξ := by
    change Continuous (fun b ↦ (χ b : ℂ) • ξ)
    exact (continuous_subtype_val.comp χ.continuous).smul continuous_const

omit [T2Space B] in
/-- For a locally compact abelian topological group B with its Borel measurable
structure, [an integrable function f](hyp:f), and
[a continuous unit-circle-valued character χ](hyp:χ),
[the Fourier transform of f at the inverse character equals the Haar integral of f times
χ](goal). -/
lemma fourier_inv_eq_positive_integral (f : HaarL1 B) (χ : PontryaginDual B) :
    L1G.fourier μ (L1G.ofLp μ f) χ⁻¹ = ∫ b, f b * (χ b : ℂ) ∂μ := by
  rw [L1G.fourier_def]
  apply integral_congr_ae
  filter_upwards [] with b
  change f b * (starRingEnd ℂ) (((χ b)⁻¹ : Circle) : ℂ) = f b * (χ b : ℂ)
  rw [Circle.coe_inv_eq_conj, Complex.conj_conj]

/-- For a locally compact Hausdorff abelian group B,
[Haar integrable group-algebra data](hyp:L1), [an integrable function f](hyp:f), and
[a continuous unit-circle-valued character χ](hyp:χ),
[the integrated operator for the one-dimensional representation defined by χ sends the
complex number one to the Fourier transform of f at the inverse of χ](goal). -/
lemma pontryaginUnitary_integrated_one (L1 : HaarL1GroupAlgebraData B)
    (f : HaarL1 B) (χ : PontryaginDual B) :
    (integratedL1FormFor B L1 (pontryaginUnitary B χ) f : ℂ →L[ℂ] ℂ) (1 : ℂ) =
      L1G.fourier μ (L1G.ofLp μ f) χ⁻¹ := by
  let hf : HaarL1Representative B f := ⟨f, Filter.EventuallyEq.rfl, Lp.aestronglyMeasurable f⟩
  have h := (Classical.choice (blackadar_integrated_l1_form_exists B L1
    (pontryaginUnitary B χ))).coefficient_formula f hf (1 : ℂ) (1 : ℂ)
  let T : ℂ →L[ℂ] ℂ := integratedL1FormFor B L1 (pontryaginUnitary B χ) f
  change ⟪(1 : ℂ), T (1 : ℂ)⟫_ℂ = ∫ g, f g * ⟪(1 : ℂ), (χ g : ℂ) • (1 : ℂ)⟫_ℂ ∂μ at h
  simp only [RCLike.inner_apply, map_one, smul_eq_mul, mul_one] at h
  rw [fourier_inv_eq_positive_integral]
  exact h

/-- For a locally compact Hausdorff abelian group B,
[Haar integrable group-algebra data](hyp:L1), and [an integrable function f](hyp:f),
[the universal group C*-seminorm of f equals the supremum norm of its Fourier
transform](goal). -/
lemma haarUniversal_seminorm_eq_fourier (L1 : HaarL1GroupAlgebraData B) (f : HaarL1 B) :
    HaarUniversal.seminorm B L1 f = ‖L1G.fourierC0 μ (L1G.ofLp μ f)‖ := by
  apply le_antisymm (haarUniversal_seminorm_le_fourier B L1 f)
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le (apply_nonneg _ _)).mpr
  intro χ
  let T : ℂ →L[ℂ] ℂ := integratedL1FormFor B L1 (pontryaginUnitary B χ⁻¹) f
  have hval : T (1 : ℂ) = L1G.fourier μ (L1G.ofLp μ f) χ := by
    exact (pontryaginUnitary_integrated_one B L1 f χ⁻¹).trans (by rw [inv_inv])
  calc
    _ = ‖T (1 : ℂ)‖ := congrArg (norm : ℂ → ℝ) hval.symm
    _ ≤ ‖T‖ := by simpa only [norm_one, mul_one] using T.le_opNorm (1 : ℂ)
    _ ≤ HaarUniversal.seminorm B L1 f :=
      HaarUniversal.operator_le_anyUniverse B L1 (pontryaginUnitary B χ⁻¹) f


/-- For [a locally compact Hausdorff abelian group B](hyp:B) and
[Haar integrable group-algebra data](hyp:L1), the [completed Fourier map](goal) is the
complex-linear, multiplicative, involution-preserving extension of the Fourier transform
from the universal group C*-completion to the continuous complex functions vanishing at
infinity on the character group. -/
noncomputable def haarFourierMap (L1 : HaarL1GroupAlgebraData B) :
    CanonicalCStarCompletion.Carrier (HaarUniversal.data B L1) →⋆ₙₐ[ℂ] C₀(PontryaginDual B, ℂ) :=
  CanonicalCStarCompletion.lift (HaarUniversal.data B L1)
    ((L1G.fourierHom μ).comp (haarOAIAlgebraEquiv B L1).toNonUnitalStarAlgHom)
    (fun f ↦ (haarUniversal_seminorm_eq_fourier B L1 f).ge)

/-- For a locally compact Hausdorff abelian group B,
[Haar integrable group-algebra data](hyp:L1), and [an integrable convolution-algebra
element f](hyp:f), [the completed Fourier map applied to the canonical image of f equals
the Fourier transform of f](goal). -/
lemma haarFourierMap_of (L1 : HaarL1GroupAlgebraData B) (f : HaarUniversal.Algebra B L1) :
    haarFourierMap B L1 (CanonicalCStarCompletion.of (HaarUniversal.data B L1) f) =
      L1G.fourierC0 μ (L1G.ofLp μ f) :=
  CanonicalCStarCompletion.lift_of _ _ _ _

/-- For a locally compact Hausdorff abelian group B,
[Haar integrable group-algebra data](hyp:L1), and [an element a of the universal group
C*-completion](hyp:a), [the supremum norm of the completed Fourier image of a equals the
norm of a](goal). -/
lemma haarFourierMap_norm (L1 : HaarL1GroupAlgebraData B)
    (a : CanonicalCStarCompletion.Carrier (HaarUniversal.data B L1)) :
    ‖haarFourierMap B L1 a‖ = ‖a‖ := by
  have hcont : Continuous (haarFourierMap B L1) := map_continuous (haarFourierMap B L1)
  have h := (CanonicalCStarCompletion.denseRange_of (HaarUniversal.data B L1)).equalizer
    (continuous_norm.comp hcont) continuous_norm
    (funext (fun f ↦ by
      change ‖haarFourierMap B L1 (CanonicalCStarCompletion.of (HaarUniversal.data B L1) f)‖ =
        ‖CanonicalCStarCompletion.of (HaarUniversal.data B L1) f‖
      exact (congrArg norm (haarFourierMap_of B L1 f)).trans
        ((haarUniversal_seminorm_eq_fourier B L1 f).symm.trans
          (CanonicalCStarCompletion.norm_of (HaarUniversal.data B L1) f).symm)))
  exact congrFun h a

/-- For a locally compact Hausdorff abelian group B and
[Haar integrable group-algebra data](hyp:L1),
[the completed Fourier map preserves distances](goal). -/
lemma haarFourierMap_isometry (L1 : HaarL1GroupAlgebraData B) : Isometry (haarFourierMap B L1) :=
  AddMonoidHomClass.isometry_of_norm (haarFourierMap B L1) (haarFourierMap_norm B L1)

/-- For a locally compact Hausdorff abelian group B and
[Haar integrable group-algebra data](hyp:L1), [every continuous complex function vanishing
at infinity on the character group is the completed Fourier image of some element of the
universal group C*-completion](goal). -/
lemma haarFourierMap_surjective (L1 : HaarL1GroupAlgebraData B) :
    Function.Surjective (haarFourierMap B L1) := by
  have hdense : DenseRange (haarFourierMap B L1) := by
    apply (OAI.Topology.Pontryagin.FourierDense.PontryaginDual.dense_ccFourierSubalgebra μ).mono
    rintro f ⟨g, hgc, hgs, rfl⟩
    let f0 : HaarUniversal.Algebra B L1 := toLpCc μ g hgc hgs
    refine ⟨CanonicalCStarCompletion.of (HaarUniversal.data B L1) f0, (haarFourierMap_of B L1 f0).trans ?_⟩
    ext χ
    exact congrFun (L1G.fourier_ofLp_toLpCc μ g hgc hgs) χ
  have hclosed := (haarFourierMap_isometry B L1).isClosedEmbedding.isClosed_range
  intro f
  have hf : f ∈ Set.range (haarFourierMap B L1) := by
    rw [← hclosed.closure_eq, hdense.closure_range]
    exact Set.mem_univ f
  exact hf

/-- For [a locally compact Hausdorff abelian group B](hyp:B) and
[Haar integrable group-algebra data](hyp:L1), the [Fourier algebra equivalence](goal)
identifies the universal group C*-completion with the continuous complex functions vanishing
at infinity on the character group, preserving complex scalars, multiplication, and
involution. -/
noncomputable def haarFourierEquiv (L1 : HaarL1GroupAlgebraData B) :
    CanonicalCStarCompletion.Carrier (HaarUniversal.data B L1) ≃⋆ₐ[ℂ] C₀(PontryaginDual B, ℂ) :=
  StarAlgEquiv.ofBijective (haarFourierMap B L1)
    ⟨(haarFourierMap_isometry B L1).injective, haarFourierMap_surjective B L1⟩

/-- For a locally compact Hausdorff abelian group B,
[Haar integrable group-algebra data](hyp:L1),
[a strongly continuous unitary representation π](hyp:π), [a character χ](hyp:χ), and
[a vector ξ in its representation space](hyp:ξ), suppose [every group element acts on ξ
by multiplication by its χ value](hyp:hξ). Then, for [an integrable function f](hyp:f),
[the integrated action of f on ξ equals ξ multiplied by the Fourier transform of f at the
inverse of χ](goal). -/
lemma haarIntegratedL1_eigen (L1 : HaarL1GroupAlgebraData B)
    (π : StronglyContinuousUnitaryRepresentation.{u, v} B)
    (χ : PontryaginDual B) (ξ : π.H) (hξ : ∀ b, π.op b ξ = (χ b : ℂ) • ξ)
    (f : HaarL1 B) :
    integratedL1FormFor B L1 π f ξ = L1G.fourier μ (L1G.ofLp μ f) χ⁻¹ • ξ := by
  let hf : HaarL1Representative B f := ⟨f, Filter.EventuallyEq.rfl, Lp.aestronglyMeasurable f⟩
  apply ext_inner_left ℂ
  intro η
  have h := (Classical.choice (blackadar_integrated_l1_form_exists B L1 π)).coefficient_formula f hf ξ η
  change ⟪η, integratedL1FormFor B L1 π f ξ⟫_ℂ = _ at h
  calc
    _ = ∫ b, hf.toFun b * ⟪η, π.op b ξ⟫_ℂ ∂μ := h
    _ = ∫ b, (f b * (χ b : ℂ)) * ⟪η, ξ⟫_ℂ ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with b
      rw [hξ b, inner_smul_right]
      change f b * ((χ b : ℂ) * ⟪η, ξ⟫_ℂ) = _
      exact (mul_assoc _ _ _).symm
    _ = (∫ b, f b * (χ b : ℂ) ∂μ) * ⟪η, ξ⟫_ℂ := integral_mul_const _ _
    _ = ⟪η, L1G.fourier μ (L1G.ofLp μ f) χ⁻¹ • ξ⟫_ℂ := by
      rw [inner_smul_right, fourier_inv_eq_positive_integral]

omit [MeasurableSpace B] [BorelSpace B] in
/-- For [a locally compact Hausdorff abelian group B](hyp:B), the
[canonical Fourier algebra equivalence](goal) identifies its full group C*-algebra with
the continuous complex functions vanishing at infinity on its character group by
[choosing the Borel measurable structure](step:1),
[using its compatibility with the topology](step:2), and
[applying the Haar Fourier equivalence to the canonical integrable group algebra](step:3). -/
noncomputable def abelianGroupFourierEquiv : GroupAlgebra B ≃⋆ₐ[ℂ] C₀(PontryaginDual B, ℂ) :=
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  haarFourierEquiv B (haarL1GroupAlgebra B)

omit [MeasurableSpace B] [BorelSpace B] in
/-- For a locally compact Hausdorff abelian group B,
[a strongly continuous unitary representation π](hyp:π), [a character χ](hyp:χ), and
[a vector ξ in its representation space](hyp:ξ), suppose [every group element acts on ξ
by multiplication by its χ value](hyp:hξ). Then, for [an element a of the full group
C*-algebra](hyp:a), [the integrated representation sends a acting on ξ to ξ multiplied by
the Fourier image of a evaluated at the inverse of χ](goal). -/
lemma abelianGroupFourier_integrated_eigen
    (π : GroupUnitaryRepresentation B) (χ : PontryaginDual B) (ξ : π.H)
    (hξ : ∀ b, π.op b ξ = (χ b : ℂ) • ξ) (a : GroupAlgebra B) :
    (groupIntegratedRepresentation B π).ρ a ξ = (abelianGroupFourierEquiv B a) χ⁻¹ • ξ := by
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  let L1 := haarL1GroupAlgebra B
  let p := HaarUniversal.data B L1
  let Φ : CanonicalCStarCompletion.Carrier p →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) := integratedForm B π
  have hΦ (f : HaarUniversal.Algebra B L1) :
      Φ (CanonicalCStarCompletion.of p f) = integratedL1FormFor B L1 π f :=
    integratedForm_agrees B π f
  have hev : Continuous (fun f : C₀(PontryaginDual B, ℂ) ↦ f χ⁻¹) :=
    (continuous_eval_const (F := PontryaginDual B →ᵇ ℂ) χ⁻¹).comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  have hc : Continuous (fun a : CanonicalCStarCompletion.Carrier p ↦ (haarFourierMap B L1 a) χ⁻¹) :=
    hev.comp (map_continuous (haarFourierMap B L1))
  have h := (CanonicalCStarCompletion.denseRange_of p).equalizer
    ((ContinuousLinearMap.apply ℂ π.H ξ).continuous.comp (map_continuous Φ))
    (hc.smul continuous_const) (funext (fun f ↦ by
      change Φ (CanonicalCStarCompletion.of p f) ξ =
        (haarFourierMap B L1 (CanonicalCStarCompletion.of p f)) χ⁻¹ • ξ
      calc
        _ = integratedL1FormFor B L1 π f ξ := congrArg (fun T : π.H →L[ℂ] π.H ↦ T ξ) (hΦ f)
        _ = L1G.fourier μ (L1G.ofLp μ f) χ⁻¹ • ξ := haarIntegratedL1_eigen B L1 π χ ξ hξ f
        _ = _ := congrArg (fun q : C₀(PontryaginDual B, ℂ) ↦ q χ⁻¹ • ξ)
          (haarFourierMap_of B L1 f).symm))
  exact congrFun h a

end Papers.PedersenFellMooreRanks
