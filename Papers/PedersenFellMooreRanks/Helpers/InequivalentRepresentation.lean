module
public import Papers.PedersenFellMooreRanks.Helpers.AlgebraWeights
public import Papers.PedersenFellMooreRanks.Helpers.CStarSurjectiveDual
public import Papers.PedersenFellMooreRanks.Helpers.IrreducibleDilation
public import Papers.PedersenFellMooreRanks.Helpers.NonUnitalCStarQuotients
public import Papers.PedersenFellMooreRanks.Helpers.PrimitiveKernelTopology
public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumCountability
public import Toolkit.Foundations.Operator.KadisonTransitivity
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PrimitiveSpectrumBaire

/-!
# Algebras whose irreducible representations are determined by their kernels

A separable C*-algebra whose irreducible representations are determined up to unitary equivalence
by their kernels is of type I (Glimm; Blackadar, *Operator Algebras* (2006), IV.1.5.7).

Let ρ be a faithful irreducible representation of a separable C*-algebra A whose image does not
contain the compact operators. Then no nonzero operator ρ(d) has rank one, and Kadison's
transitivity theorem gives a self-adjoint element c = dad* and a vector η with ⟨η, ρ(c)η⟩ = 0 and
ρ(c)η ≠ 0. The positive and the negative part of c are therefore both nonzero, and we get two
nonzero multiples of d that are orthogonal. Let x₀, x₁, ... be a dense sequence of vectors. Choosing
at step n one of two orthogonal elements, we find nested positive elements of norm one with cutoffs
e₀, e₁, ... such that ‖ρ(eₙ₊₁)xₙ‖² ≤ ‖xₙ‖²/2. A pure state equal to one at all the elements eₙ*eₙ is
not a vector state of ρ. The elements can be chosen in prescribed ideals, so that the
representation of the pure state is faithful as well.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open Set Topology
open scoped InnerProductSpace CStarAlgebra
open Toolkit.Foundations.Operator (IsIrreducibleAction)

section Operators

variable {A : Type u} [NonUnitalCStarAlgebra A] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- [Two self-adjoint contractions](hyp:hS,hT,hS1,hT1) [with product zero](hyp:h) satisfy
[‖Sx‖² + ‖Tx‖² ≤ ‖x‖² for every vector x](goal). -/
lemma norm_sq_add_norm_sq_le {S T : H →L[ℂ] H} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hS1 : ‖S‖ ≤ 1) (hT1 : ‖T‖ ≤ 1) (h : S * T = 0) (x : H) :
    ‖S x‖ ^ 2 + ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hS2 (y z : H) : ⟪S y, z⟫_ℂ = ⟪y, S z⟫_ℂ := hS.isSymmetric y z
  have hT2 (y z : H) : ⟪T y, z⟫_ℂ = ⟪y, T z⟫_ℂ := hT.isSymmetric y z
  let s := ‖S x‖ ^ 2 + ‖T x‖ ^ 2
  let z := S (S x) + T (T x)
  have h1 : (⟪x, z⟫_ℂ).re = s := by
    have h2 : ⟪x, z⟫_ℂ = ⟪S x, S x⟫_ℂ + ⟪T x, T x⟫_ℂ := by
      rw [hS2, hT2, inner_add_right]
    rw [h2, Complex.add_re]
    exact congrArg₂ _ (inner_self_eq_norm_sq (𝕜 := ℂ) _) (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  have h2 : ‖z‖ ^ 2 ≤ s := by
    have h3 : ⟪S (S x), T (T x)⟫_ℂ = 0 := by
      rw [hS2, ← mul_apply_eq_comp S T, h, zero_apply, inner_zero_right]
    have h4 : ‖z‖ ^ 2 = ‖S (S x)‖ ^ 2 + ‖T (T x)‖ ^ 2 := by
      have := norm_add_sq (𝕜 := ℂ) (S (S x)) (T (T x))
      rw [h3] at this
      simpa using this
    rw [h4]
    refine add_le_add ?_ ?_
    · gcongr
      exact (S.le_of_opNorm_le hS1 _).trans (one_mul _).le
    · gcongr
      exact (T.le_of_opNorm_le hT1 _).trans (one_mul _).le
  have h3 : s ≤ ‖x‖ * ‖z‖ := by
    rw [← h1]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  change s ≤ ‖x‖ ^ 2
  have h4 : 0 ≤ s := by positivity
  by_contra hcon
  push Not at hcon
  have h5 : s ^ 2 ≤ ‖x‖ ^ 2 * s := by
    calc
      s ^ 2 ≤ (‖x‖ * ‖z‖) ^ 2 := by gcongr
      _ = ‖x‖ ^ 2 * ‖z‖ ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 * s := by gcongr
  nlinarith [sq_nonneg ‖x‖]

/-- [If the vector functional of η vanishes at a positive element p](hyp:hp,h) of a C*-algebra, then
[the operator of p annihilates η](goal). -/
lemma apply_eq_zero_of_inner_eq_zero {p x : A} (hp : p = star x * x) {η : H}
    (h : ⟪η, ρ p η⟫_ℂ = 0) : ρ p η = 0 := by
  have h1 : ⟪η, ρ p η⟫_ℂ = ⟪ρ x η, ρ x η⟫_ℂ := by
    rw [hp, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [h1, inner_self_eq_zero] at h
  rw [hp, map_mul, mul_apply_eq_comp, h, map_zero]

/-- Let ρ be [an irreducible representation](hyp:hρ), and let d be an element such that [ρ(d) is not
zero](hyp:hd) and [does not vanish on the orthogonal complement of any vector](hyp:hrank). Then
[some multiples d₁ and d₂ of d are not zero and satisfy d₁*d₂ = 0](goal). -/
theorem exists_orthogonal_multiples (hρ : IsIrreducibleAction ρ) {d : A} (hd : ρ d ≠ 0)
    (hrank : ∀ y : H, ∃ w, ⟪y, w⟫_ℂ = 0 ∧ ρ d w ≠ 0) :
    ∃ d₁ d₂ : A, d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ (∃ c, d₁ = d * c) ∧ (∃ c, d₂ = d * c) ∧ star d₁ * d₂ = 0 := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  obtain ⟨η₀, hη₀⟩ : ∃ η₀, star (ρ d) η₀ ≠ 0 := by
    by_contra! hcon
    exact hd (star_eq_zero.mp (ContinuousLinearMap.ext hcon))
  let η : H := ((‖star (ρ d) η₀‖ : ℂ)⁻¹) • η₀
  let y : H := star (ρ d) η
  have hy : ‖y‖ = 1 := by
    simp only [y, η, map_smul]
    exact norm_smul_inv_norm hη₀
  obtain ⟨w, hw, hdw⟩ := hrank y
  obtain ⟨a, ha, hay⟩ := hρ.exists_isSelfAdjoint_apply_eq hy (w := w) (by rw [hw, Complex.zero_im])
  let c : A := d * a * star d
  have hc : IsSelfAdjoint c := IsSelfAdjoint.conjugate ha d
  have hcη : ρ c η = ρ d w := by
    simp only [c, map_mul, map_star, mul_apply_eq_comp]
    exact congrArg (ρ d) hay
  have hinner : ⟪η, ρ c η⟫_ℂ = 0 := by
    rw [hcη, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    exact hw
  have hsub : c⁺ - c⁻ = c := CFC.posPart_sub_negPart c hc
  have hpos : c⁺ ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (CFC.negPart_nonneg c)
    have h1 : c = -c⁻ := by rw [← zero_sub, ← h0, hsub]
    have h2 : ρ c⁻ η = 0 := apply_eq_zero_of_inner_eq_zero hx (by
      have h3 := hinner
      rw [h1, map_neg, neg_apply, inner_neg_right, neg_eq_zero] at h3
      exact h3)
    exact hdw (by rw [← hcη, h1, map_neg, neg_apply, h2, neg_zero])
  have hneg : c⁻ ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (CFC.posPart_nonneg c)
    have h1 : c = c⁺ := by rw [← sub_zero c⁺, ← h0, hsub]
    have h2 : ρ c⁺ η = 0 := apply_eq_zero_of_inner_eq_zero hx (by rw [← h1]; exact hinner)
    exact hdw (by rw [← hcη, h1, h2])
  have hps : star c⁺ = c⁺ := (CFC.posPart_nonneg c).isSelfAdjoint.star_eq
  have hns : star c⁻ = c⁻ := (CFC.negPart_nonneg c).isSelfAdjoint.star_eq
  have h1 : c * c⁺ = c⁺ * c⁺ := by
    have h3 : (c⁺ - c⁻) * c⁺ = c⁺ * c⁺ := by rw [sub_mul, CFC.negPart_mul_posPart, sub_zero]
    rwa [hsub] at h3
  have h2 : c * c⁻ = -(c⁻ * c⁻) := by
    have h3 : (c⁺ - c⁻) * c⁻ = -(c⁻ * c⁻) := by rw [sub_mul, CFC.posPart_mul_negPart, zero_sub]
    rwa [hsub] at h3
  refine ⟨c * c⁺, c * c⁻, ?_, ?_, ⟨a * star d * c⁺, by simp only [c, mul_assoc]⟩,
    ⟨a * star d * c⁻, by simp only [c, mul_assoc]⟩, ?_⟩
  · rw [h1]
    nth_rewrite 1 [← hps]
    exact fun h ↦ hpos (CStarRing.star_mul_self_eq_zero_iff _ |>.mp h)
  · rw [h2]
    nth_rewrite 1 [← hns]
    exact fun h ↦ hneg (CStarRing.star_mul_self_eq_zero_iff _ |>.mp (neg_eq_zero.mp h))
  · rw [h1, h2, star_mul, hps, mul_neg, mul_assoc, ← mul_assoc c⁺ c⁻, CFC.posPart_mul_negPart,
      zero_mul, mul_zero, neg_zero]

/-- [If the image of a faithful irreducible representation ρ](hyp:hρ,hinj) [contains a nonzero
operator that vanishes on the orthogonal complement of a vector y](hyp:hb,hby), then [it contains
all compact operators](goal). -/
theorem exists_apply_eq_of_isCompactOperator (hρ : IsIrreducibleAction ρ)
    (hinj : Function.Injective ρ) {b : A} (hb : ρ b ≠ 0) {y : H}
    (hby : ∀ w, ⟪y, w⟫_ℂ = 0 → ρ b w = 0) {T : H →L[ℂ] H} (hT : IsCompactOperator T) :
    ∃ a, ρ a = T := by
  have hby' (x : H) : ρ b x = (⟪y, x⟫_ℂ / ⟪y, y⟫_ℂ) • ρ b y := by
    by_cases hy : y = 0
    · rw [hby x (by simp [hy]), hy, map_zero, smul_zero]
    · have h1 := hby (x - (⟪y, x⟫_ℂ / ⟪y, y⟫_ℂ) • y) (by
        rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero.mpr hy),
          sub_self])
      rwa [map_sub, map_smul, sub_eq_zero] at h1
  have hz : ρ b y ≠ 0 := fun h ↦ hb (ContinuousLinearMap.ext fun x ↦ by
    rw [hby', h, smul_zero, zero_apply])
  have hy : y ≠ 0 := by
    rintro rfl
    exact hz (map_zero _)
  let R : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) := NonUnitalStarAlgHom.range ρ
  have hR : IsClosed (R : Set (H →L[ℂ] H)) := by
    have h1 : (R : Set (H →L[ℂ] H)) = range ρ := rfl
    rw [h1]
    exact (NonUnitalStarAlgHom.isometry ρ hinj).isClosedEmbedding.isClosed_range
  refine Toolkit.Foundations.Operator.isCompactOperator_mem_of_rankOne_mem R hR (fun p q ↦ ?_) T hT
  obtain ⟨a₁, ha₁⟩ := hρ.exists_apply_eq hz p
  obtain ⟨a₂, ha₂⟩ := hρ.exists_apply_eq hy (⟪y, y⟫_ℂ • q)
  refine ⟨a₁ * b * star a₂, ContinuousLinearMap.ext fun x ↦ ?_⟩
  change ρ (a₁ * b * star a₂) x = _
  rw [InnerProductSpace.rankOne_apply, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    hby', map_smul, ha₁, map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ha₂, inner_smul_left, inner_self_conj,
    mul_div_cancel_left₀ _ (inner_self_ne_zero.mpr hy)]

end Operators

section Construction

open Toolkit.Tricks.Analysis.Normed hiding PrimitiveSpectrum

/-- The primitive ideal space, defined in the Toolkit as a space of two-sided ideals. -/
local notation "Prim" => Toolkit.Tricks.Analysis.Normed.PrimitiveSpectrum

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- [An irreducible representation](hyp:π) [is irreducible in the sense of the
Toolkit](goal). -/
lemma isIrreducibleAction (π : IrreducibleHilbertRepresentation.{u, v} A) :
    IsIrreducibleAction π.1.ρ :=
  ⟨π.toLiminary.exists_nonzero_action, fun V hV hinv ↦ π.2.2 V hV hinv⟩

/-- Let ρ be [a faithful irreducible representation](hyp:ρ,hinj) of [a separable
C*-algebra](hyp:hA). If [no nonzero element is represented by an operator that vanishes on the
orthogonal complement of a vector](hyp:hrank), then [some faithful irreducible representation is not
unitarily equivalent to ρ](goal). -/
theorem exists_faithful_not_unitaryEquivalent (hA : TopologicalSpace.SeparableSpace A)
    (ρ : IrreducibleHilbertRepresentation.{u, u} A) (hinj : ∀ a, ρ.1.ρ a = 0 → a = 0)
    (hrank : ∀ a, a ≠ 0 → ∀ y : ρ.1.H, ∃ w, ⟪y, w⟫_ℂ = 0 ∧ ρ.1.ρ a w ≠ 0) :
    ∃ σ : IrreducibleHilbertRepresentation.{u, u} A, (∀ a, σ.1.ρ a = 0 → a = 0) ∧
      ¬ ρ.1.UnitaryEquivalent σ.1 := by
  have hρ := isIrreducibleAction ρ
  have := ρ.2.1
  -- The zero ideal is a point of every nonempty open set of primitive ideals.
  let point (π : IrreducibleHilbertRepresentation.{u, u} A) : Prim A :=
    π.toLiminary.toolkitPrimitivePoint
  have hpoint (π : IrreducibleHilbertRepresentation.{u, u} A) (a : A) :
      a ∈ (point π).val ↔ π.1.ρ a = 0 :=
    Toolkit.Tricks.Analysis.Normed.HilbertRepresentation.mem_kernel_iff _ a
  have hp₀ {a : A} (ha : a ≠ 0) : a ∉ (point ρ).val := fun h ↦ ha (hinj a ((hpoint ρ a).mp h))
  have hgen {U : Set (Prim A)} (hU : IsOpen U) (hne : U.Nonempty) : point ρ ∈ U := by
    obtain ⟨I, hI⟩ := (isClosed_primitiveSpectrum_iff Uᶜ).mp hU.isClosed_compl
    by_contra hcon
    have h1 : point ρ ∈ primitiveHull I.val := hI ▸ hcon
    obtain ⟨q, hq⟩ := hne
    refine (hI ▸ (fun a ha ↦ ?_ : I.val ≤ q.val) : q ∈ Uᶜ) hq
    have h2 : a = 0 := hinj a ((hpoint ρ a).mp (h1 ha))
    rw [h2]
    exact q.val.zero_mem
  have : SecondCountableTopology (Prim A) := primitiveSpectrum_secondCountableTopology
  let B := TopologicalSpace.countableBasis (Prim A)
  have hB := TopologicalSpace.isBasis_countableBasis (Prim A)
  have hBne : B.Nonempty := by
    obtain ⟨V, hV, -⟩ := hB.exists_subset_of_mem_open (mem_univ (point ρ)) isOpen_univ
    exact ⟨V, hV⟩
  obtain ⟨U, hUB⟩ := (TopologicalSpace.countable_countableBasis _).exists_eq_range hBne
  have hU (n : ℕ) : IsOpen (U n) := hB.isOpen (hUB ▸ mem_range_self n)
  have hU₀ (n : ℕ) : point ρ ∈ U n :=
    hgen (hU n) (TopologicalSpace.nonempty_of_mem_countableBasis (hUB ▸ mem_range_self n))
  -- A dense sequence of vectors.
  obtain ⟨v, hv⟩ := exists_ne (0 : ρ.1.H)
  have hsurj : Function.Surjective fun a ↦ ρ.1.ρ a v := fun w ↦ hρ.exists_apply_eq hv w
  have hsep : TopologicalSpace.SeparableSpace ρ.1.H :=
    hsurj.denseRange.separableSpace
      ((ContinuousLinearMap.apply ℂ ρ.1.H v).continuous.comp (map_continuous ρ.1.ρ))
  let x := TopologicalSpace.denseSeq ρ.1.H
  have hx : DenseRange x := TopologicalSpace.denseRange_denseSeq ρ.1.H
  choose cut core hcut hcut1 hcutb hcore hcoreb hfix using
    fun b : {b : A // ∃ y : A, ‖y‖ = 1 ∧ b = y * star y} ↦ exists_cutoff b.2
  -- One step of the construction.
  have hstep (n : ℕ) (b : {b : A // ∃ y : A, ‖y‖ = 1 ∧ b = y * star y}) :
      ∃ b' : {b : A // ∃ y : A, ‖y‖ = 1 ∧ b = y * star y}, (∃ w, b'.1 = core b * w) ∧
        (∀ q : Prim A, b'.1 ∉ q.val → q ∈ U n) ∧
        ‖ρ.1.ρ (cut b') (x n)‖ ^ 2 ≤ ‖x n‖ ^ 2 / 2 := by
    obtain ⟨d₁, d₂, hd₁, hd₂, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, horth⟩ :=
      exists_orthogonal_multiples hρ (fun h ↦ hcore b (hinj _ h)) (hrank _ (hcore b))
    obtain ⟨y₁, hy₁, ⟨z₁, hz₁⟩, hq₁⟩ := exists_localised_multiple (hU n) (hU₀ n) (hp₀ hd₁)
    obtain ⟨y₂, hy₂, ⟨z₂, hz₂⟩, hq₂⟩ := exists_localised_multiple (hU n) (hU₀ n) (hp₀ hd₂)
    let b₁ : {b : A // ∃ y : A, ‖y‖ = 1 ∧ b = y * star y} := ⟨y₁ * star y₁, y₁, hy₁, rfl⟩
    let b₂ : {b : A // ∃ y : A, ‖y‖ = 1 ∧ b = y * star y} := ⟨y₂ * star y₂, y₂, hy₂, rfl⟩
    have h1 : cut b₁ * cut b₂ = 0 := by
      obtain ⟨e₁, he₁⟩ := hcutb b₁
      obtain ⟨e₂, he₂⟩ := hcutb b₂
      have h2 : star y₁ * y₂ = 0 := by
        rw [hz₁, hz₂, star_mul, mul_assoc, ← mul_assoc (star d₁), horth, zero_mul, mul_zero]
      rw [← (hcut b₁).star_eq, he₁, he₂]
      change star (y₁ * star y₁ * e₁) * (y₂ * star y₂ * e₂) = 0
      calc
        _ = star e₁ * y₁ * (star y₁ * y₂) * (star y₂ * e₂) := by
          simp only [star_mul, star_star, mul_assoc]
        _ = 0 := by rw [h2, mul_zero, zero_mul]
    have h2 := norm_sq_add_norm_sq_le ((hcut b₁).map ρ.1.ρ) ((hcut b₂).map ρ.1.ρ)
      ((NonUnitalStarAlgHom.norm_apply_le ρ.1.ρ _).trans (hcut1 _))
      ((NonUnitalStarAlgHom.norm_apply_le ρ.1.ρ _).trans (hcut1 _))
      (by rw [← map_mul, h1, map_zero]) (x n)
    rcases le_total (‖ρ.1.ρ (cut b₁) (x n)‖ ^ 2) (‖x n‖ ^ 2 / 2) with h3 | h3
    · refine ⟨b₁, ⟨c₁ * (z₁ * star y₁), ?_⟩, hq₁, h3⟩
      change y₁ * star y₁ = _
      rw [← mul_assoc, ← hc₁, ← mul_assoc, ← hz₁]
    · refine ⟨b₂, ⟨c₂ * (z₂ * star y₂), ?_⟩, hq₂, by linarith⟩
      change y₂ * star y₂ = _
      rw [← mul_assoc, ← hc₂, ← mul_assoc, ← hz₂]
  obtain ⟨b₀⟩ : Nonempty {b : A // ∃ y : A, ‖y‖ = 1 ∧ b = y * star y} := by
    obtain ⟨a, ha⟩ := hρ.1
    obtain ⟨y, hy, -, -⟩ := exists_localised_multiple isOpen_univ (mem_univ (point ρ)) (d := a)
      fun h ↦ ha ((hpoint ρ a).mp h)
    exact ⟨⟨y * star y, y, hy, rfl⟩⟩
  choose next hnext hnextU hnextx using hstep
  let b : ℕ → {b : A // ∃ y : A, ‖y‖ = 1 ∧ b = y * star y} :=
    fun n ↦ Nat.rec b₀ (fun n b ↦ next n b) n
  obtain ⟨f, hpure, hf⟩ := exists_isPureState_of_nested (fun n ↦ (b n).1) (fun n ↦ cut (b n))
    (fun n ↦ (b n).2) (fun n ↦ hcut _) (fun n ↦ hcut1 _)
    (fun n ↦ by
      obtain ⟨w, hw⟩ := hnext n (b n)
      change cut (b n) * (next n (b n)).1 = (next n (b n)).1
      rw [hw, ← mul_assoc, hfix])
    (fun n ↦ by
      obtain ⟨w, hw⟩ := hnext n (b n)
      obtain ⟨c, hc⟩ := hcoreb (b n)
      exact ⟨c * w, by
        change (next n (b n)).1 = _
        rw [hw, hc, mul_assoc]⟩)
  obtain ⟨σ, ξ, hξ, hσ⟩ := exists_irreducible_of_pureState hpure
  have hone (n : ℕ) : ‖σ.1.ρ (cut (b n)) ξ‖ = 1 := by
    have h1 := hσ (star (cut (b n)) * cut (b n))
    rw [hf n, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖σ.1.ρ (cut (b n)) ξ‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow, Complex.ofReal_one]
      exact h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  refine ⟨σ, fun a ha ↦ ?_, ?_⟩
  · -- The kernel belongs to all the open sets U n.
    by_contra hne
    have h1 : point ρ ∈ {p : Prim A | 0 < primitiveQuotientNorm p a} :=
      (primitiveQuotientNorm_pos_iff _ a).mpr (hp₀ hne)
    obtain ⟨V, hV, -, hVa⟩ := hB.exists_subset_of_mem_open h1 (isOpen_primitiveQuotientNorm_gt a 0)
    obtain ⟨n, rfl⟩ : V ∈ range U := hUB ▸ hV
    have h2 : (b (n + 1)).1 ∉ (point σ).val := fun hmem ↦ by
      obtain ⟨c, hc⟩ := hcutb (b (n + 1))
      have h3 := hone (n + 1)
      rw [show cut (b (n + 1)) = (b (n + 1)).1 * c from hc, map_mul, mul_apply_eq_comp,
        (hpoint σ _).mp hmem, zero_apply, norm_zero] at h3
      exact zero_ne_one h3
    exact (primitiveQuotientNorm_pos_iff _ a).mp (hVa (hnextU n (b n) _ h2)) ((hpoint σ a).mpr ha)
  · rintro ⟨V, hV⟩
    let ζ := V.symm ξ
    have hζ : ‖ζ‖ ≤ 1 := (V.symm.norm_map ξ).le.trans hξ
    have h1 (n : ℕ) : ‖ρ.1.ρ (cut (b n)) ζ‖ = 1 := by
      rw [← V.norm_map, hV, V.apply_symm_apply, hone]
    obtain ⟨n, hn⟩ := hx.exists_dist_lt ζ (show (0 : ℝ) < 1 / 10 by norm_num)
    rw [dist_eq_norm] at hn
    have h2 : ‖ρ.1.ρ (cut (b (n + 1))) (x n)‖ ^ 2 ≤ ‖x n‖ ^ 2 / 2 := hnextx n (b n)
    have h3 : ‖ρ.1.ρ (cut (b (n + 1))) (ζ - x n)‖ ≤ ‖ζ - x n‖ :=
      ((ρ.1.ρ _).le_of_opNorm_le
        ((NonUnitalStarAlgHom.norm_apply_le ρ.1.ρ _).trans (hcut1 _)) _).trans (one_mul _).le
    have h4 : 9 / 10 ≤ ‖ρ.1.ρ (cut (b (n + 1))) (x n)‖ := by
      have h5 := norm_sub_norm_le (ρ.1.ρ (cut (b (n + 1))) ζ) (ρ.1.ρ (cut (b (n + 1))) (x n))
      have h6 := h1 (n + 1)
      rw [← map_sub] at h5
      linarith
    have h5 : ‖x n‖ ≤ 11 / 10 := by
      have h6 := norm_sub_norm_le (x n) ζ
      rw [norm_sub_rev] at h6
      linarith
    nlinarith [norm_nonneg (x n)]

/-- [A separable C*-algebra](hyp:hA) [whose irreducible representations are determined up to unitary
equivalence by their kernels](hyp:h) [is of type I](goal). -/
theorem isTypeIAlgebra_of_primitiveKernel_injective (hA : TopologicalSpace.SeparableSpace A)
    (h : Function.Injective (primitiveKernel A)) : IsTypeIAlgebra A := by
  intro π T hT
  -- Pass to the quotient by the kernel of π.
  let I : ClosedStarIdeal A := (primitiveKernel A (Quotient.mk _ π)).1
  have hI (a : A) : I.quotientMap a = 0 ↔ π.1.ρ a = 0 := by
    have h1 := Set.ext_iff.mp (I.quotientMap_ker) a
    have h2 := Set.ext_iff.mp (PrimitiveSpectrumBridge.kernel_carrier A (Quotient.mk _ π)) a
    exact h1.trans h2
  let P := I.quotientMap
  have hP : Function.Surjective P := I.quotientMap_surjective
  obtain ⟨τ, V₀, hV⟩ := surjectiveFactor_irreducible P hP π fun a ↦ (hI a).mp
  let V : τ.1.H ≃ₗᵢ[ℂ] π.1.H := V₀
  have hV' (a : A) (x : τ.1.H) : V (τ.1.ρ (P a) x) = π.1.ρ a (V x) := hV a x
  have hsep : TopologicalSpace.SeparableSpace I.CStarQuotient :=
    hP.denseRange.separableSpace (map_continuous P)
  have hτ (q : I.CStarQuotient) (hq : τ.1.ρ q = 0) : q = 0 := by
    obtain ⟨a, rfl⟩ := hP q
    refine (hI a).mpr (ContinuousLinearMap.ext fun x ↦ ?_)
    have h1 := hV' a (V.symm x)
    rw [hq, V.apply_symm_apply] at h1
    rw [← h1, zero_apply, map_zero, zero_apply]
  let V₁ : τ.1.H →L[ℂ] π.1.H := V.toContinuousLinearEquiv
  let V₂ : π.1.H →L[ℂ] τ.1.H := V.symm.toContinuousLinearEquiv
  let S : τ.1.H →L[ℂ] τ.1.H := V₂ ∘L T ∘L V₁
  have hS : IsCompactOperator S := (hT.comp_clm V₁).clm_comp V₂
  obtain ⟨q, hq⟩ : ∃ q, τ.1.ρ q = S := by
    by_contra hcon
    obtain ⟨σ, hσ, hστ⟩ := exists_faithful_not_unitaryEquivalent hsep τ hτ fun b hb y ↦ by
      by_contra! hy
      exact hcon (exists_apply_eq_of_isCompactOperator (isIrreducibleAction τ)
        ((injective_iff_map_eq_zero τ.1.ρ).mpr hτ) (fun h0 ↦ hb (hτ b h0)) hy hS)
    refine hστ (Quotient.exact (surjectiveDualPullback_injective P hP
      (a₁ := Quotient.mk _ τ) (a₂ := Quotient.mk _ σ) (h ?_)))
    refine Subtype.ext (PrimitiveSpectrumBridge.closedStarIdeal_ext A ?_)
    rw [PrimitiveSpectrumBridge.kernel_carrier, PrimitiveSpectrumBridge.kernel_carrier]
    ext a
    change τ.1.ρ (P a) = 0 ↔ σ.1.ρ (P a) = 0
    exact ⟨fun h1 ↦ by rw [hτ _ h1, map_zero], fun h1 ↦ by rw [hσ _ h1, map_zero]⟩
  obtain ⟨a, rfl⟩ := hP q
  refine ⟨a, ContinuousLinearMap.ext fun x ↦ ?_⟩
  have h1 := hV' a (V.symm x)
  rw [hq, V.apply_symm_apply] at h1
  rw [← h1]
  change V (V.symm (T (V (V.symm x)))) = T x
  rw [V.apply_symm_apply, V.apply_symm_apply]

end Construction

end Papers.PedersenFellMooreRanks
