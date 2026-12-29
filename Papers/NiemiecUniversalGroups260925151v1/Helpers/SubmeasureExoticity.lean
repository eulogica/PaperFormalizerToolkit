module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.SubmeasureGroupFacts
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.SubmodularMeasures
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Unitarization
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Submeasure groups of pathological submeasures are strongly exotic. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology InnerProductSpace

section Steps

variable {B : Type u} [BooleanAlgebra B] {N : ℕ}

/-- A step function [is supported in an event](goal) if the event holds at every point at which the
function is nonzero. -/
def SupportedIn (s : booleanSteps B N) (b : B) : Prop := ∀ χ, s.val χ ≠ 0 → χ b = true

/-- [A step function is supported in an event](goal) exactly when its support event is contained
in it. -/
lemma supportedIn_iff {s : booleanSteps B N} {b : B} :
    SupportedIn s b ↔ booleanStepSupport N s ≤ b := by
  constructor
  · exact fun h ↦ booleanPoint_le fun χ hχ ↦ h χ ((booleanStepSupport_spec N s χ).mpr hχ)
  · intro h χ hχ
    have h1 := OrderHomClass.mono χ h
    rw [(booleanStepSupport_spec N s χ).mp hχ] at h1
    exact top_le_iff.mp h1

/-- [Every step function supported in a smaller event](hyp:hs,h) [is supported in a larger
event](goal). -/
lemma SupportedIn.mono {s : booleanSteps B N} {a b : B} (hs : SupportedIn s a) (h : a ≤ b) :
    SupportedIn s b := supportedIn_iff.mpr ((supportedIn_iff.mp hs).trans h)

/-- [The product of a step function with the indicator function of an event is a step
function](goal). -/
lemma restrictStep_mem (b : B) {f : BooleanPoint B → ZMod N} (hf : f ∈ booleanSteps B N) :
    (fun χ ↦ if χ b then f χ else 0) ∈ booleanSteps B N := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨a, c, rfl⟩ := hf
    refine AddSubgroup.subset_closure ⟨b ⊓ a, c, ?_⟩
    funext χ
    cases ha : χ a <;> cases hb : χ b <;> simp [ha, hb]
  | zero =>
    convert (booleanSteps B N).zero_mem using 1
    funext χ
    simp
  | add f g _ _ hf hg =>
    convert (booleanSteps B N).add_mem hf hg using 1
    funext χ
    cases hb : χ b <;> simp [hb]
  | neg f _ hf =>
    convert (booleanSteps B N).neg_mem hf using 1
    funext χ
    cases hb : χ b <;> simp [hb]

/-- The [restriction](goal) of [a step function](hyp:s) to [an event](hyp:b). -/
def restrictStep (b : B) (s : booleanSteps B N) : booleanSteps B N :=
  ⟨fun χ ↦ if χ b then s.val χ else 0, restrictStep_mem b s.property⟩

/-- [A step function is the sum of its restrictions to an event and to the complement](goal). -/
lemma restrictStep_add_compl (b : B) (s : booleanSteps B N) :
    restrictStep b s + restrictStep bᶜ s = s := by
  apply Subtype.ext
  funext χ
  change (if χ b then s.val χ else 0) + (if χ bᶜ then s.val χ else 0) = s.val χ
  cases hb : χ b <;> simp [map_compl', hb]

/-- [The restriction to an event is supported in it](goal). -/
lemma supportedIn_restrictStep (b : B) (s : booleanSteps B N) :
    SupportedIn (restrictStep b s) b := by
  intro χ hχ
  change (if χ b then s.val χ else 0) ≠ 0 at hχ
  by_contra hb
  simp [hb] at hχ

/-- If [a step function is supported in a union](hyp:hs), then [its restriction to the complement
of the first event is supported in the second event](goal). -/
lemma supportedIn_restrictStep_compl {a b : B} {s : booleanSteps B N}
    (hs : SupportedIn s (a ⊔ b)) : SupportedIn (restrictStep aᶜ s) b := by
  intro χ hχ
  change (if χ aᶜ then s.val χ else 0) ≠ 0 at hχ
  cases ha : χ a
  · have h1 : s.val χ ≠ 0 := by
      intro h0
      simp [h0] at hχ
    have h2 := hs χ h1
    simpa [map_sup, ha] using h2
  · simp [map_compl', ha] at hχ

end Steps

section Fixed

variable {B : Type u} [BooleanAlgebra B] {N : ℕ} {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- The [closed subspace of the vectors fixed](goal) by all step functions supported in
[an event](hyp:b). -/
def fixedSpace (π : booleanSteps B N → H →L[ℂ] H) (b : B) : Submodule ℂ H :=
  ⨅ (s : booleanSteps B N) (_ : SupportedIn s b), (π s - ContinuousLinearMap.id ℂ H).ker

variable {π : booleanSteps B N → H →L[ℂ] H}

/-- [A vector is in the fixed subspace](goal) exactly when it is fixed by all step functions
supported in the event. -/
lemma mem_fixedSpace {b : B} {x : H} :
    x ∈ fixedSpace π b ↔ ∀ s, SupportedIn s b → π s x = x := by
  simp [fixedSpace, sub_eq_zero]

/-- [The fixed subspaces are closed](goal). -/
lemma isClosed_fixedSpace (b : B) : IsClosed (fixedSpace π b : Set H) := by
  simp only [fixedSpace, Submodule.coe_iInf]
  exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ ContinuousLinearMap.isClosed_ker _

/-- [Fixed subspaces decrease with the event](goal). -/
lemma fixedSpace_anti {a b : B} (h : a ≤ b) : fixedSpace π b ≤ fixedSpace π a :=
  fun _ hx ↦ mem_fixedSpace.mpr fun s hs ↦ mem_fixedSpace.mp hx s (hs.mono h)

variable (hadd : ∀ s t x, π (s + t) x = π s (π t x)) (hiso : ∀ s x, ‖π s x‖ = ‖x‖)

include hadd in
/-- [The fixed subspace of a union is the intersection of the fixed subspaces](goal). -/
lemma fixedSpace_sup (a b : B) : fixedSpace π (a ⊔ b) = fixedSpace π a ⊓ fixedSpace π b := by
  refine le_antisymm (le_inf (fixedSpace_anti le_sup_left) (fixedSpace_anti le_sup_right)) ?_
  rintro x ⟨ha, hb⟩
  refine mem_fixedSpace.mpr fun s hs ↦ ?_
  rw [← restrictStep_add_compl a s, hadd,
    mem_fixedSpace.mp hb _ (supportedIn_restrictStep_compl hs),
    mem_fixedSpace.mp ha _ (supportedIn_restrictStep a s)]

include hadd in
/-- [The operators of the representation preserve the fixed subspaces](goal). -/
lemma map_mem_fixedSpace {b : B} (t : booleanSteps B N) {x : H} (hx : x ∈ fixedSpace π b) :
    π t x ∈ fixedSpace π b := by
  refine mem_fixedSpace.mpr fun s hs ↦ ?_
  rw [← hadd, add_comm, hadd, mem_fixedSpace.mp hx s hs]

variable [CompleteSpace H]

/-- [Fixed subspaces have orthogonal projections](goal). -/
instance (b : B) : (fixedSpace π b).HasOrthogonalProjection :=
  have : CompleteSpace (fixedSpace π b) := (isClosed_fixedSpace b).completeSpace_coe
  inferInstance

include hadd hiso in
/-- [The projections onto the fixed subspaces commute with the representation](goal). -/
lemma map_starProjection_fixedSpace (h0 : ∀ x, π 0 x = x) (b : B) (t : booleanSteps B N) (x : H) :
    (fixedSpace π b).starProjection (π t x) = π t ((fixedSpace π b).starProjection x) := by
  have hinner (s : booleanSteps B N) (x y : H) : ⟪π s x, π s y⟫_ℂ = ⟪x, y⟫_ℂ :=
    (LinearMap.norm_map_iff_inner_map_map (π s)).mp (hiso s) x y
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (map_mem_fixedSpace hadd t (Submodule.starProjection_apply_mem _ x)) fun w hw ↦ ?_
  have hw' : w = π t (π (-t) w) := by rw [← hadd, add_neg_cancel, h0]
  rw [hw', ← map_sub, hinner]
  exact Submodule.starProjection_inner_eq_zero x _ (map_mem_fixedSpace hadd _ hw)

include hadd hiso in
/-- [The projections onto the fixed subspaces multiply](goal) to the projection onto the fixed
subspace of the union. -/
lemma starProjection_fixedSpace_sup (h0 : ∀ x, π 0 x = x) (a b : B) (x : H) :
    (fixedSpace π a).starProjection ((fixedSpace π b).starProjection x) =
      (fixedSpace π (a ⊔ b)).starProjection x := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_).symm
  · rw [fixedSpace_sup hadd]
    refine ⟨Submodule.starProjection_apply_mem _ _, mem_fixedSpace.mpr fun s hs ↦ ?_⟩
    rw [← map_starProjection_fixedSpace hadd hiso h0,
      mem_fixedSpace.mp (Submodule.starProjection_apply_mem _ x) s hs]
  · rw [fixedSpace_sup hadd] at hw
    have h1 := Submodule.starProjection_inner_eq_zero (K := fixedSpace π b) x w hw.2
    have h2 := Submodule.starProjection_inner_eq_zero (K := fixedSpace π a)
      ((fixedSpace π b).starProjection x) w hw.1
    rw [← sub_add_sub_cancel x ((fixedSpace π b).starProjection x), inner_add_left, h1, h2,
      add_zero]

omit [CompleteSpace H] in
/-- [The norm of a vector splits along a projection](goal). -/
lemma norm_sq_starProjection (K : Submodule ℂ H) [K.HasOrthogonalProjection] (x : H) :
    ‖x - K.starProjection x‖ ^ 2 = ‖x‖ ^ 2 - ‖K.starProjection x‖ ^ 2 := by
  have h := K.norm_sq_eq_add_norm_sq_starProjection x
  have h1 : Kᗮ.starProjection x = x - K.starProjection x :=
    K.starProjection_orthogonal_val x
  rw [h1] at h
  linarith

include hadd hiso in
/-- [The squared distance of a vector to the fixed subspaces is a normalized submodular
function](goal). -/
theorem isSubmodular_fixedSpace (h0 : ∀ x, π 0 x = x) (x : H) :
    IsSubmodular fun b : B ↦ ‖x - (fixedSpace π b).starProjection x‖ ^ 2 := by
  have hle {a b : B} (h : a ≤ b) (y : H) : (fixedSpace π b).starProjection
      ((fixedSpace π a).starProjection y) = (fixedSpace π b).starProjection y := by
    rw [starProjection_fixedSpace_sup hadd hiso h0, sup_eq_left.mpr h]
  refine ⟨?_, fun a b h ↦ ?_, fun a b ↦ ?_⟩
  · have hx : x ∈ fixedSpace π (⊥ : B) := mem_fixedSpace.mpr fun s hs ↦ by
      have : s = 0 := by
        apply Subtype.ext
        funext χ
        by_contra h
        simpa using hs χ h
      rw [this, h0]
    rw [Submodule.starProjection_eq_self_iff.mpr hx, sub_self, norm_zero, zero_pow two_ne_zero]
  · rw [norm_sq_starProjection, norm_sq_starProjection, ← hle h x]
    have := (fixedSpace π b).norm_starProjection_apply_le ((fixedSpace π a).starProjection x)
    gcongr
  · simp only [norm_sq_starProjection]
    obtain ⟨y, hy⟩ : ∃ y, y = (fixedSpace π (a ⊓ b)).starProjection x := ⟨_, rfl⟩
    have ha : (fixedSpace π a).starProjection y = (fixedSpace π a).starProjection x := by
      rw [hy, hle inf_le_left]
    have hb : (fixedSpace π b).starProjection y = (fixedSpace π b).starProjection x := by
      rw [hy, hle inf_le_right]
    have h1 := norm_sq_starProjection (fixedSpace π b) y
    have h2 := norm_sq_starProjection (fixedSpace π b) ((fixedSpace π a).starProjection y)
    have h3 := (fixedSpace π a).norm_starProjection_apply_le
      (y - (fixedSpace π b).starProjection y)
    have h4 : (fixedSpace π a).starProjection ((fixedSpace π b).starProjection y) =
        (fixedSpace π b).starProjection ((fixedSpace π a).starProjection y) := by
      rw [starProjection_fixedSpace_sup hadd hiso h0, starProjection_fixedSpace_sup hadd hiso h0,
        sup_comm]
    rw [map_sub, h4] at h3
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [h1, h2, ha, hb, starProjection_fixedSpace_sup hadd hiso h0, sup_comm b a, hy] at h5
    linarith

include hadd in
/-- If [the operators of the step functions supported in an event move a vector by at most a
given amount](hyp:h), then [its distance to the fixed subspace is at most this amount](goal). The
point of least norm of the closed convex hull of the orbit is fixed. -/
theorem norm_sub_starProjection_fixedSpace_le (hiso : ∀ s x, ‖π s x‖ = ‖x‖) {b : B} {x : H}
    {ε : ℝ} (h : ∀ s, SupportedIn s b → ‖π s x - x‖ ≤ ε) :
    ‖x - (fixedSpace π b).starProjection x‖ ≤ ε := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let O : Set H := {y | ∃ s, SupportedIn s b ∧ π s x = y}
  let K : Set H := closure (convexHull ℝ O)
  have hzero : SupportedIn (0 : booleanSteps B N) b := fun χ hχ ↦ absurd rfl hχ
  have hK : K.Nonempty := ⟨π 0 x, subset_closure (subset_convexHull ℝ O ⟨0, hzero, rfl⟩)⟩
  have hKc : Convex ℝ K := (convex_convexHull ℝ O).closure
  obtain ⟨z, hz, hzmin⟩ := exists_norm_eq_iInf_of_complete_convex hK
    isClosed_closure.isComplete hKc (0 : H)
  have hinv (s : booleanSteps B N) (hs : SupportedIn s b) : π s z ∈ K := by
    have h1 : π s '' convexHull ℝ O ⊆ convexHull ℝ O := by
      change ((π s).restrictScalars ℝ : H →ₗ[ℝ] H) '' _ ⊆ _
      rw [LinearMap.image_convexHull]
      refine convexHull_mono ?_
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨s + t, fun χ hχ ↦ ?_, hadd s t x⟩
      by_cases h1 : s.val χ = 0
      · by_cases h2 : t.val χ = 0
        · exact absurd (show s.val χ + t.val χ = 0 by rw [h1, h2, add_zero]) hχ
        · exact ht χ h2
      · exact hs χ h1
    exact closure_mono h1 (image_closure_subset_closure_image (π s).continuous ⟨z, hz, rfl⟩)
  have hfix : z ∈ fixedSpace π b := by
    refine mem_fixedSpace.mpr fun s hs ↦ ?_
    have hmin : ‖(0 : H) - π s z‖ = ⨅ w : K, ‖(0 : H) - w‖ := by
      rw [← hzmin, zero_sub, zero_sub, norm_neg, norm_neg, hiso]
    have h1 := (norm_eq_iInf_iff_real_inner_le_zero hKc hz).mp hzmin _ (hinv s hs)
    have h2 := (norm_eq_iInf_iff_real_inner_le_zero hKc (hinv s hs)).mp hmin _ hz
    have h3 : ⟪π s z - z, π s z - z⟫_ℝ ≤ 0 := by
      have e : ⟪π s z - z, π s z - z⟫_ℝ =
          ⟪(0 : H) - z, π s z - z⟫_ℝ + ⟪(0 : H) - π s z, z - π s z⟫_ℝ := by
        rw [← neg_sub (π s z) z, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
        congr 1
        abel
      rw [e]
      exact add_nonpos h1 h2
    rw [real_inner_self_eq_norm_sq] at h3
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (le_antisymm h3 (by positivity))))
  have hball : K ⊆ Metric.closedBall x ε := by
    refine closure_minimal (convexHull_min ?_ (convex_closedBall x ε)) Metric.isClosed_closedBall
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_closedBall_iff_norm]
    exact h s hs
  have h1 : ‖z - x‖ ≤ ε := mem_closedBall_iff_norm.mp (hball hz)
  have h2 : ‖x - (fixedSpace π b).starProjection x‖ ≤ ‖x - z‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨z, hfix⟩ : fixedSpace π b)
  exact h2.trans (by rwa [norm_sub_rev])

/-- [An isometric representation](hyp:hadd,hiso,h0) of the group of step functions that is
[weakly continuous at zero](hyp:hcont) with respect to [a pathological submeasure](hyp:hφ)
[is trivial](goal). -/
theorem trivial_of_isometric {φ : BooleanSubmeasure B} (hφ : IsPathologicalSubmeasure φ)
    (hadd : ∀ s t x, π (s + t) x = π s (π t x)) (hiso : ∀ s x, ‖π s x‖ = ‖x‖)
    (h0 : ∀ x, π 0 x = x)
    (hcont : ∀ x : H, ∀ ε > 0, ∃ δ > (0 : ℝ), ∀ s, (φ.val (booleanStepSupport N s) : ℝ) < δ →
      ‖⟪x, π s x - x⟫_ℂ‖ ≤ ε) (s : booleanSteps B N) (x : H) : π s x = x := by
  have hzero := (isSubmodular_fixedSpace hadd hiso h0 x).top_eq_zero hφ fun ε hε ↦ by
    obtain ⟨δ, hδ, h⟩ := hcont x (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun b hb ↦ ?_⟩
    have h1 (s : booleanSteps B N) (hs : SupportedIn s b) : ‖π s x - x‖ ≤ √ε := by
      have h2 := h s (lt_of_le_of_lt (by exact_mod_cast φ.property.2.1 (supportedIn_iff.mp hs)) hb)
      refine Real.le_sqrt_of_sq_le ?_
      have h3 : ‖π s x - x‖ ^ 2 = -(2 * (⟪x, π s x - x⟫_ℂ).re) := by
        have h4 := norm_add_sq (𝕜 := ℂ) x (π s x - x)
        rw [add_sub_cancel, hiso] at h4
        change _ = _ + 2 * (⟪x, π s x - x⟫_ℂ).re + _ at h4
        linarith
      rw [h3]
      have h5 := (abs_le.mp (Complex.abs_re_le_norm ⟪x, π s x - x⟫_ℂ)).1
      linarith
    calc _ ≤ (√ε) ^ 2 := by
          gcongr
          exact norm_sub_starProjection_fixedSpace_le hadd hiso h1
      _ = ε := Real.sq_sqrt hε.le
  have hx : x ∈ fixedSpace π (⊤ : B) := by
    refine Submodule.starProjection_eq_self_iff.mp ?_
    exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hzero))).symm
  exact mem_fixedSpace.mp hx s fun χ _ ↦ by simp

end Fixed

section Main

variable {B : Type u} [BooleanAlgebra B]

/-- The [homomorphism](goal) from the step functions to the completed submeasure group. -/
noncomputable def stepToGroup (φ : BooleanSubmeasure B) (N : ℕ) :
    booleanSteps B N →+ submeasureGroup φ N :=
  (UniformSpace.Completion.toCompl :
    SeparationQuotient (SubmeasureSteps φ N) →+ submeasureGroup φ N).comp
      (SeparationQuotient.mkAddMonoidHom :
        SubmeasureSteps φ N →+ SeparationQuotient (SubmeasureSteps φ N))

/-- [The norm of the image of a step function is the submeasure of its support](goal). -/
lemma norm_stepToGroup (φ : BooleanSubmeasure B) (N : ℕ) (s : booleanSteps B N) :
    ‖stepToGroup φ N s‖ = φ.val (booleanStepSupport N s) := by
  change ‖((SeparationQuotient.mk (show SubmeasureSteps φ N from s) :
    SeparationQuotient (SubmeasureSteps φ N)) :
      UniformSpace.Completion (SeparationQuotient (SubmeasureSteps φ N)))‖ = _
  rw [UniformSpace.Completion.norm_coe, SeparationQuotient.norm_mk]
  rfl

/-- [The images of the step functions are dense in the submeasure group](goal). -/
lemma denseRange_stepToGroup (φ : BooleanSubmeasure B) (N : ℕ) :
    DenseRange (stepToGroup φ N) :=
  (UniformSpace.Completion.denseRange_coe
    (α := SeparationQuotient (SubmeasureSteps φ N))).comp
      (SeparationQuotient.surjective_mk (X := SubmeasureSteps φ N)).denseRange
      (UniformSpace.Completion.continuous_coe _)

/-- [Step functions have the exponent used to construct them](goal). -/
lemma booleanSteps_nsmul (N : ℕ) (s : booleanSteps B N) : N • s = 0 := by
  apply Subtype.ext
  funext χ
  change N • s.val χ = 0
  simp

/-- If [a representation of the step functions is bounded on the functions of small
support](hyp:hδ,hM), then [it is uniformly bounded on the functions supported in a finite union of
small events](goal). -/
lemma bounded_of_cover {N : ℕ} {φ : BooleanSubmeasure B} {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : booleanSteps B N → H →L[ℂ] H} (h0 : ∀ x, π 0 x = x)
    (hadd : ∀ s t x, π (s + t) x = π s (π t x)) {δ : ℝ≥0} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s, φ.val (booleanStepSupport N s) < δ → ∀ x, ‖π s x‖ ≤ M * ‖x‖) (F : Finset B)
    (hF : ∀ b ∈ F, φ.val b < δ) : ∀ s, SupportedIn s (F.sup id) → ∀ x,
      ‖π s x‖ ≤ M ^ F.card * ‖x‖ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro s hs x
    have : s = 0 := by
      apply Subtype.ext
      funext χ
      by_contra h
      simpa using hs χ h
    simp [this, h0]
  | insert b F hb ih =>
    intro s hs x
    rw [Finset.sup_insert, id] at hs
    have h1 := hM (restrictStep b s) (lt_of_le_of_lt
      (φ.property.2.1 (supportedIn_iff.mp (supportedIn_restrictStep b s)))
      (hF b (Finset.mem_insert_self _ _))) (π (restrictStep bᶜ s) x)
    have h2 := ih (fun c hc ↦ hF c (Finset.mem_insert_of_mem hc)) _
      (supportedIn_restrictStep_compl hs) x
    rw [← hadd, restrictStep_add_compl] at h1
    rw [Finset.card_insert_of_notMem hb, pow_succ']
    calc ‖π s x‖ ≤ M * ‖π (restrictStep bᶜ s) x‖ := h1
      _ ≤ M * (M ^ F.card * ‖x‖) := by gcongr
      _ = _ := (mul_assoc _ _ _).symm

/-- The completed group of step functions with values in the integers modulo [a positive
number](hyp:hN0) for [a pathological submeasure](hyp:hφ) on a Boolean algebra [is strongly
exotic](goal). This is Theorem 5.5 of Schneider and Solecki for finite cyclic groups. -/
theorem IsPathologicalSubmeasure.stronglyExotic {B : Type u} [BooleanAlgebra B]
    {φ : BooleanSubmeasure B} (hφ : IsPathologicalSubmeasure φ) {N : ℕ} (hN0 : 0 < N) :
    StronglyExotic.{u, v} (submeasureGroup φ N) := by
  refine ⟨fun H _ _ _ ρ hρ ↦ ?_⟩
  have hcomplete : IsCompletelyMetrizableSpace (submeasureGroup φ N) := by
    change IsCompletelyMetrizableSpace
      (UniformSpace.Completion (SeparationQuotient (SubmeasureSteps φ N)))
    infer_instance
  obtain ⟨δ, hδ, M, hM0, hM⟩ := exists_locally_bounded hcomplete ρ hρ
  let π (s : booleanSteps B N) : H →L[ℂ] H :=
    (ρ (Multiplicative.ofAdd (stepToGroup φ N s))).toContinuousLinearMap
  have h0 (x : H) : π 0 x = x := by
    change ρ (Multiplicative.ofAdd (stepToGroup φ N 0)) x = x
    rw [map_zero, ofAdd_zero, map_one]
    rfl
  have hadd (s t : booleanSteps B N) (x : H) : π (s + t) x = π s (π t x) := by
    change ρ (Multiplicative.ofAdd (stepToGroup φ N (s + t))) x = _
    rw [map_add, ofAdd_add, map_mul]
    rfl
  obtain ⟨F, hF, htop⟩ := pathological_exists_cover hφ (δ := ⟨δ, hδ.le⟩) hδ
  have hbdd := bounded_of_cover (δ := ⟨δ, hδ.le⟩) h0 hadd hM0
    (fun s hs x ↦ hM _ (by rw [norm_stepToGroup]; exact hs) x) F hF
  obtain ⟨H', _, _, _, e, he⟩ := exists_unitarization
    (fun s ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hN0, booleanSteps_nsmul N s⟩)
    π h0 hadd fun s x ↦
      hbdd s (fun χ _ ↦ by rw [top_le_iff.mp htop]; simp) x
  let π' (s : booleanSteps B N) : H' →L[ℂ] H' :=
    (e.toContinuousLinearMap.comp (π s)).comp e.symm.toContinuousLinearMap
  have hπ' (s : booleanSteps B N) (x : H') : π' s x = e (π s (e.symm x)) := rfl
  have htriv (s : booleanSteps B N) (x : H) : π s x = x := by
    have h := trivial_of_isometric (π := π') hφ
      (fun s t x ↦ by rw [hπ', hπ', hπ', hadd, e.symm_apply_apply])
      (fun s x ↦ by rw [hπ', he, e.apply_symm_apply])
      (fun x ↦ by rw [hπ', h0, e.apply_symm_apply])
      (fun x ε hε ↦ by
        let f : H →L[ℂ] ℂ := (innerSL ℂ x).comp e.toContinuousLinearMap
        have hc : Continuous fun g : submeasureGroup φ N ↦
            f (ρ (Multiplicative.ofAdd g) (e.symm x)) :=
          (ContinuousLinearMapWOT.continuous_dual_apply (e.symm x) f).comp hρ
        obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
        refine ⟨η, hη, fun s hs ↦ ?_⟩
        have h1 := h (x := stepToGroup φ N s) (by rwa [dist_zero_right, norm_stepToGroup])
        rw [ofAdd_zero, map_one, dist_eq_norm] at h1
        change ‖⟪x, e (π s (e.symm x))⟫_ℂ - ⟪x, e (e.symm x)⟫_ℂ‖ < ε at h1
        rw [e.apply_symm_apply, ← inner_sub_right] at h1
        exact h1.le) s (e x)
    rw [hπ', e.symm_apply_apply] at h
    exact e.injective h
  intro g
  induction g using Multiplicative.rec with | _ g => ?_
  refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
  refine ext_inner_left ℂ fun y ↦ ?_
  have hc : Continuous fun g : submeasureGroup φ N ↦ ⟪y, ρ (Multiplicative.ofAdd g) x⟫_ℂ :=
    ContinuousLinearMapWOT.continuous_inner_apply hρ x y
  have heq : (fun g : submeasureGroup φ N ↦ ⟪y, ρ (Multiplicative.ofAdd g) x⟫_ℂ) =
      fun _ ↦ ⟪y, x⟫_ℂ :=
    (denseRange_stepToGroup φ N).equalizer hc continuous_const
      (funext fun s ↦ congrArg (fun z ↦ ⟪y, z⟫_ℂ) (htriv s x))
  exact congrFun heq g

/-- [The completed group of a nonzero pathological submeasure on a countable Boolean algebra is
strongly exotic](goal). -/
theorem submeasureGroupStrongExoticity_holds : submeasureGroupStrongExoticity.{u, v} := by
  intro B _ φ N hφ hN
  refine IsPathologicalSubmeasure.stronglyExotic hφ.2.2 ?_
  unfold SubmeasureExponentParameter at hN
  omega

end Main

end Papers.NiemiecUniversalGroups260925151v1
