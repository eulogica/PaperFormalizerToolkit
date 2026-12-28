module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PrimitiveNormAttainment
public import Papers.LiminaryCharacterization20261113.Helpers.TraceEstimate
public import Papers.LiminaryCharacterization20261113.Helpers.Sections
public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumLocalCompact
public import Papers.LiminaryCharacterization20261113.Helpers.ScalarC0OnePoint
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Norms on the spectrum and Stone–Weierstrass at infinity

For an element of a C*-algebra, the norm of its image in an irreducible representation is a
lower semicontinuous function on the spectrum with compact superlevel sets. If all irreducible
representations have the same finite dimension, the spectrum is Hausdorff and these norms are
continuous. The Stone–Weierstrass theorem is also stated for functions vanishing at infinity.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113.Helpers

open Set Filter Topology
open scoped ZeroAtInfty

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- [The norm of the image of an element in an irreducible representation is its distance to the
kernel of the representation](goal). -/
lemma norm_out_eq_primitiveQuotientNorm (t : Spectrum A) (a : A) :
    ‖(Quotient.out t).ρ a‖ =
      Toolkit.Tricks.Analysis.Normed.primitiveQuotientNorm (spectrumToolkitKernel t) a := by
  let π := (Quotient.out t).toToolkitIrreducible.val
  have h1 := π.norm_hom_eq_infDist_kernel a
  have h2 : (π.kernel : Set A) = ((spectrumToolkitKernel t).val : Set A) := by
    rw [spectrumToolkitKernel_carrier, algebraKernel_eq_kernel_out]
    ext b
    exact π.mem_kernel_iff b
  change ‖π.hom a‖ = Metric.infDist a _
  rw [h1, h2]

/-- [The points of the spectrum at which an element has norm larger than a given number form an
open set](goal). -/
lemma isOpen_norm_out_gt (a : A) (r : ℝ) :
    IsOpen {t : Spectrum A | r < ‖(Quotient.out t).ρ a‖} := by
  simp only [norm_out_eq_primitiveQuotientNorm]
  exact (Toolkit.Tricks.Analysis.Normed.isOpen_primitiveQuotientNorm_gt a r).preimage
    spectrumToolkitKernel_isInducing.continuous

/-- [The points of the spectrum at which an element has norm at least a given](goal)
[positive number](hyp:hr) [form a compact set](goal). -/
lemma isCompact_norm_out_ge (a : A) (r : ℝ) (hr : 0 < r) :
    IsCompact {t : Spectrum A | r ≤ ‖(Quotient.out t).ρ a‖} := by
  simp only [norm_out_eq_primitiveQuotientNorm]
  refine spectrumToolkitKernel_isInducing.isCompact_preimage'
    (Toolkit.Tricks.Analysis.Normed.isCompact_primitiveQuotientNorm_ge a r hr) ?_
  rw [spectrumToolkitKernel_surjective.range_eq]
  exact subset_univ _

/-- [An element that vanishes in every irreducible representation](hyp:h) [is zero](goal). -/
lemma eq_zero_of_forall_out_eq_zero {a : A} (h : ∀ t : Spectrum A, (Quotient.out t).ρ a = 0) :
    a = 0 := by
  by_contra ha
  have h1 : Metric.infDist a ((⊥ : TwoSidedIdeal A) : Set A) = ‖a‖ := by
    have h2 : ((⊥ : TwoSidedIdeal A) : Set A) = {0} := by
      ext b
      simp
    rw [h2, Metric.infDist_singleton, dist_zero_right]
  obtain ⟨p, -, hp⟩ := Toolkit.Tricks.Analysis.Normed.exists_primitiveQuotientNorm_eq_infDist
    (⊥ : TwoSidedIdeal A) a (by rw [h1]; exact norm_pos_iff.mpr ha)
  obtain ⟨t, rfl⟩ := spectrumToolkitKernel_surjective p
  rw [← norm_out_eq_primitiveQuotientNorm, h t, norm_zero, h1] at hp
  exact ha (norm_eq_zero.mp hp.symm)

/-- If [the algebra is separable](hyp:hSep) and [all its irreducible representations have the same
finite dimension n](hyp:hhom), where [n is positive](hyp:hn), then [the spectrum is
Hausdorff](goal). -/
theorem t2Space_of_isHomogeneous (hSep : Separability A) {n : ℕ} (hn : 1 ≤ n)
    (hhom : IsHomogeneous A n) : T2Space (Spectrum A) := by
  classical
  have hw := dimensionWeight_isWeight_of_separable hSep archboldSomersetTraceEstimate
  have := hw.toSecondCountableTopology
  rw [t2_iff_nhds]
  intro x y hxy
  by_contra hne
  obtain ⟨z, hz⟩ := exists_seq_tendsto (𝓝 x ⊓ 𝓝 y)
  let a : sequenceLimits z := ⟨x, hz.mono_right inf_le_left⟩
  let b : sequenceLimits z := ⟨y, hz.mono_right inf_le_right⟩
  have hab : a ≠ b := fun h ↦ hne (congrArg Subtype.val h)
  have h1 : ∑ t ∈ ({a, b} : Finset (sequenceLimits z)), dimensionWeight A t.1 ≤
      finiteSubsum (dimensionWeight A) (sequenceLimits z) :=
    le_iSup (fun F : Finset (sequenceLimits z) ↦ ∑ t ∈ F, dimensionWeight A t.1) {a, b}
  have h2 := h1.trans (hw.inequality z)
  have h3 : dimensionWeight A ∘ z = fun _ ↦ (n : ℕ∞) := funext fun k ↦ hhom (z k)
  rw [h3, liminf_const, Finset.sum_pair hab, hhom, hhom] at h2
  have h4 : n + n ≤ n := by exact_mod_cast h2
  omega

/-- [If the spectrum is Hausdorff](hyp:hT), then [the norm of the image of an element is a
continuous function on the spectrum](goal). -/
theorem continuous_norm_out [hT : T2Space (Spectrum A)] (a : A) :
    Continuous fun t : Spectrum A ↦ ‖(Quotient.out t).ρ a‖ := by
  rw [continuous_iff_lower_upperSemicontinuous]
  refine ⟨lowerSemicontinuous_iff_isOpen_preimage.mpr fun r ↦ isOpen_norm_out_gt a r,
    upperSemicontinuous_iff_isClosed_preimage.mpr fun r ↦ ?_⟩
  by_cases hr : 0 < r
  · exact (isCompact_norm_out_ge a r hr).isClosed
  · convert isClosed_univ using 1
    exact eq_univ_of_forall fun t ↦ (not_lt.mp hr).trans (norm_nonneg _)

/-- Let V be locally compact and Hausdorff, and let Z be a [closed](hyp:hZ) star subalgebra of the
continuous complex functions on V vanishing at infinity. If [Z separates the points of
V](hyp:hsep) and [has no common zero](hyp:hne), then [Z contains every such function](goal). -/
theorem eq_top_of_separates {V : Type*} [TopologicalSpace V] [LocallyCompactSpace V] [T2Space V]
    (Z : NonUnitalStarSubalgebra ℂ C₀(V, ℂ)) (hZ : IsClosed (Z : Set C₀(V, ℂ)))
    (hsep : ∀ x y : V, x ≠ y → ∃ f ∈ Z, f x ≠ f y) (hne : ∀ x : V, ∃ f ∈ Z, f x ≠ 0) : Z = ⊤ := by
  have hres_mul (g h : C(OnePoint V, ℂ)) : ScalarC0.residual (g * h) =
      ScalarC0.residual g * ScalarC0.residual h +
          (g OnePoint.infty • ScalarC0.residual h +
            h OnePoint.infty • ScalarC0.residual g) := by
    ext x
    simp [ScalarC0.residual]
    ring
  let S : StarSubalgebra ℂ C(OnePoint V, ℂ) :=
    { carrier := {g | ScalarC0.residual g ∈ Z}
      mul_mem' := fun {g h} hg hh ↦ by
        change ScalarC0.residual (g * h) ∈ Z
        rw [hres_mul]
        exact add_mem (mul_mem hg hh) (add_mem (SMulMemClass.smul_mem _ hh)
          (SMulMemClass.smul_mem _ hg))
      add_mem' := fun {g h} hg hh ↦ by
        change ScalarC0.residual (g + h) ∈ Z
        have h1 : ScalarC0.residual (g + h) = ScalarC0.residual g + ScalarC0.residual h := by
          ext x
          simp [ScalarC0.residual]
          ring
        rw [h1]
        exact add_mem hg hh
      algebraMap_mem' := fun c ↦ by
        change ScalarC0.residual (algebraMap ℂ C(OnePoint V, ℂ) c) ∈ Z
        have h1 : ScalarC0.residual (algebraMap ℂ C(OnePoint V, ℂ) c) = 0 := by
          ext x
          simp [ScalarC0.residual]
        rw [h1]
        exact zero_mem _
      star_mem' := fun {g} hg ↦ by
        change ScalarC0.residual (star g) ∈ Z
        have h1 : ScalarC0.residual (star g) = star (ScalarC0.residual g) := by
          ext x
          simp [ScalarC0.residual]
        rw [h1]
        exact star_mem hg }
  have hS : S.SeparatesPoints := by
    have hz (f : C₀(V, ℂ)) (hf : f ∈ Z) : ScalarC0.zeroExtension f ∈ S := by
      change ScalarC0.residual (ScalarC0.zeroExtension f) ∈ Z
      have h1 : ScalarC0.residual (ScalarC0.zeroExtension f) = f := by
        ext x
        simp [ScalarC0.residual]
      rwa [h1]
    intro x y hxy
    induction x using OnePoint.rec with
    | infty =>
      induction y using OnePoint.rec with
      | infty => exact (hxy rfl).elim
      | coe y =>
        obtain ⟨f, hf, hfy⟩ := hne y
        exact ⟨_, ⟨ScalarC0.zeroExtension f, hz f hf, rfl⟩, by simpa using hfy.symm⟩
    | coe x =>
      induction y using OnePoint.rec with
      | infty =>
        obtain ⟨f, hf, hfx⟩ := hne x
        exact ⟨_, ⟨ScalarC0.zeroExtension f, hz f hf, rfl⟩, by simpa using hfx⟩
      | coe y =>
        obtain ⟨f, hf, hfxy⟩ := hsep x y (fun h ↦ hxy (congrArg _ h))
        exact ⟨_, ⟨ScalarC0.zeroExtension f, hz f hf, rfl⟩, by simpa using hfxy⟩
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hS
  refine SetLike.ext fun f ↦ ⟨fun _ ↦ NonUnitalStarAlgebra.mem_top, fun _ ↦ ?_⟩
  have h1 : ScalarC0.zeroExtension f ∈ closure (S : Set C(OnePoint V, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hdense]
    exact mem_univ _
  refine hZ.closure_subset (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp h1 (ε / 3) (by positivity)
  refine ⟨ScalarC0.residual g, hg, lt_of_le_of_lt ?_ (show 2 * (ε / 3) < ε by linarith)⟩
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist,
    BoundedContinuousFunction.dist_le (by positivity)]
  intro x
  have h2 := (ContinuousMap.dist_apply_le_dist (f := ScalarC0.zeroExtension f) (g := g)
    (x : OnePoint V)).trans hfg.le
  have h3 := (ContinuousMap.dist_apply_le_dist (f := ScalarC0.zeroExtension f) (g := g)
    OnePoint.infty).trans hfg.le
  rw [dist_eq_norm] at h2 h3 ⊢
  have h4 : f.toBCF x - (ScalarC0.residual g).toBCF x =
      (ScalarC0.zeroExtension f x - g x) -
        (ScalarC0.zeroExtension f OnePoint.infty - g OnePoint.infty) := by
    rw [ScalarC0.zeroExtension_infty]
    change f x - (g x - g OnePoint.infty) = (f x - g x) - (0 - g OnePoint.infty)
    ring
  rw [h4]
  exact (norm_sub_le _ _).trans (by linarith)

end Papers.LiminaryCharacterization20261113.Helpers
