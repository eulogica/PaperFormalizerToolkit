module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Papers.LiminaryCharacterization20261113.Helpers.IrreducibleIntertwiners
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateTopology

/-!
# Approximating the vector states of an irreducible representation

Milman's converse to the Krein-Milman theorem, and its consequence for C*-algebras: if every
element killed by a family of irreducible representations is killed by an irreducible
representation, then the vector states of the latter are weak* limits of vector states of the
family (J. Dixmier, *C*-algebras* (1977), 3.4.2(ii) and 3.4.10). For a convergent net in the
spectrum this gives approximation along the whole net.
-/

@[expose] public section

open Set Filter
open scoped CStarAlgebra NNReal Topology ComplexOrder InnerProductSpace

universe u v w x

namespace Papers.LiminaryCharacterization20261113.Helpers

section Milman

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- [The convex join of two compact sets](hyp:hs,ht) [is compact](goal). -/
lemma isCompact_convexJoin {s t : Set E} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (convexJoin ℝ s t) := by
  have h : convexJoin ℝ s t =
      (fun p : ℝ × E × E ↦ (1 - p.1) • p.2.1 + p.1 • p.2.2) '' (Icc (0 : ℝ) 1 ×ˢ s ×ˢ t) := by
    ext z
    simp only [mem_convexJoin, segment_eq_image, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, θ, hθ, rfl⟩
      exact ⟨θ, a, b, ⟨hθ, ha, hb⟩, rfl⟩
    · rintro ⟨θ, a, b, ⟨hθ, ha, hb⟩, rfl⟩
      exact ⟨a, ha, b, hb, θ, hθ, rfl⟩
  rw [h]
  exact (isCompact_Icc.prod (hs.prod ht)).image (by fun_prop)

/-- [Finitely many compact convex subsets of a convex set Q](hyp:hQ,hC) [lie in one compact convex
subset of Q whose points that are extreme in Q belong to one of them](goal). -/
lemma exists_isCompact_convex_of_finset {ι : Type*} {Q : Set E} (hQ : Convex ℝ Q) (F : Finset ι)
    (C : ι → Set E) (hC : ∀ i ∈ F, IsCompact (C i) ∧ Convex ℝ (C i) ∧ C i ⊆ Q) :
    ∃ D : Set E, IsCompact D ∧ Convex ℝ D ∧ D ⊆ Q ∧ (∀ i ∈ F, C i ⊆ D) ∧
      ∀ φ ∈ Q.extremePoints ℝ, φ ∈ D → ∃ i ∈ F, φ ∈ C i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, isCompact_empty, convex_empty, empty_subset _, by simp, by simp⟩
  | insert j F hj ih =>
    obtain ⟨D, hDc, hDconv, hDQ, hDC, hDφ⟩ :=
      ih fun i hi ↦ hC i (Finset.mem_insert_of_mem hi)
    obtain ⟨hjc, hjconv, hjQ⟩ := hC j (Finset.mem_insert_self j F)
    rcases (C j).eq_empty_or_nonempty with hje | hjn
    · refine ⟨D, hDc, hDconv, hDQ, ?_, fun φ hφ hφD ↦ ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hje]
          exact empty_subset _
        · exact hDC i hi
      · obtain ⟨i, hi, h⟩ := hDφ φ hφ hφD
        exact ⟨i, Finset.mem_insert_of_mem hi, h⟩
    rcases D.eq_empty_or_nonempty with hDe | hDn
    · refine ⟨C j, hjc, hjconv, hjQ, ?_, fun φ hφ h ↦ ⟨j, Finset.mem_insert_self j F, h⟩⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact subset_rfl
      · exact (hDC i hi).trans (hDe ▸ empty_subset _)
    refine ⟨convexJoin ℝ (C j) D, isCompact_convexJoin hjc hDc, hjconv.convexJoin hDconv, ?_, ?_,
      fun φ hφ hφD ↦ ?_⟩
    · intro z hz
      obtain ⟨a, ha, b, hb, hz⟩ := mem_convexJoin.mp hz
      exact hQ.segment_subset (hjQ ha) (hDQ hb) hz
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact subset_convexJoin_left hDn
      · exact (hDC i hi).trans (subset_convexJoin_right hjn)
    · obtain ⟨a, ha, b, hb, hz⟩ := mem_convexJoin.mp hφD
      rcases (mem_extremePoints_iff_forall_segment.mp hφ).2 a (hjQ ha) b (hDQ hb) hz with rfl | rfl
      · exact ⟨j, Finset.mem_insert_self j F, ha⟩
      · obtain ⟨i, hi, h⟩ := hDφ b hφ hb
        exact ⟨i, Finset.mem_insert_of_mem hi, h⟩

/-- **Milman's theorem**: [an extreme point of a compact convex set Q](hyp:hQc,hQ,hφ) [that lies
in the closed convex hull of a closed subset K](hyp:hK,hKQ,hmem) [belongs to K](goal). -/
theorem mem_of_mem_extremePoints_of_mem_closure_convexHull [T2Space E] [LocallyConvexSpace ℝ E]
    {Q K : Set E} (hQc : IsCompact Q) (hQ : Convex ℝ Q) (hK : IsClosed K) (hKQ : K ⊆ Q) {φ : E}
    (hφ : φ ∈ Q.extremePoints ℝ) (hmem : φ ∈ closure (convexHull ℝ K)) : φ ∈ K := by
  by_contra hφK
  have hsep (y : E) : ∃ V : Set E, y ∈ K → V ∈ 𝓝 y ∧ IsClosed V ∧ Convex ℝ V ∧ φ ∉ V := by
    by_cases hy : y ∈ K
    · have hne : y ≠ φ := fun h ↦ hφK (h ▸ hy)
      obtain ⟨f, hf⟩ := geometric_hahn_banach_point_point hne
      refine ⟨{z | f z ≤ (f y + f φ) / 2}, fun _ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
      · have hlt : f y < (f y + f φ) / 2 := by linarith
        exact Filter.mem_of_superset
          ((isOpen_lt f.continuous continuous_const).mem_nhds hlt) fun z (hz : f z < _) ↦
            show f z ≤ _ from hz.le
      · exact isClosed_le f.continuous continuous_const
      · exact convex_halfSpace_le f.toLinearMap.isLinear _
      · rw [Set.mem_ofPred_eq, not_le]
        linarith
    · exact ⟨univ, fun h ↦ absurd h hy⟩
  choose V hV using hsep
  have hKc : IsCompact K := hQc.of_isClosed_subset hK hKQ
  obtain ⟨F, hFK, hF⟩ := hKc.elim_nhds_subcover V fun y hy ↦ (hV y hy).1
  let C : E → Set E := fun y ↦ closure (convexHull ℝ (K ∩ V y))
  have hCQ (y : E) : C y ⊆ Q :=
    closure_minimal (convexHull_min (inter_subset_left.trans hKQ) hQ) hQc.isClosed
  obtain ⟨D, hDc, hDconv, -, hDC, hDφ⟩ := exists_isCompact_convex_of_finset hQ F C fun y _ ↦
    ⟨hQc.of_isClosed_subset isClosed_closure (hCQ y), (convex_convexHull ℝ _).closure, hCQ y⟩
  have hKD : K ⊆ D := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hF hz)
    exact hDC y hy (subset_closure (subset_convexHull ℝ _ ⟨hz, hzy⟩))
  obtain ⟨y, hy, hφy⟩ :=
    hDφ φ hφ (closure_minimal (convexHull_min hKD hDconv) hDc.isClosed hmem)
  obtain ⟨-, hVc, hVconv, hVφ⟩ := hV y (hFK y hy)
  exact hVφ (closure_minimal (convexHull_min inter_subset_right hVconv) hVc hφy)

end Milman

variable {A : Type u} [NonUnitalCStarAlgebra A]

namespace HilbertRepresentation

/-- [A self-adjoint operator](hyp:hT) [is at most a real multiple of the identity exactly when its
diagonal inner products at unit vectors are at most that number](goal). -/
lemma _root_.ContinuousLinearMap.le_algebraMap_iff_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (r : ℝ) :
    T ≤ algebraMap ℝ (H →L[ℂ] H) r ↔ ∀ η : H, ‖η‖ = 1 → (⟪η, T η⟫_ℂ).re ≤ r := by
  have hre (x : H) : (algebraMap ℝ (H →L[ℂ] H) r - T).reApplyInnerSelf x =
      r * ‖x‖ ^ 2 - (⟪x, T x⟫_ℂ).re := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.sub_apply, inner_sub_left,
      Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, map_sub]
    congr 1
    · rw [← Complex.coe_smul, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
      change ((r : ℂ) * (‖x‖ : ℂ) ^ 2).re = _
      norm_cast
    · rw [← inner_conj_symm]
      exact Complex.conj_re _
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  constructor
  · intro h η hη
    have h1 := h.2 η
    rw [hre, hη] at h1
    linarith
  · intro h
    refine ⟨(IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all r)).sub hT, fun x ↦ ?_⟩
    rw [hre]
    by_cases hx : x = 0
    · simp [hx]
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h2 := h (((‖x‖⁻¹ : ℝ) : ℂ) • x) (by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'])
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h2
    have h3 : (⟪x, T x⟫_ℂ).re = ‖x‖ ^ 2 * (‖x‖⁻¹ * (‖x‖⁻¹ * (⟪x, T x⟫_ℂ).re)) := by
      field_simp
    have h4 : ‖x‖ ^ 2 * (‖x‖⁻¹ * (‖x‖⁻¹ * (⟪x, T x⟫_ℂ).re)) ≤ ‖x‖ ^ 2 * r := by gcongr
    linarith

/-- For [a self-adjoint element b and a nonnegative number r](hyp:hb,hr), [a representation kills
the part of b above r exactly when it maps b to an operator that is at most r](goal). -/
lemma map_cutoff_eq_zero_iff (π : HilbertRepresentation.{u, v} A) {b : A} (hb : IsSelfAdjoint b)
    {r : ℝ} (hr : 0 ≤ r) :
    π.ρ (cfcₙ (fun x : ℝ ↦ max (x - r) 0) b) = 0 ↔ π.ρ b ≤ algebraMap ℝ (π.H →L[ℂ] π.H) r := by
  have := π.nontrivial
  have hf0 : (fun x : ℝ ↦ max (x - r) 0) 0 = 0 := by simp [hr]
  have hcont : Continuous (fun x : ℝ ↦ max (x - r) 0) := by fun_prop
  have hπb : IsSelfAdjoint (π.ρ b) := hb.map π.ρ
  rw [NonUnitalStarAlgHom.map_cfcₙ π.ρ _ b hcont.continuousOn hf0 (map_continuous π.ρ) hb hπb,
    cfcₙ_eq_cfc hcont.continuousOn hf0, le_algebraMap_iff_spectrum_le hπb]
  constructor
  · intro h x hx
    have h1 : max (x - r) 0 ∈ spectrum ℝ (cfc (fun x : ℝ ↦ max (x - r) 0) (π.ρ b)) := by
      rw [cfc_map_spectrum _ (π.ρ b) hπb hcont.continuousOn]
      exact ⟨x, hx, rfl⟩
    rw [h, spectrum.zero_eq] at h1
    have h2 : max (x - r) 0 = 0 := h1
    linarith [max_eq_right_iff.mp h2]
  · intro h
    rw [cfc_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ max_eq_right (sub_nonpos.mpr (h x hx))]
    exact cfc_const_zero ℝ (π.ρ b)

/-- If [every element killed by a family of irreducible representations is killed by the irreducible
representation π](hyp:hker), then [the vector functional of a unit vector of π](hyp:hξ) [is a weak*
limit of vector functionals of unit vectors of the family](goal). -/
theorem vectorFunctional_mem_closure (π : HilbertRepresentation.{u, v} A) {J : Type x}
    (σ : J → HilbertRepresentation.{u, w} A)
    (hker : ∀ a : A, (∀ j, (σ j).ρ a = 0) → π.ρ a = 0) {ξ : π.H} (hξ : ‖ξ‖ = 1) :
    π.vectorFunctional ξ ∈
      closure {f : WeakDual ℂ A | ∃ j, ∃ η : (σ j).H, ‖η‖ = 1 ∧ (σ j).vectorFunctional η = f} := by
  have hst : IsScalarTower ℝ ℂ (WeakDual ℂ A) := inferInstanceAs (IsScalarTower ℝ ℂ (A →L[ℂ] ℂ))
  have hlc : LocallyConvexSpace ℝ (WeakDual ℂ A) :=
    (WeakDual.withSeminorms ℂ A).toLocallyConvexSpace
  let Q := Toolkit.Tricks.Analysis.Normed.quasiStateSpace A
  let S : Set (WeakDual ℂ A) := {f | ∃ j, ∃ η : (σ j).H, ‖η‖ = 1 ∧ (σ j).vectorFunctional η = f}
  let K : Set (WeakDual ℂ A) := closure S ∪ {0}
  have hQc : IsCompact Q := Toolkit.Tricks.Analysis.Normed.isCompact_quasiStateSpace
  have hQ : Convex ℝ Q := Toolkit.Tricks.Analysis.Normed.convex_quasiStateSpace
  have hSQ : closure S ⊆ Q := closure_minimal (by
    rintro _ ⟨j, η, hη, rfl⟩
    exact (σ j).vectorFunctional_mem_quasiStateSpace hη.le) hQc.isClosed
  have h0Q : (0 : WeakDual ℂ A) ∈ Q := by
    refine ⟨fun a ↦ ⟨le_of_eq Complex.zero_re.symm, Complex.zero_im⟩, ?_⟩
    rw [map_zero, norm_zero]
    exact zero_le_one
  have hKQ : K ⊆ Q := union_subset hSQ (singleton_subset_iff.mpr h0Q)
  have hK : IsClosed K := isClosed_closure.union isClosed_singleton
  have hφ := π.vectorFunctional_mem_extremePoints hξ
  suffices hmem : π.vectorFunctional ξ ∈ closure (convexHull ℝ K) by
    have hφK := @mem_of_mem_extremePoints_of_mem_closure_convexHull (WeakDual ℂ A) _ _ _ _
      (WeakDual.instContinuousSMul ℝ) _ hlc Q K hQc hQ hK hKQ _ hφ hmem
    rcases hφK with h | h
    · exact h
    · obtain ⟨a, ha⟩ := π.exists_vectorFunctional_ne_zero
        (norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero))
      exact absurd (DFunLike.congr_fun (Set.mem_singleton_iff.mp h) a) ha
  by_contra hmem
  obtain ⟨f, r, hfK, hfφ⟩ := @RCLike.geometric_hahn_banach_closed_point ℂ (WeakDual ℂ A)
    _ _ _ _ _ _ _ hst _ _ hlc
    (@Convex.closure ℝ (WeakDual ℂ A) _ _ _ _ _ _ (WeakDual.instContinuousConstSMul ℝ) _
      (convex_convexHull ℝ K)) isClosed_closure hmem
  obtain ⟨a, ha⟩ : ∃ a : A, ∀ g : WeakDual ℂ A, f g = g a := by
    obtain ⟨a, ha⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℂ A) f
    exact ⟨a, fun g ↦ (DFunLike.congr_fun ha g).symm⟩
  have hr : 0 ≤ r := by
    have h1 := hfK 0 (subset_closure (subset_convexHull ℝ K (Or.inr rfl)))
    rw [map_zero, map_zero] at h1
    exact h1.le
  let b : A := (1 / 2 : ℂ) • (a + star a)
  have hb : IsSelfAdjoint b := by
    have h1 : star (1 / 2 : ℂ) = 1 / 2 := by
      rw [RCLike.star_def, map_div₀, map_one, map_ofNat]
    rw [isSelfAdjoint_iff, star_smul, star_add, star_star, add_comm (star a), h1]
  have hgb (g : WeakDual ℂ A) (hg : g ∈ Q) : (g b).re = (f g).re := by
    rw [ha]
    change (g ((1 / 2 : ℂ) • (a + star a))).re = _
    rw [map_smul, map_add, Toolkit.Tricks.Analysis.Normed.quasiState_apply_star g hg]
    simp
    ring
  have hσ (j : J) : (σ j).ρ (cfcₙ (fun x : ℝ ↦ max (x - r) 0) b) = 0 := by
    rw [(σ j).map_cutoff_eq_zero_iff hb hr,
      ContinuousLinearMap.le_algebraMap_iff_inner (hb.map (σ j).ρ)]
    intro η hη
    have hS : (σ j).vectorFunctional η ∈ K := Or.inl (subset_closure ⟨j, η, hη, rfl⟩)
    have h1 := hgb _ (hKQ hS)
    have h2 := hfK _ (subset_closure (subset_convexHull ℝ K hS))
    exact h1.trans_le h2.le
  have hπ := hker _ hσ
  rw [π.map_cutoff_eq_zero_iff hb hr,
    ContinuousLinearMap.le_algebraMap_iff_inner (hb.map π.ρ)] at hπ
  have h1 := hgb _ (π.vectorFunctional_mem_quasiStateSpace hξ.le)
  exact absurd (h1.symm.trans_le (hπ ξ hξ)) (not_le.mpr hfφ)

end HilbertRepresentation

/-- [The points of the unitary dual whose kernel misses a given element form an open set](goal). -/
lemma isOpen_kernelOpen (a : A) : IsOpen (kernelOpen.{u, v} (A := A) a) := by
  have h : IsOpen (primitiveKernelOpen.{u, v} (A := A) a) :=
    TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_range_self a)
  rw [← primitiveKernelMap_preimage_open]
  exact h.preimage primitiveKernelMap_continuous

/-- [A point of the unitary dual has the kernel of its chosen representative](goal). -/
lemma algebraKernel_eq_kernel_out (t : AlgebraDual.{u, v} A) :
    algebraKernel t = (Quotient.out t).kernel := by
  conv_lhs => rw [← Quotient.out_eq t]
  rfl

/-- Along [a family of points of the unitary dual that converges to t](hyp:hz), [every weak*
neighbourhood of a vector functional of a unit vector at t](hyp:hξ,hW) [eventually contains a vector
functional of a unit vector at the points of the family](goal). -/
theorem eventually_exists_vectorFunctional_mem {ι : Type x} {l : Filter ι}
    (z : ι → AlgebraDual.{u, v} A) {t : AlgebraDual.{u, v} A} (hz : Tendsto z l (𝓝 t))
    {ξ : (Quotient.out t).H} (hξ : ‖ξ‖ = 1) {W : Set (WeakDual ℂ A)}
    (hW : W ∈ 𝓝 ((Quotient.out t).vectorFunctional ξ)) :
    ∀ᶠ i in l, ∃ η : (Quotient.out (z i)).H, ‖η‖ = 1 ∧
      (Quotient.out (z i)).vectorFunctional η ∈ W := by
  by_contra hnot
  have hfreq : ∃ᶠ i in l, ¬ ∃ η : (Quotient.out (z i)).H, ‖η‖ = 1 ∧
      (Quotient.out (z i)).vectorFunctional η ∈ W :=
    Filter.not_eventually.mp hnot
  have hmem := (Quotient.out t).vectorFunctional_mem_closure
    (J := {i // ¬ ∃ η : (Quotient.out (z i)).H, ‖η‖ = 1 ∧
      (Quotient.out (z i)).vectorFunctional η ∈ W}) (fun j ↦ Quotient.out (z j.1)) (by
      intro a ha
      by_contra hne
      have ht : t ∈ kernelOpen (A := A) a := by
        change a ∉ algebraKernel t
        rw [algebraKernel_eq_kernel_out]
        exact hne
      obtain ⟨i, hi, hia⟩ :=
        (hfreq.and_eventually (hz ((isOpen_kernelOpen a).mem_nhds ht))).exists
      have h1 : a ∉ algebraKernel (z i) := hia
      rw [algebraKernel_eq_kernel_out] at h1
      exact h1 (ha ⟨i, hi⟩)) hξ
  obtain ⟨_, hfW, j, η, hη, rfl⟩ := mem_closure_iff_nhds.mp hmem W hW
  exact j.2 ⟨η, hη, hfW⟩

end Papers.LiminaryCharacterization20261113.Helpers
