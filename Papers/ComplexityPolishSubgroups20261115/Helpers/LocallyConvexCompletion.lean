module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CanonicalModels

/-!
# The completion of a metrizable locally convex space

The completion of a real locally convex space is locally convex, and it is a Fréchet space
when the given space is metrizable. Neighbourhoods of zero in the completion have a basis
of closures of absolutely convex neighbourhoods in the given space.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CanonicalModels

open Set Topology TopologicalSpace Filter UniformSpace
open scoped Uniformity Pointwise

universe u

variable (V : Type u) [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V]
  [UniformContinuousConstSMul ℝ V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]

omit [UniformContinuousConstSMul ℝ V] in
/-- Closures of absolutely convex neighbourhoods of zero form a basis at zero in the
completion. -/
theorem completion_nhds_zero_hasBasis :
    (𝓝 (0 : Completion V)).HasBasis (fun s : Set V ↦ s ∈ 𝓝 0 ∧ AbsConvex ℝ s)
      fun s ↦ closure ((↑) '' s : Set (Completion V)) := by
  have h := (nhds_hasBasis_absConvex ℝ V).hasBasis_of_isDenseInducing
    (Completion.isDenseInducing_coe (α := V))
  simpa only [Completion.coe_zero, id_eq] using h

omit [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] in
/-- The closure in the completion of the image of an absolutely convex set is absolutely
convex. -/
theorem absConvex_closure_coe {s : Set V} (hs : AbsConvex ℝ s) :
    AbsConvex ℝ (closure ((↑) '' s : Set (Completion V))) := by
  have himage : AbsConvex ℝ ((↑) '' s : Set (Completion V)) := by
    constructor
    · rintro a ha _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨a • x, hs.1 a ha (smul_mem_smul_set hx), Completion.coe_smul a x⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
      exact ⟨a • x + b • y, hs.2 hx hy ha hb hab, by
        simp only [Completion.coe_add, Completion.coe_smul]⟩
  constructor
  · rintro a ha _ ⟨x, hx, rfl⟩
    exact map_mem_closure (continuous_const_smul a) hx
      fun y hy ↦ himage.1 a ha (smul_mem_smul_set hy)
  · exact himage.2.closure

theorem completion_locallyConvexSpace : LocallyConvexSpace ℝ (Completion V) :=
  LocallyConvexSpace.ofBasisZero ℝ (Completion V) _ _ (completion_nhds_zero_hasBasis V)
    fun _ hs ↦ (absConvex_closure_coe V hs.2).2

theorem completion_continuousSMul : ContinuousSMul ℝ (Completion V) := by
  have hbasis := completion_nhds_zero_hasBasis V
  refine ContinuousSMul.of_nhds_zero ?_ ?_ fun a ↦ ?_
  · rw [hbasis.tendsto_right_iff]
    intro s hs
    filter_upwards [prod_mem_prod (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
      (hbasis.mem_of_mem hs)] with p hp
    exact (absConvex_closure_coe V hs.2).1 p.1 (by simpa using hp.1) (smul_mem_smul_set hp.2)
  · intro m
    rw [hbasis.tendsto_right_iff]
    intro s hs
    have hhalf : (2 : ℝ)⁻¹ • closure ((↑) '' s : Set (Completion V)) ∈
        𝓝 (0 : Completion V) :=
      (set_smul_mem_nhds_zero_iff (by norm_num)).mpr (hbasis.mem_of_mem hs)
    obtain ⟨v, hv⟩ : ∃ v : V, m - v ∈ (2 : ℝ)⁻¹ • closure ((↑) '' s : Set (Completion V)) := by
      have hn : {w : Completion V | m - w ∈ (2 : ℝ)⁻¹ •
          closure ((↑) '' s : Set (Completion V))} ∈ 𝓝 m :=
        (show Continuous fun w : Completion V ↦ m - w by fun_prop).continuousAt.preimage_mem_nhds
          (by simpa only [sub_self] using hhalf)
      obtain ⟨_, ⟨v, rfl⟩, hw⟩ := Completion.denseRange_coe.inter_nhds_nonempty hn
      exact ⟨v, hw⟩
    have hv0 : ∀ᶠ a : ℝ in 𝓝 0, ((a • v : V) : Completion V) ∈
        (2 : ℝ)⁻¹ • closure ((↑) '' s : Set (Completion V)) := by
      have hc : Tendsto (fun a : ℝ ↦ ((a • v : V) : Completion V)) (𝓝 0) (𝓝 0) := by
        have h := ((Completion.continuous_coe V).comp
          (show Continuous fun a : ℝ ↦ a • v by fun_prop)).tendsto (0 : ℝ)
        simpa only [Function.comp_def, zero_smul, Completion.coe_zero] using h
      exact hc hhalf
    filter_upwards [hv0, Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with a ha ha1
    have hC := absConvex_closure_coe V hs.2
    obtain ⟨x, hx, hxe⟩ := ha
    obtain ⟨y, hy, hye⟩ := hv
    have hy' : a • y ∈ closure ((↑) '' s : Set (Completion V)) :=
      hC.1 a (by simpa using ha1) (smul_mem_smul_set hy)
    have hsum := hC.2 hx hy' (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
      (by norm_num)
    have hm : a • m = (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • (a • y) := by
      change (2 : ℝ)⁻¹ • x = _ at hxe
      change (2 : ℝ)⁻¹ • y = _ at hye
      rw [hxe, smul_comm, hye, smul_sub, Completion.coe_smul]
      abel
    exact hm ▸ hsum
  · simpa only [smul_zero] using (continuous_const_smul a).tendsto (0 : Completion V)

/-- The completion of a metrizable real locally convex space is a Fréchet space. -/
theorem completion_frechetSpace [(𝓤 V).IsCountablyGenerated] :
    BanachTree.FrechetSpace (Completion V) := by
  have := completion_locallyConvexSpace V
  have := completion_continuousSMul V
  have : (𝓤 (Completion V)).IsCountablyGenerated := by
    obtain ⟨t, ht⟩ := (𝓝 (0 : V)).exists_antitone_basis
    have : (𝓝 (0 : Completion V)).IsCountablyGenerated := by
      have h := ht.1.hasBasis_of_isDenseInducing (Completion.isDenseInducing_coe (α := V))
      rw [Completion.coe_zero] at h
      exact HasCountableBasis.isCountablyGenerated ⟨h, to_countable _⟩
    exact IsUniformAddGroup.uniformity_countably_generated
  have : MetrizableSpace (Completion V) := UniformSpace.metrizableSpace
  constructor

end Papers.ComplexityPolishSubgroups20261115.CanonicalModels
