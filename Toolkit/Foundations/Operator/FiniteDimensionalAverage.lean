module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Span
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The unitary average over a finite-dimensional C*-algebra

The Haar probability m on the unitary group of a finite-dimensional C*-algebra E gives the element
t = ∫ u* ⊗ u dm(u) of E ⊗ E, which satisfies t(a ⊗ 1) = (1 ⊗ a)t, where the products are taken on
the inner sides. The convex hull of a compact set in a finite-dimensional space is compact, so t is
a convex combination Σ cᵢ uᵢ* ⊗ uᵢ of finitely many of these tensors. Hence the average
T ↦ Σ cᵢ uᵢ* T uᵢ kills every commutator aT - Ta with a in E.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator

open MeasureTheory Set TopologicalSpace
open scoped TensorProduct

/-- In a finite-dimensional real vector space, the convex hull of [a compact set](hyp:hs) [is
compact](goal). -/
theorem isCompact_convexHull_of_isCompact {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {s : Set V} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · rw [convexHull_empty]
    exact isCompact_empty
  let m := Module.finrank ℝ V + 1
  let F (p : (Fin m → ℝ) × (Fin m → V)) : V := ∑ i, p.1 i • p.2 i
  have hF : Continuous F := continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have h1 : convexHull ℝ s = F '' (stdSimplex ℝ (Fin m) ×ˢ Set.pi univ fun _ ↦ s) := by
    refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · -- Carathéodory's theorem bounds the number of points in the combination.
      obtain ⟨ι, _, z, w, hz, hAff, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ Fintype.card (Fin m) := by
        rw [Fintype.card_fin]
        exact hAff.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      let w' : Fin m → ℝ := Function.extend e w 0
      let z' : Fin m → V := Function.extend e z fun _ ↦ s₀
      have hw' (i : ι) : w' (e i) = w i := e.injective.extend_apply _ _ _
      have hz' (i : ι) : z' (e i) = z i := e.injective.extend_apply _ _ _
      have hw0 (j : Fin m) (hj : j ∉ range e) : w' j = 0 :=
        Function.extend_apply' _ _ _ hj
      refine ⟨(w', z'), ⟨⟨fun j ↦ ?_, ?_⟩, fun j _ ↦ ?_⟩, ?_⟩
      · by_cases hj : j ∈ range e
        · obtain ⟨i, rfl⟩ := hj
          exact (hw i).le.trans_eq (hw' i).symm
        · exact (hw0 j hj).ge
      · rw [← hw1]
        exact (Fintype.sum_of_injective e e.injective w w' hw0 fun i ↦ (hw' i).symm).symm
      · by_cases hj : j ∈ range e
        · obtain ⟨i, rfl⟩ := hj
          change z' (e i) ∈ s
          rw [hz']
          exact hz ⟨i, rfl⟩
        · change z' j ∈ s
          rw [show z' j = s₀ from Function.extend_apply' _ _ _ hj]
          exact hs₀
      · rw [← hx]
        refine (Fintype.sum_of_injective e e.injective (fun i ↦ w i • z i) (fun j ↦ w' j • z' j)
          (fun j hj ↦ ?_) fun i ↦ ?_).symm
        · rw [hw0 j hj, zero_smul]
        · rw [hw', hz']
    · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i ↦ hz i (mem_univ i)) rfl
  rw [h1]
  exact ((isCompact_stdSimplex ℝ (Fin m)).prod (isCompact_univ_pi fun _ ↦ hs)).image hF

/-- The unitary group of a finite-dimensional C*-algebra [is compact](goal). -/
theorem compactSpace_unitary (E : Type*) [CStarAlgebra E] [FiniteDimensional ℂ E] :
    CompactSpace (unitary E) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  refine isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact (isClosed_singleton (x := ((1 : E), (1 : E)))).preimage
      (f := fun x : E ↦ (star x * x, x * star x)) (by fun_prop) |> fun h ↦ by
        convert h using 1
        ext x
        simp [Unitary.mem_iff, Prod.ext_iff]
  · refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff]
    rcases subsingleton_or_nontrivial E with h | h
    · rw [Subsingleton.elim x 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_of_mem_unitary hx).le

/-- **The unitary average of a finite-dimensional C*-algebra E**: [there are finitely many unitaries
uᵢ of E and weights cᵢ ≥ 0 of sum 1 with Σ cᵢ uᵢ*a ⊗ uᵢ = Σ cᵢ uᵢ* ⊗ auᵢ for every a in E](goal). -/
theorem exists_unitary_average (E : Type*) [CStarAlgebra E] [FiniteDimensional ℂ E] :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (u : ι → unitary E), (∀ i, 0 ≤ c i) ∧
      ∑ i, c i = 1 ∧ ∀ a : E,
        ∑ i, (c i : ℂ) • ((star (u i : E) * a) ⊗ₜ[ℂ] (u i : E)) =
          ∑ i, (c i : ℂ) • (star (u i : E) ⊗ₜ[ℂ] (a * (u i : E))) := by
  have : CompactSpace (unitary E) := compactSpace_unitary E
  let _ : MeasurableSpace (unitary E) := borel _
  have : BorelSpace (unitary E) := ⟨rfl⟩
  let μ : Measure (unitary E) := Measure.haarMeasure ⊤
  have hμ : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  -- The tensor product in coordinates.
  let V := Fin (Module.finrank ℂ (E ⊗[ℂ] E)) → ℂ
  let φ : (E ⊗[ℂ] E) ≃ₗ[ℂ] V := (Module.finBasis ℂ (E ⊗[ℂ] E)).equivFun
  let B : E →ₗ[ℂ] E →L[ℂ] V :=
    { toFun := fun x ↦ LinearMap.toContinuousLinearMap (φ.toLinearMap ∘ₗ TensorProduct.mk ℂ E E x)
      map_add' := fun x y ↦ ContinuousLinearMap.ext fun z ↦ by
        change φ ((x + y) ⊗ₜ z) = φ (x ⊗ₜ z) + φ (y ⊗ₜ z)
        rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun c x ↦ ContinuousLinearMap.ext fun z ↦ by
        change φ ((c • x) ⊗ₜ z) = c • φ (x ⊗ₜ z)
        rw [← TensorProduct.smul_tmul', map_smul] }
  have hB (x y : E) : B x y = φ (x ⊗ₜ y) := rfl
  have hBc {X : Type _} [TopologicalSpace X] {f g : X → E} (hf : Continuous f)
      (hg : Continuous g) : Continuous fun x ↦ φ (f x ⊗ₜ g x) :=
    (B.continuous_of_finiteDimensional.comp hf).clm_apply hg
  let f (u : unitary E) : V := φ (star (u : E) ⊗ₜ (u : E))
  have hf : Continuous f := hBc continuous_subtype_val.star continuous_subtype_val
  have hInt {g : unitary E → V} (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hmem : ∫ u, f u ∂μ ∈ convexHull ℝ (range f) :=
    (convex_convexHull ℝ _).integral_mem
      (isCompact_convexHull_of_isCompact (isCompact_range hf)).isClosed
      (Filter.Eventually.of_forall fun u ↦ subset_convexHull ℝ _ ⟨u, rfl⟩) (hInt hf)
  obtain ⟨ι, _, c, z, hc, hc1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hmem
  choose u hu using hz
  refine ⟨ι, inferInstance, c, u, hc, hc1, fun a ↦ ?_⟩
  -- The two multiplications by an element on the inner sides, in coordinates.
  let P (a : E) : V →L[ℂ] V := LinearMap.toContinuousLinearMap
    (φ.toLinearMap ∘ₗ TensorProduct.map (LinearMap.mulRight ℂ a) LinearMap.id ∘ₗ φ.symm.toLinearMap)
  let Q (a : E) : V →L[ℂ] V := LinearMap.toContinuousLinearMap
    (φ.toLinearMap ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mulLeft ℂ a) ∘ₗ φ.symm.toLinearMap)
  have hP (a x y : E) : P a (φ (x ⊗ₜ y)) = φ ((x * a) ⊗ₜ y) := by
    change φ (TensorProduct.map _ _ (φ.symm (φ (x ⊗ₜ y)))) = _
    rw [φ.symm_apply_apply]
    rfl
  have hQ (a x y : E) : Q a (φ (x ⊗ₜ y)) = φ (x ⊗ₜ (a * y)) := by
    change φ (TensorProduct.map _ _ (φ.symm (φ (x ⊗ₜ y)))) = _
    rw [φ.symm_apply_apply]
    rfl
  -- The invariance of the Haar measure gives the identity for unitary elements.
  have hInv (v : unitary E) : P v (∫ u, f u ∂μ) = Q v (∫ u, f u ∂μ) := by
    rw [← ContinuousLinearMap.integral_comp_comm _ (hInt hf),
      ← ContinuousLinearMap.integral_comp_comm _ (hInt hf),
      ← integral_mul_left_eq_self (fun u ↦ P v (f u)) v]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    change P v (φ (star ((v * u : unitary E) : E) ⊗ₜ ((v * u : unitary E) : E))) =
      Q v (φ (star (u : E) ⊗ₜ (u : E)))
    rw [hP, hQ, Submonoid.coe_mul, star_mul, mul_assoc, v.property.1, mul_one]
  have hSum (R : V →L[ℂ] V) : R (∫ u, f u ∂μ) = ∑ i, (c i : ℂ) • R (f (u i)) := by
    rw [← hsum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_smul, hu i]
    rfl
  have hUnit (v : unitary E) :
      ∑ i, (c i : ℂ) • ((star (u i : E) * (v : E)) ⊗ₜ[ℂ] (u i : E)) =
        ∑ i, (c i : ℂ) • (star (u i : E) ⊗ₜ[ℂ] ((v : E) * (u i : E))) := by
    apply φ.injective
    have h1 := hInv v
    rw [hSum, hSum] at h1
    rw [map_sum, map_sum]
    calc _ = ∑ i, (c i : ℂ) • P v (f (u i)) := Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul, hP]
      _ = ∑ i, (c i : ℂ) • Q v (f (u i)) := h1
      _ = _ := Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hQ]
  -- The unitaries span the algebra.
  have ha : a ∈ Submodule.span ℂ (unitary E : Set E) := by
    rw [CStarAlgebra.span_unitary E]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem v hv => exact hUnit ⟨v, hv⟩
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [mul_add, add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add, smul_add,
      Finset.sum_add_distrib, hx, hy]
  | smul r x _ hx =>
    simp only [mul_smul_comm, smul_mul_assoc, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      smul_comm _ r, ← Finset.smul_sum, hx]

end Toolkit.Foundations.Operator
