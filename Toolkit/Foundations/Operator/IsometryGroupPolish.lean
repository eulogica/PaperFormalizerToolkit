module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.MetricSpace.Polish

/-!
# The isometry group of a separable Banach space is Polish

The surjective linear isometries of a separable Banach space form a Polish space for the topology of
pointwise convergence. The unitary group of a separable Hilbert space with its strong topology is an
example (A. S. Kechris, *Classical Descriptive Set Theory* (1995), 9.B, Examples 4 and 6).

An isometry U is determined by the points U(x) and U⁻¹(x) for x in a countable dense set. This gives
an embedding of the group into a countable power of the space, with a closed range.
-/

@[expose] public section

open Filter Topology TopologicalSpace

namespace Toolkit.Foundations.Operator

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If [isometries](hyp:V) converge at the points of [a dense sequence](hyp:hD,h), then [they
converge at every point](goal). -/
lemma exists_tendsto_of_dense [CompleteSpace E] (V : ℕ → E ≃ₗᵢ[𝕜] E) {D : ℕ → E} (hD : DenseRange D)
    (h : ∀ n, ∃ y, Tendsto (fun k ↦ V k (D n)) atTop (𝓝 y)) (x : E) :
    ∃ y, Tendsto (fun k ↦ V k x) atTop (𝓝 y) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_)
  obtain ⟨n, hn⟩ := hD.exists_dist_lt x (by positivity : 0 < ε / 3)
  obtain ⟨y, hy⟩ := h n
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hy.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  calc dist (V k x) (V N x)
      ≤ dist (V k x) (V k (D n)) + dist (V k (D n)) (V N (D n)) + dist (V N (D n)) (V N x) :=
        dist_triangle4 _ _ _ _
    _ = dist x (D n) + dist (V k (D n)) (V N (D n)) + dist x (D n) := by
        rw [(V k).dist_map, (V N).dist_map, dist_comm (D n) x]
    _ < ε := by linarith [hN k hk]

/-- If [a family of isometries](hyp:U) depends continuously on a parameter at the points of [a dense
sequence](hyp:hD,h), then [it does so at every point](goal). -/
lemma continuous_eval_of_dense {T : Type*} [TopologicalSpace T] (U : T → E ≃ₗᵢ[𝕜] E) {D : ℕ → E}
    (hD : DenseRange D) (h : ∀ n, Continuous fun s ↦ U s (D n)) (x : E) :
    Continuous fun s ↦ U s x := by
  refine continuous_iff_continuousAt.mpr fun s₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := hD.exists_dist_lt x (by positivity : 0 < ε / 3)
  filter_upwards [Metric.tendsto_nhds.mp ((h n).tendsto s₀) (ε / 3) (by positivity)] with s hs
  calc dist (U s x) (U s₀ x)
      ≤ dist (U s x) (U s (D n)) + dist (U s (D n)) (U s₀ (D n)) + dist (U s₀ (D n)) (U s₀ x) :=
        dist_triangle4 _ _ _ _
    _ = dist x (D n) + dist (U s (D n)) (U s₀ (D n)) + dist x (D n) := by
        rw [(U s).dist_map, (U s₀).dist_map, dist_comm (D n) x]
    _ < ε := by linarith

/-- [The surjective linear isometries of a separable Banach space](hyp:E) form [a Polish
space](goal) for [the topology of pointwise convergence](hyp:ht). -/
theorem polishSpace_linearIsometryEquiv [CompleteSpace E] [SeparableSpace E]
    (t : TopologicalSpace (E ≃ₗᵢ[𝕜] E))
    (ht : t = TopologicalSpace.induced (fun (U : E ≃ₗᵢ[𝕜] E) (x : E) ↦ U x) inferInstance) :
    @PolishSpace (E ≃ₗᵢ[𝕜] E) t := by
  let _ := t
  have hind : IsInducing (fun (U : E ≃ₗᵢ[𝕜] E) (x : E) ↦ U x) := ⟨ht⟩
  have heval (x : E) : Continuous fun U : E ≃ₗᵢ[𝕜] E ↦ U x :=
    (continuous_apply x).comp hind.continuous
  have hsymm (x : E) : Continuous fun U : E ≃ₗᵢ[𝕜] E ↦ U.symm x := by
    refine continuous_iff_continuousAt.mpr fun U₀ ↦ ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h1 := (heval (U₀.symm x)).tendsto U₀
    rw [tendsto_iff_dist_tendsto_zero] at h1
    refine h1.congr fun U ↦ ?_
    rw [← U.dist_map (U.symm x), LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply, dist_comm]
  let D : ℕ → E := denseSeq E
  have hD : DenseRange D := denseRange_denseSeq E
  let e : (E ≃ₗᵢ[𝕜] E) → ℕ → E × E := fun U n ↦ (U (D n), U.symm (D n))
  have he : Continuous e := continuous_pi fun n ↦ (heval _).prodMk (hsymm _)
  have hinj : Function.Injective e := by
    intro U V h
    refine LinearIsometryEquiv.ext fun x ↦ ?_
    exact congrFun (hD.equalizer U.continuous V.continuous
      (funext fun n ↦ congrArg Prod.fst (congrFun h n))) x
  have hindE : IsInducing e := by
    refine ⟨le_antisymm he.le_induced ?_⟩
    refine le_trans ?_ ht.ge
    rw [← continuous_iff_le_induced]
    refine @continuous_pi _ _ _ (TopologicalSpace.induced e inferInstance) _ _ fun x ↦ ?_
    refine @continuous_eval_of_dense _ _ _ _ _ _ (TopologicalSpace.induced e inferInstance) id _ hD
      (fun n ↦ ?_) x
    have h0 : @Continuous _ _ (TopologicalSpace.induced e inferInstance) _ e :=
      continuous_induced_dom
    exact @Continuous.comp _ _ _ (TopologicalSpace.induced e inferInstance) _ _ _ _ continuous_fst
      (@Continuous.comp _ _ _ (TopologicalSpace.induced e inferInstance) _ _ _ _
        (continuous_apply n) h0)
  refine (IsClosedEmbedding.mk ⟨hindE, hinj⟩ ?_).polishSpace
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  obtain ⟨q, hq, hqp⟩ := mem_closure_iff_seq_limit.mp hp
  choose V hV using hq
  obtain rfl : (fun k ↦ e (V k)) = q := funext hV
  have h1 (n : ℕ) := (tendsto_pi_nhds.mp hqp n).fst_nhds
  have h2 (n : ℕ) := (tendsto_pi_nhds.mp hqp n).snd_nhds
  choose A hA using exists_tendsto_of_dense V hD fun n ↦ ⟨_, h1 n⟩
  choose B hB using exists_tendsto_of_dense (fun k ↦ (V k).symm) hD fun n ↦ ⟨_, h2 n⟩
  have hAB (x : E) : A (B x) = x := by
    refine tendsto_nhds_unique (hA (B x)) ?_
    rw [tendsto_iff_dist_tendsto_zero]
    refine (tendsto_iff_dist_tendsto_zero.mp (hB x)).congr fun k ↦ ?_
    rw [← (V k).dist_map, LinearIsometryEquiv.apply_symm_apply, dist_comm]
  let A' : E →ₗᵢ[𝕜] E :=
    { toFun := A
      map_add' := fun x y ↦ tendsto_nhds_unique (hA (x + y)) (by
        simpa only [map_add] using (hA x).add (hA y))
      map_smul' := fun c x ↦ tendsto_nhds_unique (hA (c • x)) (by
        simpa only [map_smul, RingHom.id_apply] using (hA x).const_smul c)
      norm_map' := fun x ↦ tendsto_nhds_unique (hA x).norm (by
        simp only [LinearIsometryEquiv.norm_map]
        exact tendsto_const_nhds) }
  let U : E ≃ₗᵢ[𝕜] E := LinearIsometryEquiv.ofSurjective A' fun x ↦ ⟨B x, hAB x⟩
  have hU (x : E) : U x = A x := rfl
  refine ⟨U, funext fun n ↦ Prod.ext ?_ ?_⟩
  · exact tendsto_nhds_unique (hA (D n)) (h1 n)
  · change U.symm (D n) = _
    rw [LinearIsometryEquiv.symm_apply_eq, hU, ← tendsto_nhds_unique (hB (D n)) (h2 n), hAB]

end Toolkit.Foundations.Operator
