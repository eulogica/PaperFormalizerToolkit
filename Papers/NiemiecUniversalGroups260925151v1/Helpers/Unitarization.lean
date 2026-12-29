module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Representations
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! Uniformly bounded representations of torsion abelian groups are unitary for an equivalent
inner product, and weakly continuous representations are locally bounded. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology InnerProductSpace ComplexConjugate

section Mean

variable {S : Type u} [AddCommGroup S]

/-- An [invariant mean](goal) on a discrete abelian group assigns to each bounded complex function
a number in a way that is [additive](step:1), [homogeneous](step:2),
[compatible with conjugation](step:3), [invariant under translations](step:4),
[bounded by the bounds of the function](step:5) and [monotone in the real part](step:6). -/
structure IsInvariantMean (m : (S → ℂ) → ℂ) : Prop where
  map_add : ∀ f g : S → ℂ, (∃ C, ∀ s, ‖f s‖ ≤ C) → (∃ C, ∀ s, ‖g s‖ ≤ C) →
    m (fun s ↦ f s + g s) = m f + m g
  map_mul : ∀ (c : ℂ) (f : S → ℂ), (∃ C, ∀ s, ‖f s‖ ≤ C) → m (fun s ↦ c * f s) = c * m f
  map_conj : ∀ f : S → ℂ, (∃ C, ∀ s, ‖f s‖ ≤ C) → m (fun s ↦ conj (f s)) = conj (m f)
  translate : ∀ (f : S → ℂ) (t : S), (∃ C, ∀ s, ‖f s‖ ≤ C) → m (fun s ↦ f (s + t)) = m f
  norm_le : ∀ (f : S → ℂ) (C : ℝ), (∀ s, ‖f s‖ ≤ C) → ‖m f‖ ≤ C
  le_re : ∀ (f : S → ℂ) (a : ℝ), (∃ C, ∀ s, ‖f s‖ ≤ C) → (∀ s, a ≤ (f s).re) → a ≤ (m f).re

/-- The [average](goal) of [a function](hyp:f) over [a finite subgroup](hyp:F). -/
noncomputable def subgroupAverage (F : AddSubgroup S) [Finite F] (f : S → ℂ) : ℂ :=
  let _ := Fintype.ofFinite F
  (Nat.card F : ℂ)⁻¹ * ∑ h : F, f h

variable (F : AddSubgroup S) [Finite F]

/-- [The number of elements of a finite subgroup is positive](goal). -/
lemma subgroup_card_pos : (0 : ℝ) < Nat.card F := by exact_mod_cast Nat.card_pos

/-- [A bound of a function](hyp:h) is [a bound of its average](goal). -/
lemma norm_subgroupAverage_le {f : S → ℂ} {C : ℝ} (h : ∀ s, ‖f s‖ ≤ C) :
    ‖subgroupAverage F f‖ ≤ C := by
  let _ := Fintype.ofFinite F
  unfold subgroupAverage
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (subgroup_card_pos F)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun (i : F) _ ↦ h i).trans ?_)
  simp

/-- [A lower bound of the real part of a function](hyp:h) is [a lower bound of the real part of
its average](goal). -/
lemma le_re_subgroupAverage {f : S → ℂ} {a : ℝ} (h : ∀ s, a ≤ (f s).re) :
    a ≤ (subgroupAverage F f).re := by
  let _ := Fintype.ofFinite F
  have h1 : (subgroupAverage F f).re = (Nat.card F : ℝ)⁻¹ * ∑ h : F, (f h).re := by
    unfold subgroupAverage
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  rw [h1, le_inv_mul_iff₀ (subgroup_card_pos F)]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ h (i : S))
  simp

/-- [Averages are additive](goal). -/
lemma subgroupAverage_add (f g : S → ℂ) :
    subgroupAverage F (fun s ↦ f s + g s) = subgroupAverage F f + subgroupAverage F g := by
  simp only [subgroupAverage]
  rw [← mul_add, ← Finset.sum_add_distrib]

/-- [Averages are homogeneous](goal). -/
lemma subgroupAverage_mul (c : ℂ) (f : S → ℂ) :
    subgroupAverage F (fun s ↦ c * f s) = c * subgroupAverage F f := by
  simp only [subgroupAverage]
  rw [← Finset.mul_sum]
  ring

/-- [Averages are compatible with conjugation](goal). -/
lemma subgroupAverage_conj (f : S → ℂ) :
    subgroupAverage F (fun s ↦ conj (f s)) = conj (subgroupAverage F f) := by
  simp only [subgroupAverage, map_mul, map_inv₀, map_natCast, map_sum]

/-- [Averages over a subgroup are invariant under the translations by its elements](goal). -/
lemma subgroupAverage_translate (f : S → ℂ) {t : S} (ht : t ∈ F) :
    subgroupAverage F (fun s ↦ f (s + t)) = subgroupAverage F f := by
  let _ := Fintype.ofFinite F
  have h1 : ∑ h : F, f (h + t) = ∑ h : F, f h := Fintype.sum_equiv (Equiv.addRight (⟨t, ht⟩ : F))
    (fun h : F ↦ f (h + t)) (fun h : F ↦ f h) fun h ↦ rfl
  exact congrArg (fun z ↦ (Nat.card F : ℂ)⁻¹ * z) h1

/-- [Every torsion abelian group](hyp:hS) [has an invariant mean](goal): the limit along an
ultrafilter of the averages over finite subgroups. -/
theorem exists_invariantMean (hS : IsAddTorsion S) :
    ∃ m : (S → ℂ) → ℂ, IsInvariantMean m := by
  classical
  have hfin (T : Finset S) : Finite (AddSubgroup.closure (T : Set S)) := by
    have : AddGroup.FG (AddSubgroup.closure (T : Set S)) :=
      (AddGroup.fg_iff_addSubgroup_fg _).mpr ⟨T, rfl⟩
    exact AddCommGroup.finite_of_fg_isAddTorsion _ (hS.addSubgroup _)
  obtain ⟨avg, havg⟩ : ∃ avg : Finset S → (S → ℂ) → ℂ, ∀ T f,
      avg T f = subgroupAverage (AddSubgroup.closure (T : Set S)) f := ⟨_, fun _ _ ↦ rfl⟩
  let U : Ultrafilter (Finset S) := Ultrafilter.of atTop
  have hU : (U : Filter (Finset S)) ≤ atTop := Ultrafilter.of_le atTop
  have hlim (f : S → ℂ) : ∃ t, (∃ C, ∀ s, ‖f s‖ ≤ C) → Tendsto (fun T ↦ avg T f) U (𝓝 t) := by
    by_cases hf : ∃ C, ∀ s, ‖f s‖ ≤ C
    · obtain ⟨C, hC⟩ := hf
      obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
        (U.map fun T ↦ avg T f) (by
          rw [le_principal_iff, Ultrafilter.coe_map, mem_map]
          exact Eventually.of_forall fun T ↦
            (mem_closedBall_zero_iff.mpr
              ((congrArg norm (havg T f)).trans_le (norm_subgroupAverage_le _ hC)) :
              avg T f ∈ Metric.closedBall (0 : ℂ) C))
      exact ⟨t, fun _ ↦ ht⟩
    · exact ⟨0, fun h ↦ absurd h hf⟩
  choose m hm using hlim
  refine ⟨m, fun f g hf hg ↦ ?_, fun c f hf ↦ ?_, fun f hf ↦ ?_, fun f t hf ↦ ?_,
    fun f C hC ↦ ?_, fun f a hf ha ↦ ?_⟩
  · refine tendsto_nhds_unique (hm _ ?_) (((hm f hf).add (hm g hg)).congr fun T ↦ ?_)
    · obtain ⟨C, hC⟩ := hf
      obtain ⟨D, hD⟩ := hg
      exact ⟨C + D, fun s ↦ (norm_add_le _ _).trans (add_le_add (hC s) (hD s))⟩
    · rw [havg, havg, havg, subgroupAverage_add]
  · refine tendsto_nhds_unique (hm _ ?_) (((hm f hf).const_mul c).congr fun T ↦ ?_)
    · obtain ⟨C, hC⟩ := hf
      exact ⟨‖c‖ * C, fun s ↦ by rw [norm_mul]; gcongr; exact hC s⟩
    · rw [havg, havg, subgroupAverage_mul]
  · refine tendsto_nhds_unique (hm _ ?_)
      (((Complex.continuous_conj.tendsto _).comp (hm f hf)).congr fun T ↦ ?_)
    · simpa using hf
    · rw [Function.comp_apply, havg, havg, subgroupAverage_conj]
  · refine tendsto_nhds_unique (hm _ ?_) ((hm f hf).congr' ?_)
    · obtain ⟨C, hC⟩ := hf
      exact ⟨C, fun s ↦ hC _⟩
    · filter_upwards [hU (eventually_ge_atTop {t})] with T hT
      have ht : t ∈ AddSubgroup.closure (T : Set S) :=
        AddSubgroup.subset_closure (by simpa using hT)
      rw [havg, havg, subgroupAverage_translate _ f ht]
  · exact le_of_tendsto (hm f ⟨C, hC⟩).norm (.of_forall fun T ↦
      (congrArg norm (havg T f)).trans_le (norm_subgroupAverage_le _ hC))
  · exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hm f hf))
      (.of_forall fun T ↦
        (le_re_subgroupAverage _ ha).trans_eq (congrArg Complex.re (havg T f)).symm)

end Mean

section Renorming

/-- The [renormed space](goal) is a copy of a Hilbert space on which another inner product is to be
installed. -/
def Renormed (H : Type v) : Type v := H

/-- [The renormed space has the addition of the original space](goal). -/
instance {H : Type v} [h : AddCommGroup H] : AddCommGroup (Renormed H) := h

/-- [The renormed space has the scalar multiplication of the original space](goal). -/
instance {H : Type v} [AddCommGroup H] [m : Module ℂ H] : Module ℂ (Renormed H) := m

variable {S : Type u} [AddCommGroup S] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- For [a uniformly bounded representation](hyp:π,hπ) of [a torsion abelian group](hyp:hS) on
[a complete complex Hilbert space](hyp:H), [there is an equivalent Hilbert space structure for
which the representation is isometric](goal). -/
theorem exists_unitarization [CompleteSpace H] (hS : IsAddTorsion S)
    (π : S → H →L[ℂ] H) (hπ0 : ∀ x, π 0 x = x) (hπadd : ∀ s t x, π (s + t) x = π s (π t x))
    {M : ℝ} (hπ : ∀ s x, ‖π s x‖ ≤ M * ‖x‖) :
    ∃ (H' : Type v) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H')
      (_ : CompleteSpace H') (e : H ≃L[ℂ] H'), ∀ s x, ‖e (π s x)‖ = ‖e x‖ := by
  obtain ⟨m, hm⟩ := exists_invariantMean hS
  obtain ⟨M, hM0, hπ⟩ : ∃ M : ℝ, 0 < M ∧ ∀ s x, ‖π s x‖ ≤ M * ‖x‖ :=
    ⟨max M 1, by positivity, fun s x ↦ (hπ s x).trans (by gcongr; exact le_max_left _ _)⟩
  have hinv (s : S) (x : H) : ‖x‖ ≤ M * ‖π s x‖ := by
    have h := hπ (-s) (π s x)
    rwa [← hπadd, neg_add_cancel, hπ0] at h
  have hb (x y : H) (s : S) : ‖⟪π s x, π s y⟫_ℂ‖ ≤ M ^ 2 * ‖x‖ * ‖y‖ :=
    calc ‖⟪π s x, π s y⟫_ℂ‖ ≤ ‖π s x‖ * ‖π s y‖ := norm_inner_le_norm _ _
      _ ≤ (M * ‖x‖) * (M * ‖y‖) := by gcongr <;> exact hπ _ _
      _ = M ^ 2 * ‖x‖ * ‖y‖ := by ring
  let B (x y : H) : ℂ := m fun s ↦ ⟪π s x, π s y⟫_ℂ
  have hBn (x y : H) : ‖B x y‖ ≤ M ^ 2 * ‖x‖ * ‖y‖ := hm.norm_le _ _ (hb x y)
  have hBre (x : H) : ‖x‖ ^ 2 / M ^ 2 ≤ (B x x).re := by
    refine hm.le_re _ _ ⟨_, hb x x⟩ fun s ↦ ?_
    rw [inner_self_eq_norm_sq_to_K, div_le_iff₀ (by positivity)]
    have h := hinv s x
    norm_cast
    calc ‖x‖ ^ 2 ≤ (M * ‖π s x‖) ^ 2 := by gcongr
      _ = ‖π s x‖ ^ 2 * M ^ 2 := by ring
  have hBconj (x y : H) : conj (B y x) = B x y := by
    rw [← hm.map_conj _ ⟨_, hb y x⟩]
    exact congrArg m (funext fun s ↦ inner_conj_symm _ _)
  have hBadd (x y z : H) : B (x + y) z = B x z + B y z := by
    rw [← hm.map_add _ _ ⟨_, hb x z⟩ ⟨_, hb y z⟩]
    exact congrArg m (funext fun s ↦ by rw [map_add, inner_add_left])
  have hBsmul (x y : H) (c : ℂ) : B (c • x) y = conj c * B x y := by
    rw [← hm.map_mul _ _ ⟨_, hb x y⟩]
    exact congrArg m (funext fun s ↦ by rw [map_smul, inner_smul_left])
  have hBdef (x : H) (hx : B x x = 0) : x = 0 := by
    have h := hBre x
    rw [hx, Complex.zero_re] at h
    have h1 : ‖x‖ ^ 2 ≤ 0 := by
      by_contra h2
      rw [not_le] at h2
      exact absurd h (not_le.mpr (by positivity))
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (by positivity)))
  let core : InnerProductSpace.Core ℂ (Renormed H) :=
    { inner := B
      conj_inner_symm := hBconj
      re_inner_nonneg := fun x ↦ (by positivity : (0 : ℝ) ≤ _).trans (hBre x)
      add_left := hBadd
      smul_left := hBsmul
      definite := hBdef }
  let iN : NormedAddCommGroup (Renormed H) := core.toNormedAddCommGroup
  let iI : InnerProductSpace ℂ (Renormed H) := InnerProductSpace.ofCore core.toCore
  let e₀ : H ≃ₗ[ℂ] Renormed H := LinearEquiv.refl ℂ H
  have hsq (x : H) : ‖e₀ x‖ ^ 2 = (B x x).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  have hle (x : H) : ‖e₀ x‖ ≤ M * ‖x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hsq]
    refine (Complex.re_le_norm _).trans ((hBn x x).trans_eq (by ring))
  have hge (x : H) : ‖x‖ ≤ M * ‖e₀ x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hsq, ← div_le_iff₀' (by positivity)]
    exact hBre x
  let e : H ≃L[ℂ] Renormed H := e₀.toContinuousLinearEquivOfBounds M M hle fun y ↦ by
    have := hge (e₀.symm y)
    rwa [e₀.apply_symm_apply] at this
  refine ⟨Renormed H, iN, iI, ?_, e, fun s x ↦ ?_⟩
  · exact (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).mp inferInstance
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖e₀ (π s x)‖ ^ 2 = ‖e₀ x‖ ^ 2
    rw [hsq, hsq]
    congr 1
    refine Eq.trans ?_ (hm.translate _ s ⟨_, hb x x⟩)
    exact congrArg m (funext fun t ↦ by rw [hπadd])

end Renorming

section Baire

variable {G : Type u} [NormedAddCommGroup G] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- [A weakly continuous representation](hyp:hρ) of [a completely metrizable group](hyp:hG) by
bounded operators [is uniformly bounded in a neighbourhood of zero](goal). -/
theorem exists_locally_bounded (hG : IsCompletelyMetrizableSpace G)
    (ρ : Multiplicative G →* (H ≃L[ℂ] H))
    (hρ : Continuous fun g : G ↦
      ContinuousLinearMapWOT.ofCLM (ρ (Multiplicative.ofAdd g)).toContinuousLinearMap) :
    ∃ δ > (0 : ℝ), ∃ M : ℝ, 0 ≤ M ∧ ∀ g : G, ‖g‖ < δ →
      ∀ x, ‖ρ (Multiplicative.ofAdd g) x‖ ≤ M * ‖x‖ := by
  let A (n : ℕ) : Set G := {g | ∀ x y : H, ‖⟪y, ρ (Multiplicative.ofAdd g) x⟫_ℂ‖ ≤ n * ‖x‖ * ‖y‖}
  have hA (n : ℕ) : IsClosed (A n) := by
    have hc (x y : H) : Continuous fun g : G ↦ ⟪y, ρ (Multiplicative.ofAdd g) x⟫_ℂ :=
      ContinuousLinearMapWOT.continuous_inner_apply hρ x y
    simp only [A, Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le (hc x y).norm continuous_const
  have hcover : ⋃ n, A n = Set.univ := by
    refine Set.eq_univ_of_forall fun g ↦ Set.mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖(ρ (Multiplicative.ofAdd g)).toContinuousLinearMap‖
    refine ⟨n, fun x y ↦ (norm_inner_le_norm _ _).trans ?_⟩
    rw [mul_comm]
    gcongr
    exact ((ρ (Multiplicative.ofAdd g)).toContinuousLinearMap.le_opNorm x).trans (by gcongr)
  obtain ⟨n, g₀, hg₀⟩ := nonempty_interior_of_iUnion_of_closed hA hcover
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior g₀ hg₀
  have hbd (g : G) (hg : g ∈ A n) (x : H) : ‖ρ (Multiplicative.ofAdd g) x‖ ≤ n * ‖x‖ := by
    have h := hg x (ρ (Multiplicative.ofAdd g) x)
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at h
    by_cases h0 : ‖ρ (Multiplicative.ofAdd g) x‖ = 0
    · rw [h0]
      positivity
    · exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  let K : ℝ := ‖(ρ (Multiplicative.ofAdd (-g₀))).toContinuousLinearMap‖
  refine ⟨δ, hδ, K * n, by positivity, fun g hg x ↦ ?_⟩
  have hmem : g₀ + g ∈ A n := interior_subset (hball (by simpa [dist_eq_norm] using hg))
  have heq : ρ (Multiplicative.ofAdd g) x =
      ρ (Multiplicative.ofAdd (-g₀)) (ρ (Multiplicative.ofAdd (g₀ + g)) x) := by
    change _ = (ρ (Multiplicative.ofAdd (-g₀)) * ρ (Multiplicative.ofAdd (g₀ + g))) x
    rw [← map_mul, ← ofAdd_add, neg_add_cancel_left]
  rw [heq, mul_assoc]
  refine ((ρ (Multiplicative.ofAdd (-g₀))).toContinuousLinearMap.le_opNorm _).trans ?_
  gcongr
  exact hbd _ hmem x

end Baire

end Papers.NiemiecUniversalGroups260925151v1
