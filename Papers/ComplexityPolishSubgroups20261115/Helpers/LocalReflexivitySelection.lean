module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Selections from the bidual

This file proves a form of Helly's theorem: finitely many exact linear conditions and one norm
estimate that hold for a bidual vector also hold, with an arbitrarily small loss in the estimate,
for a vector of the space. It is applied to replace finitely many bidual vectors, linearly
independent modulo the space, by vectors of the space with the same values at finitely many
functionals, and with a bound for the differences by the distance to the space. This is the part of
the principle of local reflexivity that the Davis–Johnson construction needs.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LocalReflexivity

open Set Topology

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

section Helly

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Finitely many functionals take at some vector the values that a bidual vector gives them. -/
theorem exists_eq_on_finset (Φ : StrongDual ℝ (StrongDual ℝ E)) (A : Finset (StrongDual ℝ E)) :
    ∃ x : E, ∀ f ∈ A, f x = Φ f := by
  classical
  let ρ : E →ₗ[ℝ] (A → ℝ) := LinearMap.pi fun f ↦ (f.val : E →L[ℝ] ℝ).toLinearMap
  let v : A → ℝ := fun f ↦ Φ f.val
  have hv : v ∈ LinearMap.range ρ := by
    by_contra hv
    obtain ⟨l, hl, hker⟩ := Submodule.exists_le_ker_of_notMem hv
    have hexp (w : A → ℝ) : l w = ∑ f : A, w f * l (Pi.single f 1) := by
      conv_lhs => rw [← Finset.univ_sum_single w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have h1 : Pi.single f (w f) = w f • (Pi.single f 1 : A → ℝ) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h1, map_smul, smul_eq_mul]
    have hzero : ∑ f : A, l (Pi.single f 1) • f.val = 0 := by
      ext x
      have h1 : l (ρ x) = 0 := hker ⟨x, rfl⟩
      rw [hexp] at h1
      rw [zero_apply, ← h1, sum_apply]
      exact Finset.sum_congr rfl fun f _ ↦ mul_comm _ _
    apply hl
    have h2 := congrArg Φ hzero
    rw [map_zero, map_sum] at h2
    rw [hexp, ← h2]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨x, hx⟩ := hv
  exact ⟨x, fun f hf ↦ congrFun hx ⟨f, hf⟩⟩

/-- A vector whose distance to every element of a subspace is at least `r` is detected by a
functional of norm at most one that vanishes on the subspace. -/
theorem exists_functional_of_le_norm_sub (P : Submodule ℝ Y) (v : Y) {r : ℝ}
    (hr : ∀ p ∈ P, r ≤ ‖v - p‖) :
    ∃ ψ : StrongDual ℝ Y, ‖ψ‖ ≤ 1 ∧ (∀ p ∈ P, ψ p = 0) ∧ r ≤ ψ v := by
  let Q : Submodule ℝ Y := P.topologicalClosure
  have hQ : IsClosed (Q : Set Y) := P.isClosed_topologicalClosure
  obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' ℝ (Submodule.Quotient.mk (p := Q) v)
  have hmk (y : Y) : ‖(Submodule.Quotient.mk y : Y ⧸ Q)‖ ≤ ‖y‖ := Submodule.Quotient.norm_mk_le Q y
  refine ⟨g.comp Q.mkQL, ?_, fun p hp ↦ ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    exact (g.le_of_opNorm_le hg _).trans (mul_le_mul_of_nonneg_left (hmk y) zero_le_one)
  · have h1 : (Submodule.Quotient.mk p : Y ⧸ Q) = 0 :=
      (Submodule.Quotient.mk_eq_zero Q).mpr (P.le_topologicalClosure hp)
    change g (Submodule.Quotient.mk p) = 0
    rw [h1, map_zero]
  · change r ≤ g (Submodule.Quotient.mk v)
    rw [hgv]
    change r ≤ ‖(Submodule.Quotient.mk v : Y ⧸ Q)‖
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨m, hm, hmn⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk (p := Q) v)
      (half_pos hε)
    have hmem : v - m ∈ closure (P : Set Y) := by
      have h1 : v - m ∈ Q := (Submodule.Quotient.eq Q).mp hm.symm
      exact h1
    obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.mp hmem (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hd
    have h2 := hr p hp
    have h3 : v - p = m + (v - m - p) := by abel
    rw [h3] at h2
    have h4 := norm_add_le m (v - m - p)
    linarith

/-- Helly's theorem with exact conditions at finitely many functionals. -/
theorem exists_approx_of_bidual (T : E →L[ℝ] Y) (y : Y) (Φ : StrongDual ℝ (StrongDual ℝ E))
    (A : Finset (StrongDual ℝ E)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ ψ : StrongDual ℝ Y, |Φ (ψ.comp T) - ψ y| ≤ r * ‖ψ‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, (∀ f ∈ A, f x = Φ f) ∧ ‖T x - y‖ < r + ε := by
  obtain ⟨x₀, hx₀⟩ := exists_eq_on_finset Φ A
  let N : Submodule ℝ E := ⨅ f : A, LinearMap.ker (f.val : E →L[ℝ] ℝ).toLinearMap
  have hN {k : E} (hk : k ∈ N) (f : StrongDual ℝ E) (hf : f ∈ A) : f k = 0 :=
    (Submodule.mem_iInf _).mp hk ⟨f, hf⟩
  by_contra! hno
  have hfar : ∀ p ∈ N.map T.toLinearMap, r + ε ≤ ‖(T x₀ - y) - p‖ := by
    rintro p ⟨k, hk, rfl⟩
    have h1 := hno (x₀ - k) fun f hf ↦ by rw [map_sub, hN hk f hf, sub_zero, hx₀ f hf]
    rw [map_sub] at h1
    have h2 : T x₀ - T k - y = T x₀ - y - T k := by abel
    rw [h2] at h1
    exact h1
  obtain ⟨ψ, hψ, hψN, hψv⟩ := exists_functional_of_le_norm_sub (N.map T.toLinearMap) (T x₀ - y) hfar
  have hspan : (ψ.comp T).toLinearMap ∈
      Submodule.span ℝ (range fun f : A ↦ (f.val : E →L[ℝ] ℝ).toLinearMap) := by
    apply mem_span_of_iInf_ker_le_ker
    intro k hk
    exact hψN (T k) ⟨k, hk, rfl⟩
  have hval : Φ (ψ.comp T) = ψ (T x₀) := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
    have h1 : ψ.comp T = ∑ f : A, c f • f.val := by
      ext x
      have h2 := congrArg (fun L : E →ₗ[ℝ] ℝ ↦ L x) hc
      refine h2.symm.trans ?_
      rw [LinearMap.sum_apply, sum_apply]
      rfl
    have h2 : ψ (T x₀) = (ψ.comp T) x₀ := rfl
    rw [h2, h1, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [map_smul, smul_apply, hx₀ f.val f.property]
  have h1 := h ψ
  rw [hval, ← map_sub] at h1
  have h2 := (le_abs_self _).trans h1
  have h3 : r * ‖ψ‖ ≤ r := mul_le_of_le_one_right hr hψ
  linarith

end Helly

section FiniteProduct

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The norms of the restrictions of a functional to the factors of a finite supremum product add
up to at most its norm. -/
theorem sum_norm_comp_single_le (ψ : StrongDual ℝ (ι → X)) :
    ∑ i, ‖ψ.comp (ContinuousLinearMap.single ℝ (fun _ : ι ↦ X) i)‖ ≤ ‖ψ‖ := by
  let q (i : ι) : StrongDual ℝ X := ψ.comp (ContinuousLinearMap.single ℝ (fun _ : ι ↦ X) i)
  have hstep (δ : ℝ) (hδ : 0 < δ) : ∑ i, ‖q i‖ ≤ ‖ψ‖ + Fintype.card ι * δ := by
    have hex (i : ι) : ∃ u : X, ‖u‖ ≤ 1 ∧ ‖q i‖ - δ ≤ q i u := by
      obtain ⟨u, hu, hlt⟩ := (q i).exists_lt_apply_of_lt_opNorm (sub_lt_self ‖q i‖ hδ)
      rw [Real.norm_eq_abs] at hlt
      rcases le_total 0 (q i u) with h | h
      · rw [abs_of_nonneg h] at hlt
        exact ⟨u, hu.le, hlt.le⟩
      · rw [abs_of_nonpos h, ← map_neg] at hlt
        exact ⟨-u, by rw [norm_neg]; exact hu.le, hlt.le⟩
    choose u hu hqu using hex
    have h1 : ψ u = ∑ i, q i (u i) := by
      conv_lhs => rw [← Finset.univ_sum_single u]
      rw [map_sum]
      rfl
    have h2 : ψ u ≤ ‖ψ‖ := by
      refine (le_abs_self _).trans ((ψ.le_opNorm u).trans ?_)
      exact mul_le_of_le_one_right (norm_nonneg _)
        ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hu)
    have h3 : ∑ i, (‖q i‖ - δ) ≤ ∑ i, q i (u i) := Finset.sum_le_sum fun i _ ↦ hqu i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hc : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  refine (hstep (ε / (Fintype.card ι + 1)) (div_pos hε hc)).trans ?_
  gcongr
  rw [mul_div_assoc', div_le_iff₀ hc]
  nlinarith

end FiniteProduct

section Selection

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

local notation "J" => NormedSpace.inclusionInDoubleDual ℝ X

theorem isClosed_range_inclusionInDoubleDual :
    IsClosed ((LinearMap.range (J).toLinearMap : Submodule ℝ _) :
      Set (StrongDual ℝ (StrongDual ℝ X))) := by
  have h := (NormedSpace.inclusionInDoubleDualLi (E := X) ℝ).isometry.isClosedEmbedding
  exact h.isClosed_range

/-- Finitely many bidual vectors, linearly independent modulo the space, can be replaced by
vectors of the space with the same values at finitely many functionals. The differences are
controlled by the distance to the space, uniformly over all linear combinations. -/
theorem exists_selection {n : ℕ} (F : Fin n → StrongDual ℝ (StrongDual ℝ X))
    (hF : ∀ (c : Fin n → ℝ) (x : X), ∑ j, c j • F j = J x → c = 0)
    (A : Finset (StrongDual ℝ X)) :
    ∃ σ : Fin n → X, (∀ f ∈ A, ∀ j, f (σ j) = F j f) ∧
      ∀ (c : Fin n → ℝ) (x : X),
        ‖∑ j, c j • (J (σ j) - F j)‖ ≤ 10 * ‖∑ j, c j • F j - J x‖ := by
  classical
  let R : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := LinearMap.range (J).toLinearMap
  have hR : IsClosed (R : Set (StrongDual ℝ (StrongDual ℝ X))) :=
    isClosed_range_inclusionInDoubleDual
  let comb : (Fin n → ℝ) →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ X) := Fintype.linearCombination ℝ F
  have hcomb (c : Fin n → ℝ) : comb c = ∑ j, c j • F j := rfl
  let L : (Fin n → ℝ) →ₗ[ℝ] (StrongDual ℝ (StrongDual ℝ X) ⧸ R) := R.mkQ.comp comb
  have hLker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h1 : comb c ∈ R := (Submodule.Quotient.mk_eq_zero R).mp hc
    obtain ⟨x, hx⟩ := h1
    exact hF c x hx.symm
  have hLle (c : Fin n → ℝ) (x : X) : ‖L c‖ ≤ ‖∑ j, c j • F j - J x‖ := by
    have h1 : L c = Submodule.Quotient.mk (p := R) (∑ j, c j • F j - J x) := by
      change Submodule.Quotient.mk (comb c) = _
      rw [Submodule.Quotient.eq, hcomb, sub_sub_cancel]
      exact ⟨x, rfl⟩
    rw [h1]
    exact Submodule.Quotient.norm_mk_le R _
  have hLcont : Continuous L := L.continuous_of_finiteDimensional
  let S : Set (Fin n → ℝ) := {c | ‖L c‖ = 1}
  have hScomp : IsCompact S := by
    obtain ⟨K, -, hK⟩ := L.exists_antilipschitzWith hLker
    refine (isCompact_closedBall (0 : Fin n → ℝ) K).of_isClosed_subset
      (isClosed_eq hLcont.norm continuous_const) fun c hc ↦ ?_
    have h1 := hK.le_mul_dist c 0
    rw [map_zero, dist_zero_right (L c), show ‖L c‖ = 1 from hc, mul_one] at h1
    exact h1
  obtain ⟨D, hDS, hcover⟩ := hScomp.elim_nhds_subcover (fun d ↦ {c | ‖L (c - d)‖ < 1 / 2})
    fun d _ ↦ by
      refine (isOpen_lt (hLcont.comp (continuous_id.sub continuous_const)).norm
        continuous_const).mem_nhds ?_
      change ‖L (d - d)‖ < 1 / 2
      rw [sub_self, map_zero, norm_zero]
      norm_num
  have hlift (d : D) : ∃ x : X, ‖∑ j, d.val j • F j - J x‖ ≤ 2 := by
    obtain ⟨m, hm, hmn⟩ := Submodule.Quotient.norm_mk_lt (L d.val) one_pos
    have h1 : comb d.val - m ∈ R := (Submodule.Quotient.eq R).mp hm.symm
    obtain ⟨x, hx⟩ := h1
    refine ⟨x, ?_⟩
    have h2 : ∑ j, d.val j • F j - J x = m := by
      have h3 : J x = comb d.val - m := hx
      rw [h3, hcomb, sub_sub_cancel]
    rw [h2]
    have h3 : ‖L d.val‖ = 1 := hDS d.val d.property
    rw [h3] at hmn
    linarith
  choose x hx using hlift
  let T : (Fin n → X) →L[ℝ] (D → X) := ContinuousLinearMap.pi fun d ↦
    ∑ j, d.val j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ X) j
  have hT (σ : Fin n → X) (d : D) : T σ d = ∑ j, d.val j • σ j := by
    change (∑ j, d.val j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ X) j) σ = _
    rw [sum_apply]
    rfl
  let Φ : StrongDual ℝ (StrongDual ℝ (Fin n → X)) := ∑ j, (F j).comp
    (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ X) j))
  have hΦ (ψ : StrongDual ℝ (Fin n → X)) :
      Φ ψ = ∑ j, F j (ψ.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ X) j)) := by
    change (∑ j, (F j).comp (ContinuousLinearMap.precomp ℝ _)) ψ = _
    rw [sum_apply]
    rfl
  let A' : Finset (StrongDual ℝ (Fin n → X)) := (A ×ˢ Finset.univ).image fun p ↦
    p.1.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ X) p.2)
  have hbound (ψ : StrongDual ℝ (D → X)) : |Φ (ψ.comp T) - ψ x| ≤ 2 * ‖ψ‖ := by
    let q (d : D) : StrongDual ℝ X := ψ.comp (ContinuousLinearMap.single ℝ (fun _ : D ↦ X) d)
    have hψ (y : D → X) : ψ y = ∑ d, q d (y d) := by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      rfl
    have h1 : Φ (ψ.comp T) = ∑ d, (∑ j, d.val j • F j) (q d) := by
      rw [hΦ]
      have h2 (j : Fin n) : (ψ.comp T).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ X) j) =
          ∑ d : D, d.val j • q d := by
        ext z
        change ψ (T (Pi.single j z)) = _
        rw [hψ, sum_apply]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hT, Finset.sum_eq_single j]
        · rw [Pi.single_eq_same, map_smul, smul_apply]
        · intro i _ hij
          rw [Pi.single_eq_of_ne hij, smul_zero]
        · intro h
          exact absurd (Finset.mem_univ j) h
      simp only [h2, map_sum, map_smul, sum_apply, smul_apply]
      exact Finset.sum_comm
    rw [h1, hψ, ← Finset.sum_sub_distrib]
    calc |∑ d, ((∑ j, d.val j • F j) (q d) - q d (x d))|
        ≤ ∑ d, |(∑ j, d.val j • F j) (q d) - q d (x d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d, 2 * ‖q d‖ := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          have h3 : (∑ j, d.val j • F j) (q d) - q d (x d) =
              (∑ j, d.val j • F j - J (x d)) (q d) := rfl
          rw [h3]
          exact ContinuousLinearMap.le_of_opNorm_le _ (hx d) _
      _ = 2 * ∑ d, ‖q d‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ‖ψ‖ := mul_le_mul_of_nonneg_left (sum_norm_comp_single_le ψ) zero_le_two
  obtain ⟨σ, hσA, hσ⟩ := exists_approx_of_bidual T x Φ A' zero_le_two hbound one_pos
  let Λ : (Fin n → ℝ) →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    Fintype.linearCombination ℝ fun j ↦ J (σ j) - F j
  have hΛ (c : Fin n → ℝ) : Λ c = ∑ j, c j • (J (σ j) - F j) := rfl
  have hΛD (d : Fin n → ℝ) (hd : d ∈ D) : ‖Λ d‖ ≤ 5 := by
    have h1 : Λ d = J (∑ j, d j • σ j - x ⟨d, hd⟩) - (∑ j, d j • F j - J (x ⟨d, hd⟩)) := by
      rw [hΛ, map_sub, map_sum]
      simp only [smul_sub, Finset.sum_sub_distrib, map_smul]
      abel
    have h2 : ‖∑ j, d j • σ j - x ⟨d, hd⟩‖ ≤ 3 := by
      have h3 := (norm_le_pi_norm (T σ - x) ⟨d, hd⟩).trans hσ.le
      rw [Pi.sub_apply, hT] at h3
      linarith
    rw [h1]
    have h4 := norm_sub_le (J (∑ j, d j • σ j - x ⟨d, hd⟩)) (∑ j, d j • F j - J (x ⟨d, hd⟩))
    have h5 := NormedSpace.double_dual_bound ℝ X (∑ j, d j • σ j - x ⟨d, hd⟩)
    have h6 := hx ⟨d, hd⟩
    linarith
  have hhom (c : Fin n → ℝ) (m : ℝ) (hm : ∀ s ∈ S, ‖Λ s‖ ≤ m) : ‖Λ c‖ ≤ m * ‖L c‖ := by
    by_cases hc : L c = 0
    · have h1 : c = 0 := by
        have h2 : c ∈ LinearMap.ker L := hc
        rw [hLker] at h2
        exact h2
      rw [h1, map_zero, map_zero, norm_zero, norm_zero, mul_zero]
    · have hpos : 0 < ‖L c‖ := norm_pos_iff.mpr hc
      have h1 : ‖L c‖⁻¹ • c ∈ S := by
        change ‖L (‖L c‖⁻¹ • c)‖ = 1
        rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have h2 := hm _ h1
      rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hpos, mul_comm] at h2
      exact h2
  have hS10 : ∀ s ∈ S, ‖Λ s‖ ≤ 10 := by
    intro s hs
    obtain ⟨s₀, hs₀, hmax⟩ := hScomp.exists_isMaxOn ⟨s, hs⟩
      (Λ.continuous_of_finiteDimensional.norm).continuousOn
    have hm : ∀ t ∈ S, ‖Λ t‖ ≤ ‖Λ s₀‖ := fun t ht ↦ hmax ht
    obtain ⟨d, hd, hsd⟩ := mem_iUnion₂.mp (hcover hs₀)
    have h1 := hhom (s₀ - d) _ hm
    have h2 : ‖L (s₀ - d)‖ < 1 / 2 := hsd
    have h3 := norm_add_le (Λ (s₀ - d)) (Λ d)
    rw [← map_add, sub_add_cancel] at h3
    have h4 := hΛD d hd
    have h5 : ‖Λ s₀‖ * ‖L (s₀ - d)‖ ≤ ‖Λ s₀‖ * (1 / 2) :=
      mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
    have h6 := hm s hs
    linarith
  refine ⟨σ, fun f hf j ↦ ?_, fun c z ↦ ?_⟩
  · have h1 := hσA (f.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ X) j))
      (Finset.mem_image.mpr ⟨(f, j), Finset.mem_product.mpr ⟨hf, Finset.mem_univ _⟩, rfl⟩)
    refine h1.trans ?_
    rw [hΦ, Finset.sum_eq_single j]
    · congr 1
      ext z
      change f ((Pi.single j z : Fin n → X) j) = f z
      rw [Pi.single_eq_same]
    · intro i _ hij
      have h2 : (f.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ X) j)).comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ X) i) = 0 := by
        ext z
        change f ((Pi.single i z : Fin n → X) j) = 0
        rw [Pi.single_eq_of_ne (Ne.symm hij), map_zero]
      rw [h2, map_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · exact (hhom c 10 hS10).trans (mul_le_mul_of_nonneg_left (hLle c z) (by norm_num))

end Selection

section Norming

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A finite-dimensional space of functionals is normed, up to the factor two, by finitely many
vectors. -/
theorem exists_finset_norming (W : Submodule ℝ (StrongDual ℝ X)) [FiniteDimensional ℝ W] :
    ∃ A : Finset X, ∀ w ∈ W, ∀ M : ℝ, 0 ≤ M → (∀ x ∈ A, |w x| ≤ M * ‖x‖) → ‖w‖ ≤ 2 * M := by
  classical
  have hcomp : IsCompact (Metric.sphere (0 : W) 1) := isCompact_sphere 0 1
  have hex (w : W) : ∃ x : X, ‖w‖ = 1 → ‖x‖ < 1 ∧ 1 / 2 < |w.val x| := by
    by_cases hw : ‖w‖ = 1
    · obtain ⟨x, hx, hlt⟩ := w.val.exists_lt_apply_of_lt_opNorm (r := 1 / 2) (by
        rw [show ‖w.val‖ = 1 from hw]
        norm_num)
      exact ⟨x, fun _ ↦ ⟨hx, hlt⟩⟩
    · exact ⟨0, fun h ↦ absurd h hw⟩
  choose x hx using hex
  have hsph (d : W) (hd : d ∈ Metric.sphere (0 : W) 1) : ‖d‖ = 1 := by
    rw [mem_sphere_iff_norm, sub_zero] at hd
    exact hd
  have hcont (z : X) : Continuous fun w : W ↦ |w.val z| :=
    ((ContinuousLinearMap.apply ℝ ℝ z).continuous.comp continuous_subtype_val).abs
  obtain ⟨D, hD, hcover⟩ := hcomp.elim_nhds_subcover (fun d ↦ {w : W | 1 / 2 < |w.val (x d)|})
    fun d hd ↦ (isOpen_lt continuous_const (hcont (x d))).mem_nhds
      (hx d (hsph d hd)).2
  refine ⟨D.image x, fun w hw M hM hbound ↦ ?_⟩
  by_cases hzero : w = 0
  · rw [hzero, norm_zero]
    positivity
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hzero
  let w₁ : W := ‖w‖⁻¹ • ⟨w, hw⟩
  have hw₁ : ‖w₁‖ = 1 := by
    change ‖‖w‖⁻¹ • w‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  obtain ⟨d, hd, hdw⟩ := mem_iUnion₂.mp (hcover (show w₁ ∈ Metric.sphere (0 : W) 1 by
    rw [mem_sphere_iff_norm, sub_zero]
    exact hw₁))
  have h1 : 1 / 2 < |‖w‖⁻¹ * w (x d)| := hdw
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_eq_div, lt_div_iff₀ hpos] at h1
  have h2 := hbound (x d) (Finset.mem_image_of_mem x hd)
  have h3 : M * ‖x d‖ ≤ M :=
    mul_le_of_le_one_right hM (hx d (hsph d (hD d hd))).1.le
  linarith

end Norming

end Papers.ComplexityPolishSubgroups20261115.LocalReflexivity

#print axioms Papers.ComplexityPolishSubgroups20261115.LocalReflexivity.exists_selection
#print axioms Papers.ComplexityPolishSubgroups20261115.LocalReflexivity.exists_finset_norming
