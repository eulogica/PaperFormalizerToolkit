module

public import Papers.PedersenFellMooreRanks.Helpers.BoundedCommutators
public import Papers.PedersenFellMooreRanks.Helpers.MooreFrame
public import Papers.PedersenFellMooreRanks.Helpers.RegularRepresentation
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Trace

/-!
# Counting conjugates in Moore groups

Let G be a locally compact group whose irreducible unitary representations have finite dimension.
The traces of the representations near a representation π₀ of locally maximal dimension n that is
weakly contained in the regular representation λ are, up to a small error, coefficients of λ: for
suitable elements b_ij of the group C*-algebra the operator E(g) = ∑ λ(b_ij)λ(g)λ(b_ij)* is close to
the multiplication by the trace of g on a vector ξ. There are three consequences.

* E(g)ξ hardly changes when g is replaced by a conjugate. Since the coefficients of λ vanish at
  infinity, the elements g with many conjugates that are far apart have small E(g)ξ.
* Among n² + 1 unitary operators on a space of dimension n there are two different ones, S and T,
  such that the trace of S⁻¹T has modulus at least 1/n. So among n² + 1 elements of G there are two
  different ones, x and y, such that x⁻¹y has a bounded number of conjugates far apart.
* The elements near 1 have a trace close to n, and so have all their conjugates. So 1 has a compact
  neighbourhood that is invariant under conjugation.
-/

@[expose] public section

universe u v w

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology
open scoped InnerProductSpace CStarAlgebra Pointwise

section Trace

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
/-- For [an orthonormal basis (uᵢ)](hyp:u) and [an operator T](hyp:T), [the sum of the operators
e_ij T e_ji, where e_ij are the matrix units, is the trace of T times the identity](goal). -/
lemma sum_inner_smul_eq_trace_smul {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℂ E)
    (T : E →ₗ[ℂ] E) (v : E) :
    ∑ i, ∑ j, ⟪u j, T (⟪u i, v⟫_ℂ • u j)⟫_ℂ • u i = LinearMap.trace ℂ E T • v := by
  have h1 (i : ι) : ∑ j, ⟪u j, T (⟪u i, v⟫_ℂ • u j)⟫_ℂ • u i =
      LinearMap.trace ℂ E T • ⟪u i, v⟫_ℂ • u i := by
    rw [← Finset.sum_smul, LinearMap.trace_eq_sum_inner T u, smul_smul, Finset.sum_mul]
    refine congrArg (· • u i) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_smul, inner_smul_right, mul_comm]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← Finset.smul_sum, u.sum_repr']

/-- [Among n² + 1 invertible operators Sᵢ](hyp:hS,hι) on a space of dimension n > 0 [there are two
with different indices such that the trace of Sᵢ⁻¹Sⱼ has modulus at least 1/n](goal). -/
lemma exists_one_div_le_norm_trace [Nontrivial E] {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = Module.finrank ℂ E ^ 2 + 1) (S S' : ι → E →ₗ[ℂ] E)
    (hS : ∀ i, S' i * S i = 1) :
    ∃ i j, i ≠ j ∧ 1 / (Module.finrank ℂ E : ℝ) ≤ ‖LinearMap.trace ℂ E (S' i * S j)‖ := by
  classical
  set n := Module.finrank ℂ E with hn
  have hn0 : 0 < n := Module.finrank_pos
  have h1 : ¬ LinearIndependent ℂ S := fun h ↦ by
    have h2 := h.fintype_card_le_finrank
    rw [Module.finrank_linearMap, hι, ← hn, ← sq] at h2
    omega
  obtain ⟨c, hc, i₁, hi₁⟩ := Fintype.not_linearIndependent_iff.mp h1
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖c i‖) ⟨i₁, Finset.mem_univ _⟩
  have hci : 0 < ‖c i‖ := (norm_pos_iff.mpr hi₁).trans_le (hi i₁ (Finset.mem_univ _))
  by_contra hcon
  push Not at hcon
  have h2 : (n : ℂ) * c i = -∑ j ∈ Finset.univ.erase i, c j * LinearMap.trace ℂ E (S' i * S j) := by
    have h3 := congrArg (fun T ↦ LinearMap.trace ℂ E (S' i * T)) hc
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, mul_zero, map_zero,
      smul_eq_mul] at h3
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hS, LinearMap.trace_one, ← hn] at h3
    rw [mul_comm]
    exact eq_neg_of_add_eq_zero_left h3
  have h3 : (n : ℝ) * ‖c i‖ < n * ‖c i‖ := by
    have h4 : (Finset.univ.erase i).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hι, Nat.add_sub_cancel]
      positivity
    calc (n : ℝ) * ‖c i‖ = ‖(n : ℂ) * c i‖ := by rw [norm_mul, Complex.norm_natCast]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖c j * LinearMap.trace ℂ E (S' i * S j)‖ := by
        rw [h2, norm_neg]
        exact norm_sum_le _ _
      _ < ∑ _j ∈ Finset.univ.erase i, ‖c i‖ * (1 / n) := by
        refine Finset.sum_lt_sum_of_nonempty h4 fun j hj ↦ ?_
        rw [norm_mul]
        exact mul_lt_mul' (hi j (Finset.mem_univ _)) (hcon i j (Finset.ne_of_mem_erase hj).symm)
          (norm_nonneg _) hci
      _ = n * ‖c i‖ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hι,
          Nat.add_sub_cancel, nsmul_eq_mul]
        push_cast
        field_simp
  exact lt_irrefl _ h3

end Trace

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

section Characters

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

/-- The [trace of the operator of a group element g](goal) in [a unitary
representation σ](hyp:σ). -/
noncomputable def opTrace (σ : GroupUnitaryRepresentation G) (g : G) : ℂ :=
  LinearMap.trace ℂ σ.H (σ.op g).toLinearMap

/-- [The trace of a group element in a unitary representation σ](hyp:σ) [is the same for all its
conjugates](goal). -/
lemma opTrace_conj (σ : GroupUnitaryRepresentation G) (g k : G) :
    opTrace σ (k * g * k⁻¹) = opTrace σ g := by
  have h1 : (σ.op (k * g * k⁻¹)).toLinearMap =
      (σ.op k).toLinearMap * ((σ.op g).toLinearMap * (σ.op k⁻¹).toLinearMap) := by
    rw [mul_assoc, σ.map_mul, σ.map_mul]
    rfl
  have h2 : (σ.op g).toLinearMap * (σ.op k⁻¹).toLinearMap * (σ.op k).toLinearMap =
      (σ.op g).toLinearMap := LinearMap.ext fun v ↦ congrArg (σ.op g) (op_inv_op_apply σ k v)
  rw [opTrace, h1, LinearMap.trace_mul_comm, h2, opTrace]

/-- [The trace of the identity](goal) in [a finite-dimensional unitary representation](hyp:σ) is
the dimension. -/
lemma opTrace_one (σ : GroupUnitaryRepresentation G) [FiniteDimensional ℂ σ.H] :
    opTrace σ 1 = Module.finrank ℂ σ.H := by
  rw [opTrace, σ.map_one]
  exact LinearMap.trace_one ℂ σ.H

/-- For [pairwise different group elements h_c such that the coefficients ⟨σ(h_c h_d⁻¹)η, η⟩ are at
most δ in modulus](hyp:h), [the vector ∑ σ(h_c⁻¹)η is short](goal). -/
lemma norm_sum_op_inv_sq_le (σ : GroupUnitaryRepresentation G) (η : σ.H) {ι : Type*} (t : Finset ι)
    (x : ι → G) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ c ∈ t, ∀ d ∈ t, c ≠ d → ‖⟪σ.op (x c * (x d)⁻¹) η, η⟫_ℂ‖ ≤ δ) :
    ‖∑ c ∈ t, σ.op (x c)⁻¹ η‖ ^ 2 ≤ t.card * ‖η‖ ^ 2 + (t.card : ℝ) ^ 2 * δ := by
  classical
  have h1 (c d : ι) : ⟪σ.op (x d)⁻¹ η, σ.op (x c)⁻¹ η⟫_ℂ = ⟪σ.op (x c * (x d)⁻¹) η, η⟫_ℂ := by
    rw [op_mul_apply, inner_op_left σ (x c)]
  have h2 : (‖∑ c ∈ t, σ.op (x c)⁻¹ η‖ ^ 2 : ℂ) =
      ∑ d ∈ t, ∑ c ∈ t, ⟪σ.op (x c * (x d)⁻¹) η, η⟫_ℂ := by
    rw [← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), sum_inner]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun c _ ↦ h1 c d
  have h3 (d) (hd : d ∈ t) : ‖∑ c ∈ t, ⟪σ.op (x c * (x d)⁻¹) η, η⟫_ℂ‖ ≤ ‖η‖ ^ 2 + t.card * δ := by
    rw [← Finset.add_sum_erase _ _ hd]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_op_apply, sq]
    · refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ δ fun c hc ↦
        h c (Finset.mem_of_mem_erase hc) d hd (Finset.ne_of_mem_erase hc)).trans ?_
      rw [nsmul_eq_mul]
      gcongr
      exact Finset.erase_subset _ _
  have h4 : ‖∑ c ∈ t, σ.op (x c)⁻¹ η‖ ^ 2 =
      ‖∑ d ∈ t, ∑ c ∈ t, ⟪σ.op (x c * (x d)⁻¹) η, η⟫_ℂ‖ := by
    rw [← h2, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h4]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h3).trans_eq ?_)
  rw [nsmul_eq_mul]
  ring

end Characters

variable [MeasurableSpace G] [BorelSpace G]

/-- For [a matrix (b_ij) of elements of the group C*-algebra](hyp:b) and [a group element g](hyp:g),
the [operators ∑ σ(b_ij)σ(g)σ(b_ij)* in the unitary representations σ](goal). -/
noncomputable def traceOperator {ι : Type*} [Fintype ι] (b : ι × ι → FullGroupCStarAlgebra G)
    (g : G) (σ : GroupUnitaryRepresentation G) : σ.H →L[ℂ] σ.H :=
  ∑ p, integratedForm G σ (b p) * (σ.op g * integratedForm G σ (star (b p)))

section TraceOperator

variable {ι : Type*} [Fintype ι] (b : ι × ι → FullGroupCStarAlgebra G)

lemma traceOperator_apply (g : G) (σ : GroupUnitaryRepresentation G) (v : σ.H) :
    traceOperator b g σ v =
      ∑ p, integratedForm G σ (b p) (σ.op g (integratedForm G σ (star (b p)) v)) := by
  rw [traceOperator, sum_apply]
  rfl

/-- [The operators ∑ σ(b_ij)σ(g)σ(b_ij)* form a multiplier](goal). -/
lemma isGroupMultiplier_traceOperator (g : G) : IsGroupMultiplier (traceOperator b g) :=
  IsGroupMultiplier.sum _ fun p ↦ (IsGroupMultiplier.of_algebra (b p)).mul
    ((IsGroupMultiplier.of_group g).mul (IsGroupMultiplier.of_algebra (star (b p))))

/-- [The coefficient of the operator ∑ σ(b_ij)σ(g)σ(b_ij)* at a vector ξ](goal) is a sum of
diagonal coefficients of σ. -/
lemma inner_traceOperator (g : G) (σ : GroupUnitaryRepresentation G) (ξ : σ.H) :
    ⟪traceOperator b g σ ξ, ξ⟫_ℂ = ∑ p, ⟪σ.op g (integratedForm G σ (star (b p)) ξ),
      integratedForm G σ (star (b p)) ξ⟫_ℂ := by
  rw [traceOperator_apply, sum_inner]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- Let π₀ be a representation that maps [b_ij to the matrix units of an orthonormal
basis](hyp:hb), and let [σ be unitarily equivalent to π₀ up to an error ε on the elements b_ij and
b_ij*](hyp:hU,hU'). Then [∑ σ(b_ij)σ(g)σ(b_ij)* is the multiplication by the trace of σ(g), up to
an error ε∑(‖b_ij‖ + 1)](goal). -/
lemma norm_traceOperator_sub_le {π₀ σ : GroupUnitaryRepresentation G} [FiniteDimensional ℂ π₀.H]
    (u : OrthonormalBasis ι ℂ π₀.H)
    (hb : ∀ p v, integratedForm G π₀ (b p) v = ⟪u p.2, v⟫_ℂ • u p.1) (U : π₀.H ≃ₗᵢ[ℂ] σ.H) {ε : ℝ}
    (hU : ∀ p v, ‖integratedForm G σ (b p) (U v) - U (integratedForm G π₀ (b p) v)‖ ≤ ε * ‖v‖)
    (hU' : ∀ p v, ‖integratedForm G σ (star (b p)) (U v) -
      U (integratedForm G π₀ (star (b p)) v)‖ ≤ ε * ‖v‖) (g : G) (w : σ.H) :
    ‖traceOperator b g σ w - opTrace σ g • w‖ ≤ ε * (∑ p, (‖b p‖ + 1)) * ‖w‖ := by
  obtain ⟨v, rfl⟩ := U.surjective w
  have hb' (p) (v) : integratedForm G π₀ (star (b p)) v = ⟪u p.1, v⟫_ℂ • u p.2 := by
    refine ext_inner_left ℂ fun z ↦ ?_
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hb,
      inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  let T : π₀.H →ₗ[ℂ] π₀.H := U.symm.toLinearEquiv.conj (σ.op g).toLinearMap
  have hT (z : π₀.H) : U (T z) = σ.op g (U z) := by
    change U (U.symm (σ.op g (U z))) = _
    rw [U.apply_symm_apply]
  have hTn (z : π₀.H) : ‖T z‖ = ‖z‖ := by
    rw [← U.norm_map, hT, norm_op_apply, U.norm_map]
  have hTr : LinearMap.trace ℂ π₀.H T = opTrace σ g := LinearMap.trace_conj' _ _
  have h1 : opTrace σ g • U v = ∑ p : ι × ι, U (integratedForm G π₀ (b p)
      (T (integratedForm G π₀ (star (b p)) v))) := by
    rw [← hTr, ← map_smul, ← sum_inner_smul_eq_trace_smul u T v, ← map_sum,
      Fintype.sum_prod_type]
    simp only [hb, hb']
  have h2 (p : ι × ι) : ‖integratedForm G π₀ (star (b p)) v‖ ≤ ‖v‖ := by
    rw [hb', norm_smul, u.norm_eq_one, mul_one]
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [u.norm_eq_one, one_mul]
  rw [h1, traceOperator_apply, ← Finset.sum_sub_distrib, U.norm_map, mul_right_comm,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  have h3 : integratedForm G σ (b p) (σ.op g (integratedForm G σ (star (b p)) (U v))) -
      U (integratedForm G π₀ (b p) (T (integratedForm G π₀ (star (b p)) v))) =
      integratedForm G σ (b p) (σ.op g (integratedForm G σ (star (b p)) (U v) -
        U (integratedForm G π₀ (star (b p)) v))) +
      (integratedForm G σ (b p) (U (T (integratedForm G π₀ (star (b p)) v))) -
        U (integratedForm G π₀ (b p) (T (integratedForm G π₀ (star (b p)) v)))) := by
    rw [hT, map_sub, map_sub]
    abel
  rw [h3]
  have hε0 : 0 ≤ ε * ‖v‖ := (norm_nonneg _).trans (hU p v)
  have h4 : ‖integratedForm G σ (b p) (σ.op g (integratedForm G σ (star (b p)) (U v) -
        U (integratedForm G π₀ (star (b p)) v)))‖ ≤ ‖b p‖ * (ε * ‖v‖) := by
    refine (norm_integratedForm_apply_le _ _ _).trans ?_
    rw [norm_op_apply]
    exact mul_le_mul_of_nonneg_left (hU' p v) (norm_nonneg _)
  have h5 := hU p (T (integratedForm G π₀ (star (b p)) v))
  rw [hTn] at h5
  have h6 : ε * ‖integratedForm G π₀ (star (b p)) v‖ ≤ ε * ‖v‖ := by
    rcases (norm_nonneg v).eq_or_lt with h | h
    · rw [le_antisymm ((h2 p).trans h.symm.le) (norm_nonneg _), ← h]
    · exact mul_le_mul_of_nonneg_left (h2 p) (nonneg_of_mul_nonneg_left hε0 h)
  refine (norm_add_le _ _).trans ((add_le_add h4 (h5.trans h6)).trans_eq ?_)
  ring

end TraceOperator

end Papers.PedersenFellMooreRanks
