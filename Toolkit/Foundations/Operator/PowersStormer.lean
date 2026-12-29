module

public import Toolkit.Foundations.Operator.CompactEigenbasis
public import Toolkit.Foundations.Operator.TraceClass

/-!
# The Powers–Størmer inequality

For positive trace-class operators S and T one has ‖√S − √T‖₂² ≤ ‖S − T‖₁ (R. T. Powers and
E. Størmer, *Free states of the canonical anticommutation relations*, Communications in Mathematical
Physics 16 (1970), Lemma 4.1).

The proof takes a Hilbert basis of eigenvectors of D = √S − √T, with eigenvalues λᵢ. Since
2(S − T) = D(√S + √T) + (√S + √T)D, the diagonal entries of S − T are λᵢ⟨eᵢ, (√S + √T)eᵢ⟩, and
|λᵢ| ≤ ⟨eᵢ, (√S + √T)eᵢ⟩.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator.Schatten

open scoped ENNReal InnerProductSpace ComplexOrder

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H] {hs : HilbertSchmidtIdeal H}

/-- [A Hilbert–Schmidt operator](hyp:x) [is compact](goal). -/
lemma HilbertSchmidtIdeal.isCompactOperator (x : hs.Space) :
    IsCompactOperator (hs.toOperator x) := by
  have h1 : hs.toOperator x ∈ closure {T : H →L[ℂ] H | IsCompactOperator T} := by
    refine map_mem_closure hs.toOperator.continuous (hs.finiteRank_dense x) ?_
    intro y hy
    let W : Submodule ℂ H := LinearMap.range (hs.toOperator y).toLinearMap
    have : FiniteDimensional ℂ W := hy
    have : ProperSpace W := FiniteDimensional.proper ℂ W
    exact (isCompactOperator_of_locallyCompactSpace_dom
      ((hs.toOperator y).codRestrict W fun z ↦ ⟨z, rfl⟩)).clm_comp W.subtypeL
  rwa [(isClosed_setOfPred_isCompactOperator (𝕜₁ := ℂ) (𝕜₂ := ℂ) (σ₁₂ := RingHom.id ℂ)
    (M₁ := H) (M₂ := H)).closure_eq] at h1

/-- **The Powers–Størmer inequality** for [the positive square roots A and B of two positive
trace-class operators](hyp:hA,hB): [‖A − B‖₂² ≤ ‖A² − B²‖₁](goal). -/
theorem powersStormer_aux {a b : hs.Space} (hA : 0 ≤ hs.toOperator a) (hB : 0 ≤ hs.toOperator b)
    {R : TraceSpace hs}
    (hR : R.op = hs.toOperator a * hs.toOperator a - hs.toOperator b * hs.toOperator b) :
    ‖a - b‖ ^ 2 ≤ ‖R‖ := by
  set A := hs.toOperator a with hAdef
  set B := hs.toOperator b with hBdef
  have hD : hs.toOperator (a - b) = A - B := map_sub _ _ _
  have hsymm : (A - B).IsSymmetric := fun x y ↦ by
    change ⟪A x - B x, y⟫_ℂ = ⟪x, A y - B y⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_apply_of_nonneg hA, inner_apply_of_nonneg hB]
  obtain ⟨ι, e, l, hl⟩ := exists_hilbertBasis_eigenvectors
    (hD ▸ HilbertSchmidtIdeal.isCompactOperator (a - b)) hsymm
  -- The diagonal entries of R dominate the squares of the eigenvalues.
  have hpos (S : H →L[ℂ] H) (hS : 0 ≤ S) (x : H) : ∃ r : ℝ, 0 ≤ r ∧ ⟪x, S x⟫_ℂ = r :=
    ⟨_, sq_nonneg _, (norm_sqrt_apply_sq hS x).symm⟩
  have hentry (i : ι) : ‖(A - B) (e i)‖ ^ 2 ≤ ‖⟪e i, R.op (e i)⟫_ℂ‖ := by
    obtain ⟨p, hp, hpA⟩ := hpos A hA (e i)
    obtain ⟨q, hq, hqB⟩ := hpos B hB (e i)
    have h1 : (l i : ℂ) = p - q := by
      rw [← hpA, ← hqB, ← inner_sub_right]
      change _ = ⟪e i, (A - B) (e i)⟫_ℂ
      rw [hl, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
      simp
    have h2 : l i = p - q := by exact_mod_cast h1
    have h3 : A (e i) - B (e i) = (l i : ℂ) • e i := hl i
    -- 2⟨e, (A² − B²)e⟩ = 2 l (p + q)
    have h4 : ⟪e i, R.op (e i)⟫_ℂ = l i * (p + q) := by
      have h5 : ⟪e i, R.op (e i)⟫_ℂ = ⟪A (e i), A (e i)⟫_ℂ - ⟪B (e i), B (e i)⟫_ℂ := by
        rw [hR, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, inner_sub_right,
          ← inner_apply_of_nonneg hA, ← inner_apply_of_nonneg hB]
      have h6 : A (e i) = (l i : ℂ) • e i + B (e i) := by rw [← h3]; abel
      have h7 : ⟪B (e i), e i⟫_ℂ = q := by rw [inner_apply_of_nonneg hB, hqB]
      have h8 : ⟪e i, e i⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; simp
      rw [h5, h6]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hqB, h7, h8,
        Complex.conj_ofReal]
      rw [h2]
      push_cast
      ring
    rw [h4, hl, norm_smul, e.orthonormal.1 i, mul_one, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    simp only [Complex.norm_real, Complex.coe_algebraMap, Real.norm_eq_abs]
    rw [abs_mul, sq, abs_of_nonneg (add_nonneg hp hq), h2]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  rw [hs.norm_sq_eq_tsum ι e, hD]
  exact Real.tsum_le_of_sum_le (fun i ↦ sq_nonneg _) fun F ↦
    (Finset.sum_le_sum fun i _ ↦ hentry i).trans (R.sum_norm_diag_le e F)

/-- **The Powers–Størmer inequality** in any trace-class ideal: for [positive square
roots](hyp:hrS_nonneg,hrT_nonneg) of [two trace-class operators](hyp:hrS_sq,hrT_sq), [the squared
Hilbert–Schmidt distance of the roots is at most the trace norm distance of the operators](goal). -/
theorem powersStormer (tc : TraceClassIdeal H hs) (s t : tc.Space) (rS rT : hs.Space)
    (hrS_nonneg : 0 ≤ hs.toOperator rS) (hrT_nonneg : 0 ≤ hs.toOperator rT)
    (hrS_sq : (hs.toOperator rS).comp (hs.toOperator rS) = tc.toOperator s)
    (hrT_sq : (hs.toOperator rT).comp (hs.toOperator rT) = tc.toOperator t) :
    ‖rS - rT‖ ^ 2 ≤ ‖s - t‖ := by
  rw [tc.norm_eq_traceNorm]
  refine powersStormer_aux hrS_nonneg hrT_nonneg ?_
  rw [TraceSpace.op_mk, map_sub, ← hrS_sq, ← hrT_sq]
  rfl

end Toolkit.Foundations.Operator.Schatten

end
