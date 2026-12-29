module

public import Toolkit.Foundations.Operator.TraceClass

/-!
# The dual of the trace class

The pairing (A, T) ↦ Tr(TA) identifies the bounded operators isometrically with the dual space of
the trace class (T. W. Palmer, *Banach Algebras and the General Theory of \*-Algebras*, vol. II
(2001), Theorem 9.1.39). The operator of a functional φ is read off its values on the operators of
rank one, and these span a dense subspace.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator.Schatten

open scoped ENNReal InnerProductSpace ComplexOrder

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H)

/-- [Operators of rank one](hyp:u,v) are [Hilbert–Schmidt](goal). -/
lemma exists_rankOne_hs (u v : H) :
    ∃ x : hs.Space, hs.toOperator x = InnerProductSpace.rankOne ℂ u v := by
  refine hs.exists_eq (refBasis H) ?_
  rw [← basisSum_adjoint (refBasis H) (refBasis H), InnerProductSpace.adjoint_rankOne]
  have h1 : basisSum (refBasis H) (InnerProductSpace.rankOne ℂ v u) = ‖v‖ₑ ^ 2 * ‖u‖ₑ ^ 2 := by
    rw [enorm_sq_eq_tsum (refBasis H) u, ← ENNReal.tsum_mul_left]
    unfold basisSum
    refine tsum_congr fun i ↦ ?_
    rw [InnerProductSpace.rankOne_apply, enorm_smul, mul_pow, mul_comm, ← inner_conj_symm,
      RCLike.enorm_conj]
  rw [h1]
  finiteness

/-- [Operators of rank one](hyp:u,v) are [trace class](goal). -/
lemma rankOne_mem_traceSubmodule (u v : H) :
    InnerProductSpace.rankOne ℂ u v ∈ traceSubmodule hs := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  obtain ⟨x, hx⟩ := exists_rankOne_hs hs u u
  obtain ⟨y, hy⟩ := exists_rankOne_hs hs u v
  have h0 : ⟪u, u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu
  have h1 : InnerProductSpace.rankOne ℂ u v =
      (⟪u, u⟫_ℂ)⁻¹ • (hs.toOperator x * hs.toOperator y) := by
    ext z
    rw [hx, hy, smul_apply, mul_apply_eq_comp, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, smul_smul, mul_comm ⟪v, z⟫_ℂ,
      inv_mul_cancel_left₀ h0]
  rw [h1]
  exact Submodule.smul_mem _ _ (mul_mem_traceSubmodule x y)

/-- The trace-class element x ↦ ⟨v, x⟩ u. -/
def TraceSpace.rankOne (u v : H) : TraceSpace hs :=
  TraceSpace.mk (rankOne_mem_traceSubmodule hs u v)

lemma TraceSpace.norm_rankOne_le (u v : H) : ‖TraceSpace.rankOne hs u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine TraceSpace.norm_le (by positivity) fun A ↦ ?_
  change ‖diagSum _ (A * InnerProductSpace.rankOne ℂ u v)‖ ≤ _
  have h1 : A * InnerProductSpace.rankOne ℂ u v = InnerProductSpace.rankOne ℂ (A u) v := by
    ext z
    rw [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      map_smul]
  rw [h1, diagSum_rankOne]
  refine (norm_inner_le_norm _ _).trans ?_
  calc ‖v‖ * ‖A u‖ ≤ ‖v‖ * (‖A‖ * ‖u‖) := by gcongr; exact A.le_opNorm u
    _ = ‖u‖ * ‖v‖ * ‖A‖ := by ring

/-- [A trace-class operator of finite rank](hyp:hT) lies in [the span of the operators of rank
one](goal). -/
lemma TraceSpace.mem_span_rankOne {T : TraceSpace hs} (hT : IsFiniteRank T.op) :
    T ∈ Submodule.span ℂ (Set.range fun p : H × H ↦ TraceSpace.rankOne hs p.1 p.2) := by
  let W : Submodule ℂ H := LinearMap.range T.op.toLinearMap
  have : FiniteDimensional ℂ W := hT
  let e := stdOrthonormalBasis ℂ W
  have h1 : T = ∑ i, TraceSpace.rankOne hs (e i : H) (star T.op (e i)) := by
    refine TraceSpace.op_injective (ContinuousLinearMap.ext fun x ↦ ?_)
    have h2 (s : Finset (Fin (Module.finrank ℂ W))) :
        (∑ i ∈ s, TraceSpace.rankOne hs (e i : H) (star T.op (e i))).op x =
          ∑ i ∈ s, ⟪(e i : H), T.op x⟫_ℂ • (e i : H) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, TraceSpace.op_add, add_apply, ih]
        congr 1
        change InnerProductSpace.rankOne ℂ (e i : H) (star T.op (e i)) x = _
        rw [InnerProductSpace.rankOne_apply, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
    rw [h2]
    have h3 := congrArg (Subtype.val : W → H) (e.sum_repr' ⟨T.op x, ⟨x, rfl⟩⟩)
    rw [Submodule.coe_sum] at h3
    exact h3.symm
  rw [h1]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨(_, _), rfl⟩

/-- The functional T ↦ Tr(TA) of [a bounded operator](hyp:A). -/
def tracePairing (A : H →L[ℂ] H) : TraceSpace hs →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ TraceSpace.traceL (TraceSpace.right T A)
      map_add' := fun S T ↦ by
        rw [← map_add]
        exact congrArg _ (TraceSpace.op_injective (add_mul S.op T.op A))
      map_smul' := fun c T ↦ by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg _ (TraceSpace.op_injective (smul_mul_assoc c T.op A)) }
    ‖A‖ fun T ↦ by
      refine ((traceClassIdeal hs).trace_norm_bound (TraceSpace.right T A)).trans ?_
      rw [mul_comm]
      exact TraceSpace.norm_right_le T A

lemma tracePairing_apply (A : H →L[ℂ] H) (T : TraceSpace hs) :
    tracePairing hs A T = diagSum (refBasis H) (T.op * A) := rfl

lemma tracePairing_rankOne (A : H →L[ℂ] H) (u v : H) :
    tracePairing hs A (TraceSpace.rankOne hs u v) = ⟪v, A u⟫_ℂ := by
  rw [tracePairing_apply, ← diagSum_cyclic hs _ A (TraceSpace.op_mem _)]
  change diagSum _ (A * InnerProductSpace.rankOne ℂ u v) = _
  have h1 : A * InnerProductSpace.rankOne ℂ u v = InnerProductSpace.rankOne ℂ (A u) v := by
    ext z
    rw [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      map_smul]
  rw [h1, diagSum_rankOne]

/-- [The pairing](hyp:A) [is isometric](goal). -/
lemma norm_tracePairing (A : H →L[ℂ] H) : ‖tracePairing hs A‖ = ‖A‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  by_cases h0 : A u = 0
  · rw [h0, norm_zero]; positivity
  have h1 := (tracePairing hs A).le_opNorm (TraceSpace.rankOne hs u (A u))
  rw [tracePairing_rankOne, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm,
    sq] at h1
  have h2 : ‖A u‖ * ‖A u‖ ≤ ‖tracePairing hs A‖ * ‖u‖ * ‖A u‖ := by
    refine h1.trans ?_
    rw [mul_assoc]
    gcongr
    exact TraceSpace.norm_rankOne_le hs u (A u)
  exact le_of_mul_le_mul_right h2 (norm_pos_iff.mpr h0)

/-- **The dual of the trace class**: the isometry from the bounded operators. -/
def traceDualIsometry : (H →L[ℂ] H) →ₗᵢ[ℂ] (TraceSpace hs →L[ℂ] ℂ) where
  toFun := tracePairing hs
  map_add' A B := ContinuousLinearMap.ext fun T ↦ by
    rw [add_apply, tracePairing_apply, tracePairing_apply, tracePairing_apply, mul_add,
      diagSum_add hs _ (mul_right_mem hs A T.op_mem) (mul_right_mem hs B T.op_mem)]
  map_smul' c A := ContinuousLinearMap.ext fun T ↦ by
    rw [RingHom.id_apply, smul_apply, tracePairing_apply, tracePairing_apply, mul_smul_comm,
      diagSum_smul, smul_eq_mul]
  norm_map' := norm_tracePairing hs

/-- [Every continuous functional on the trace class](hyp:φ) [is the pairing with a bounded
operator](goal). -/
theorem exists_tracePairing_eq (φ : TraceSpace hs →L[ℂ] ℂ) :
    ∃ A : H →L[ℂ] H, tracePairing hs A = φ := by
  -- The sesquilinear form (v, u) ↦ φ(rankOne u v).
  let B : H →L⋆[ℂ] H →L[ℂ] ℂ := LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun v u ↦ φ (TraceSpace.rankOne hs u v))
      (fun v w u ↦ by
        rw [← map_add]
        exact congrArg φ (TraceSpace.op_injective (map_add (InnerProductSpace.rankOne ℂ u) v w)))
      (fun c v u ↦ by
        rw [← map_smul]
        exact congrArg φ (TraceSpace.op_injective
          (map_smulₛₗ (InnerProductSpace.rankOne ℂ u) c v)))
      (fun v u w ↦ by
        rw [← map_add]
        refine congrArg φ (TraceSpace.op_injective ?_)
        change InnerProductSpace.rankOne ℂ (u + w) v =
          InnerProductSpace.rankOne ℂ u v + InnerProductSpace.rankOne ℂ w v
        rw [map_add, add_apply])
      (fun c v u ↦ by
        rw [RingHom.id_apply, ← map_smul]
        refine congrArg φ (TraceSpace.op_injective ?_)
        change InnerProductSpace.rankOne ℂ (c • u) v = c • InnerProductSpace.rankOne ℂ u v
        rw [map_smul, smul_apply]))
    ‖φ‖ fun v u ↦ by
      refine (φ.le_opNorm _).trans ?_
      rw [mul_assoc, mul_comm ‖v‖]
      gcongr
      exact TraceSpace.norm_rankOne_le hs u v
  let A := star (InnerProductSpace.continuousLinearMapOfBilin B)
  have hA (u v : H) : ⟪v, A u⟫_ℂ = φ (TraceSpace.rankOne hs u v) := by
    change ⟪v, star (InnerProductSpace.continuousLinearMapOfBilin B) u⟫_ℂ = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      InnerProductSpace.continuousLinearMapOfBilin_apply]
    rfl
  refine ⟨A, ContinuousLinearMap.ext_on (s := {T | IsFiniteRank T.op}) ?_ ?_⟩
  · exact (TraceSpace.finiteRank_dense (hs := hs)).mono Submodule.subset_span
  · intro T hT
    have h1 : Set.EqOn (tracePairing hs A) φ
        (Submodule.span ℂ (Set.range fun p : H × H ↦ TraceSpace.rankOne hs p.1 p.2)) := by
      refine LinearMap.eqOn_span' ?_
      rintro _ ⟨p, rfl⟩
      exact (tracePairing_rankOne hs A _ _).trans (hA _ _)
    exact h1 (TraceSpace.mem_span_rankOne hs hT)

end Toolkit.Foundations.Operator.Schatten

end
