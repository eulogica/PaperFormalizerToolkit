module

public import Papers.DixmierSpectra260926319v2.Certificate.RegularDiagonal
public import Toolkit.Foundations.Operator.StarHomLift
public import Toolkit.Foundations.Operator.TensorDensity
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.ClosedIdealQuotient

/-!
# The kernel of a map of reduced crossed products

Suppose that the reduced group algebra of Γ is exact, and let 0 → I → D → Q → 0 be an equivariant
exact sequence of C*-algebras with an action of Γ. An element x of the reduced crossed product of D
in the kernel of the map to the crossed product of Q belongs to the crossed product J of I. For the
proof, let δ(Σ a(g) u(g)) = Σ λ(g) ⊗ a(g) u(g). The image of δ(x) in the tensor product with the
quotient by J is zero, because the comultiplication of the quotient is contractive for the norm of
the crossed product of Q. By exactness, δ(x) is a limit of tensors in λ(Γ) ⊗ J. The diagonal part of
δ(x) is x, and the diagonal parts of these tensors belong to J. -/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
  Toolkit.Tricks.Analysis.Normed
open scoped CStarAlgebra TensorProduct ENNReal

universe u v w

namespace CovariantMonomials

section Sums

variable {Γ D W : Type*} [Group Γ] [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra W]
  {α : Γ →* (D →⋆ₙₐ[ℂ] D)} (m : CovariantMonomials α W)

/-- The finite sum Σ a(g) u(g). -/
def finiteSum : (Γ →₀ D) →ₗ[ℂ] W := Finsupp.lsum ℂ m.toLinear

lemma finiteSum_single (g : Γ) (d : D) : m.finiteSum (Finsupp.single g d) = m.toLinear g d :=
  Finsupp.lsum_single _ _ _ _

/-- The span of the monomials is the range of the finite sums. -/
lemma span_monomials : Submodule.span ℂ {w | ∃ g d, w = m.toLinear g d} =
    LinearMap.range m.finiteSum := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨g, d, rfl⟩
    exact ⟨Finsupp.single g d, m.finiteSum_single g d⟩
  · rintro _ ⟨a, rfl⟩
    rw [finiteSum, Finsupp.lsum_apply]
    exact Submodule.sum_mem _ fun g _ ↦ Submodule.subset_span ⟨g, a g, rfl⟩

lemma dense_span_monomials (hm : DenseRange m.finiteSum) :
    Dense (Submodule.span ℂ {w | ∃ g d, w = m.toLinear g d} : Set W) := by
  rw [span_monomials]
  exact hm

/-- A closed subspace which contains the monomials is everything. -/
lemma mem_of_monomials (hm : DenseRange m.finiteSum) {S : Submodule ℂ W}
    (hS : IsClosed (S : Set W)) (h : ∀ g d, m.toLinear g d ∈ S) (x : W) : x ∈ S := by
  have h1 : Submodule.span ℂ {w | ∃ g d, w = m.toLinear g d} ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨g, d, rfl⟩; exact h g d)
  exact closure_minimal h1 hS (m.dense_span_monomials hm x)

end Sums

section Kernel

variable {Γ : Type u} {I D Q : Type v} {V W : Type w} [Group Γ] [NonUnitalCStarAlgebra I]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra Q] [NonUnitalCStarAlgebra V]
  [NonUnitalCStarAlgebra W] {β : Γ →* (I →⋆ₙₐ[ℂ] I)} {α : Γ →* (D →⋆ₙₐ[ℂ] D)}
  {n : CovariantMonomials β V} {m : CovariantMonomials α W} {i : I →⋆ₙₐ[ℂ] D}
  {q : D →⋆ₙₐ[ℂ] Q} {φ : V →⋆ₙₐ[ℂ] W}

/-- The image of the crossed product of an invariant ideal is an ideal. -/
lemma mul_mem_range (hn : DenseRange n.finiteSum) (hm : DenseRange m.finiteSum)
    (hφ : ∀ g b, φ (n.toLinear g b) = m.toLinear g (i b)) (hie : ∀ g b, i (β g b) = α g (i b))
    (hker : ∀ d, q d = 0 ↔ d ∈ Set.range i) (x : W) (y : V) : x * φ y ∈ Set.range φ := by
  let R : Submodule ℂ W := LinearMap.range (φ : V →ₗ[ℂ] W)
  have hR : IsClosed (R : Set W) := isClosed_range_starHom φ
  have h1 (g : Γ) (d : D) (y : V) : m.toLinear g d * φ y ∈ R := by
    have h2 : IsClosed ((R.comap ((LinearMap.mulLeft ℂ (m.toLinear g d)).comp
        (φ : V →ₗ[ℂ] W)) : Submodule ℂ V) : Set V) :=
      hR.preimage (continuous_const.mul (map_continuous φ))
    refine n.mem_of_monomials hn h2 (fun h b ↦ ?_) y
    have h3 : d * i (β g b) ∈ Set.range i :=
      (hker _).mp (by rw [map_mul, (hker _).mpr ⟨_, rfl⟩, mul_zero])
    obtain ⟨b', hb'⟩ := h3
    refine ⟨n.toLinear (g * h) b', ?_⟩
    change φ _ = m.toLinear g d * φ (n.toLinear h b)
    rw [hφ, hφ, m.mul_eq, ← hie, hb']
  have h2 : IsClosed ((R.comap (LinearMap.mulRight ℂ (φ y)) : Submodule ℂ W) : Set W) :=
    hR.preimage (continuous_id.mul continuous_const)
  exact m.mem_of_monomials hm h2 (fun g d ↦ h1 g d y) x

variable [DecidableEq Γ]

/-- The pairs which represent the comultiplication of a finite sum minus the image of a tensor. -/
lemma exists_pairTensor_eq (hφ : ∀ g b, φ (n.toLinear g b) = m.toLinear g (i b)) (a : Γ →₀ D)
    (c : Γ × Γ →₀ I) : ∃ c' : Γ × Γ →₀ D,
      m.pairTensor c' = m.comultiplication a -
        LinearMap.lTensor (ReducedRegularGroupAlgebra Γ) (φ : V →ₗ[ℂ] W) (n.pairTensor c) ∧
      m.diagonalPart c' = m.finiteSum a - φ (n.diagonalPart c) := by
  let G := ReducedRegularGroupAlgebra Γ
  let e : (Γ →₀ D) →ₗ[ℂ] (Γ × Γ →₀ D) :=
    Finsupp.lsum ℂ fun g ↦ Finsupp.lsingle (g, g)
  let j : (Γ × Γ →₀ I) →ₗ[ℂ] (Γ × Γ →₀ D) := Finsupp.mapRange.linearMap (i : I →ₗ[ℂ] D)
  have hjs (p : Γ × Γ) (b : I) : j (Finsupp.single p b) = Finsupp.single p (i b) :=
    Finsupp.mapRange_single (hf := map_zero i)
  have he : m.pairTensor.comp e = m.comultiplication := Finsupp.lhom_ext fun g d ↦ by
    change m.pairTensor (e (Finsupp.single g d)) = _
    rw [show e (Finsupp.single g d) = Finsupp.single (g, g) d from Finsupp.lsum_single _ _ _ _,
      pairTensor_single, comultiplication, Finsupp.lsum_single]
    rfl
  have he' : m.diagonalPart.comp e = m.finiteSum := Finsupp.lhom_ext fun g d ↦ by
    change m.diagonalPart (e (Finsupp.single g d)) = _
    rw [show e (Finsupp.single g d) = Finsupp.single (g, g) d from Finsupp.lsum_single _ _ _ _,
      diagonalPart_single, if_pos rfl, finiteSum_single]
  have hj : m.pairTensor.comp j =
      (LinearMap.lTensor G (φ : V →ₗ[ℂ] W)).comp n.pairTensor := Finsupp.lhom_ext fun p b ↦ by
    change m.pairTensor (j (Finsupp.single p b)) = LinearMap.lTensor G _ (n.pairTensor _)
    rw [hjs, pairTensor_single, pairTensor_single, LinearMap.lTensor_tmul]
    exact congrArg _ (hφ p.2 b).symm
  have hj' : m.diagonalPart.comp j = (φ : V →ₗ[ℂ] W).comp n.diagonalPart :=
    Finsupp.lhom_ext fun p b ↦ by
      change m.diagonalPart (j (Finsupp.single p b)) = φ (n.diagonalPart _)
      rw [hjs, diagonalPart_single, diagonalPart_single]
      split_ifs
      · exact (hφ p.2 b).symm
      · exact (map_zero φ).symm
  refine ⟨e a - j c, ?_, ?_⟩
  · rw [map_sub]
    exact congrArg₂ _ (LinearMap.congr_fun he a) (LinearMap.congr_fun hj c)
  · rw [map_sub]
    exact congrArg₂ _ (LinearMap.congr_fun he' a) (LinearMap.congr_fun hj' c)

omit [DecidableEq Γ] in
/-- The tensors of finitely supported functions are dense. -/
lemma exists_pairTensor_lt (hn : DenseRange n.finiteSum)
    (w : ReducedRegularGroupAlgebra Γ ⊗[ℂ] V) {δ : ℝ} (hδ : 0 < δ) : ∃ c : Γ × Γ →₀ I,
      minimalCStarTensorNorm (ReducedRegularGroupAlgebra Γ) V (w - n.pairTensor c) < δ := by
  have hG := isLeast_minimalCStarTensorNorm (ReducedRegularGroupAlgebra Γ) V
  obtain ⟨w', hw', hww⟩ := exists_mem_map₂_sub_lt hG.1.isCStarSeminorm
    (dense_span_reducedRegularGroupUnitary Γ) (n.dense_span_monomials hn) w hδ
  obtain ⟨c, rfl⟩ : w' ∈ LinearMap.range n.pairTensor := by
    refine (Submodule.map₂_span_span ℂ
      (TensorProduct.mk ℂ (ReducedRegularGroupAlgebra Γ) V) _ _).le.trans
      (Submodule.span_le.mpr ?_) hw'
    rintro _ ⟨_, ⟨h, rfl⟩, _, ⟨g, b, rfl⟩, rfl⟩
    exact ⟨Finsupp.single (h, g) b, n.pairTensor_single (h, g) b⟩
  exact ⟨c, hww⟩

/-- The kernel of the map of crossed products induced by q is contained in the crossed product of
the kernel of q, if the reduced group algebra is exact. -/
theorem mem_range_of_apply_eq_zero (hΓ : CStarExact.{u, w} (ReducedRegularGroupAlgebra Γ))
    (hn : DenseRange n.finiteSum) (hm : DenseRange m.finiteSum)
    (hφ : ∀ g b, φ (n.toLinear g b) = m.toLinear g (i b)) (hφi : Function.Injective φ)
    (hie : ∀ g b, i (β g b) = α g (i b)) (hq : Function.Surjective q)
    (hker : ∀ d, q d = 0 ↔ d ∈ Set.range i)
    (hdiag : ∀ c, ‖m.diagonalPart c‖ ≤
      minimalCStarTensorNorm (ReducedRegularGroupAlgebra Γ) W (m.pairTensor c))
    (t : FaithfulRegularSystem Γ Q) (hqe : ∀ g d, q (α g d) = t.action g (q d))
    {T : Type*} [NonUnitalCStarAlgebra T] (ψ : W →⋆ₙₐ[ℂ] T)
    (hψ : ∀ a, ‖t.finite (a.mapRange q (map_zero q))‖ ≤ ‖ψ (m.finiteSum a)‖) {x : W}
    (hx : ψ x = 0) : x ∈ Set.range φ := by
  let G := ReducedRegularGroupAlgebra Γ
  let R : Submodule ℂ W := LinearMap.range (φ : V →ₗ[ℂ] W)
  have hR : IsClosed (R : Set W) := isClosed_range_starHom φ
  have hstar {y : W} (hy : y ∈ Set.range φ) : star y ∈ Set.range φ := by
    obtain ⟨z, rfl⟩ := hy
    exact ⟨star z, map_star φ z⟩
  have hleft {x y : W} (hy : y ∈ Set.range φ) : x * y ∈ Set.range φ := by
    obtain ⟨z, rfl⟩ := hy
    exact mul_mem_range hn hm hφ hie hker x z
  have hright {x y : W} (hx : x ∈ Set.range φ) : x * y ∈ Set.range φ := by
    rw [← star_star (x * y), star_mul]
    exact hstar (hleft (hstar hx))
  let J : TwoSidedIdeal W := TwoSidedIdeal.mk' (Set.range φ) R.zero_mem R.add_mem R.neg_mem hleft
    hright
  have hJ : (J : Set W) = Set.range φ := TwoSidedIdeal.coe_mk' _ _ _ _ _ _
  have hJc : IsClosed (J : Set W) := hJ ▸ hR
  let P := closedIdealQuotientMap J hJc
  have hP (y : W) : P y = 0 ↔ y ∈ Set.range φ := by
    rw [← hJ]
    exact Submodule.Quotient.mk_eq_zero (closedIdealSubmodule J hJc)
  have hPs : Function.Surjective P := Submodule.Quotient.mk_surjective _
  obtain ⟨K, hK, hlift⟩ := (cstarExact_iff_hasBoundedLifts G).mp hΓ V W _ φ P ⟨hφi, hPs, hP⟩
  refine hR.closure_subset_iff.mpr subset_rfl (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  have hδ : 0 < ε / (K + 3) := by positivity
  set δ := ε / (K + 3) with hδdef
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (hm x) _ hδ
  rw [dist_eq_norm] at ha
  -- The comultiplication of a is small modulo the ideal.
  have h1 : minimalCStarTensorNorm G (ClosedIdealQuotient J hJc)
      ((m.map P).comultiplication a) ≤ δ := by
    refine (minimalNorm_comultiplication_le (m.map P) hq t hqe (fun g d hd ↦ ?_) a).trans ?_
    · obtain ⟨b, rfl⟩ := (hker d).mp hd
      exact (hP _).mpr ⟨n.toLinear g b, hφ g b⟩
    · refine (hψ a).trans ?_
      have h2 : ψ (m.finiteSum a) = -ψ (x - m.finiteSum a) := by
        rw [map_sub, hx, zero_sub, neg_neg]
      rw [h2, norm_neg]
      exact (NonUnitalStarAlgHom.norm_apply_le ψ _).trans ha.le
  have h2 : (m.map P).comultiplication a =
      LinearMap.lTensor G (P : W →ₗ[ℂ] ClosedIdealQuotient J hJc) (m.comultiplication a) := by
    rw [comultiplication_apply, comultiplication_apply, map_sum]
    rfl
  obtain ⟨z, hz, hzn⟩ := hlift ((m.map P).comultiplication a)
  have hex : Function.Exact (φ : V →ₗ[ℂ] W) (P : W →ₗ[ℂ] ClosedIdealQuotient J hJc) := hP
  obtain ⟨w, hw⟩ := (lTensor_exact G hex hPs (m.comultiplication a - z)).mp (by
    rw [map_sub, hz, h2, sub_self])
  -- Approximate the lift by a finite sum.
  obtain ⟨c, hww⟩ := exists_pairTensor_lt hn w hδ
  obtain ⟨c', h3, h4⟩ := exists_pairTensor_eq hφ a c
  refine ⟨φ (n.diagonalPart c), ⟨_, rfl⟩, ?_⟩
  have h6 : m.comultiplication a - LinearMap.lTensor G (φ : V →ₗ[ℂ] W) (n.pairTensor c) =
      z + LinearMap.lTensor G (φ : V →ₗ[ℂ] W) (w - n.pairTensor c) := by
    rw [map_sub, hw]
    abel
  have h5 : ‖m.finiteSum a - φ (n.diagonalPart c)‖ ≤ K * δ + δ := by
    rw [← h4]
    refine (hdiag _).trans ?_
    rw [h3, h6]
    refine (map_add_le_add _ _ _).trans (add_le_add (hzn.trans (by gcongr)) ?_)
    exact (murphy1990_theorem_6_5_1_minimal_tensor_map_contractive (NonUnitalStarAlgHom.id ℂ G) φ
      (w - n.pairTensor c)).trans hww.le
  rw [dist_eq_norm]
  calc ‖x - φ (n.diagonalPart c)‖
      = ‖(x - m.finiteSum a) + (m.finiteSum a - φ (n.diagonalPart c))‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖x - m.finiteSum a‖ + ‖m.finiteSum a - φ (n.diagonalPart c)‖ := norm_add_le _ _
    _ < δ + (K * δ + δ) := add_lt_add_of_lt_of_le ha h5
    _ < (K + 3) * δ := by linarith
    _ = ε := by
        rw [hδdef]
        field_simp

end Kernel

end CovariantMonomials

end Papers.DixmierSpectra260926319v2.Certificate
