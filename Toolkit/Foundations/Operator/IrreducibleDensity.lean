module
public import Toolkit.Foundations.Operator.SchurLemma
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Density of irreducible representations

Let ρ be an irreducible representation of a C*-algebra A on a Hilbert space H. For a bounded
operator S on H and finitely many vectors, some ρ(a) is as close to S as desired on these vectors
(von Neumann's density theorem in the irreducible case), and if S is self-adjoint then a can be
chosen self-adjoint. The proof of the first statement projects a finite power of H onto the closure
of an orbit; by Schur's lemma the matrix entries of the projection are scalars. The second statement
follows by separating a point from a closed convex set.
-/

@[expose] public section

universe u v w

namespace Toolkit.Foundations.Operator

open Set
open scoped InnerProductSpace ComplexOrder

variable {A : Type u} [NonUnitalCStarAlgebra A] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))

/-- [A representation ρ](hyp:ρ) of a C*-algebra on a Hilbert space is [irreducible](goal) if
[it is not zero](step:1) and [its only closed invariant subspaces are zero and the whole
space](step:2). -/
def IsIrreducibleAction : Prop :=
  (∃ a, ρ a ≠ 0) ∧ ∀ V : Submodule ℂ H, IsClosed (V : Set H) → (∀ a, ∀ ξ ∈ V, ρ a ξ ∈ V) →
    V = ⊥ ∨ V = ⊤

variable {ρ}

/-- [An irreducible representation](hyp:hρ) [acts on a nonzero space](goal). -/
lemma IsIrreducibleAction.nontrivial (hρ : IsIrreducibleAction ρ) : Nontrivial H := by
  obtain ⟨a, ha⟩ := hρ.1
  by_contra h
  have := not_nontrivial_iff_subsingleton.mp h
  exact ha (Subsingleton.elim _ _)

/-- [In an irreducible representation](hyp:hρ), [a vector annihilated by every operator of the
representation](hyp:hξ) [is zero](goal). -/
lemma IsIrreducibleAction.eq_zero (hρ : IsIrreducibleAction ρ) {ξ : H} (hξ : ∀ a, ρ a ξ = 0) :
    ξ = 0 := by
  let V : Submodule ℂ H := ⨅ a, (ρ a).ker
  have hmem (x : H) : x ∈ V ↔ ∀ a, ρ a x = 0 := by
    simp [V, Submodule.mem_iInf]
  have hclosed : IsClosed (V : Set H) := by
    have h1 : (V : Set H) = ⋂ a, ((ρ a).ker : Set H) := by simp [V, Submodule.coe_iInf]
    rw [h1]
    exact isClosed_iInter fun a ↦ (ρ a).isClosed_ker
  rcases hρ.2 V hclosed (fun a x hx ↦ (hmem _).mpr fun b ↦ by
    rw [(hmem x).mp hx a, map_zero]) with h | h
  · have h1 : ξ ∈ V := (hmem ξ).mpr hξ
    rw [h] at h1
    simpa using h1
  · obtain ⟨a, ha⟩ := hρ.1
    refine absurd ?_ ha
    ext x
    exact (hmem x).mp (h ▸ Submodule.mem_top) a

section Density

variable {ι : Type w}

/-- For [a bounded operator T on H](hyp:T), the [diagonal operator](goal) applies T to every
coordinate of a finite family of vectors. -/
noncomputable def diagonalOperator (ι : Type w) [Fintype ι] (T : H →L[ℂ] H) :
    PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm : (ι → H) →L[ℂ] _).comp
    (ContinuousLinearMap.pi fun i ↦ T.comp (PiLp.proj 2 (fun _ : ι ↦ H) i))

omit [CompleteSpace H] in
@[simp]
lemma diagonalOperator_apply [Fintype ι] (T : H →L[ℂ] H) (e : PiLp 2 (fun _ : ι ↦ H)) (i : ι) :
    diagonalOperator ι T e i = T (e i) := rfl

omit [CompleteSpace H] in
/-- [For operators T and T' that are adjoint to one another](hyp:h), [the diagonal operators are
adjoint to one another](goal). -/
lemma inner_diagonalOperator [Fintype ι] {T T' : H →L[ℂ] H} (h : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T' y⟫_ℂ)
    (e f : PiLp 2 (fun _ : ι ↦ H)) :
    ⟪diagonalOperator ι T e, f⟫_ℂ = ⟪e, diagonalOperator ι T' f⟫_ℂ := by
  simp only [PiLp.inner_apply, diagonalOperator_apply, h]

/-- **Density**: [for an irreducible representation ρ](hyp:hρ), [a bounded operator S](hyp:S) and
[a finite family of vectors](hyp:v), [some ρ(a) is as close to S as desired on these
vectors](goal). -/
theorem IsIrreducibleAction.exists_norm_sub_lt [Finite ι] (hρ : IsIrreducibleAction ρ)
    (S : H →L[ℂ] H) (v : ι → H) {ε : ℝ} (hε : 0 < ε) : ∃ a, ∀ i, ‖ρ a (v i) - S (v i)‖ < ε := by
  classical
  have := Fintype.ofFinite ι
  have := hρ.nontrivial
  let E := PiLp 2 (fun _ : ι ↦ H)
  let D (T : H →L[ℂ] H) : E →L[ℂ] E := diagonalOperator ι T
  let x : E := WithLp.toLp 2 v
  let ev : A →ₗ[ℂ] E :=
    { toFun := fun a ↦ D (ρ a) x
      map_add' := fun a b ↦ by
        ext i
        exact DFunLike.congr_fun (map_add ρ a b) (v i)
      map_smul' := fun c a ↦ by
        ext i
        exact DFunLike.congr_fun (map_smul ρ c a) (v i) }
  let M : Submodule ℂ E := (LinearMap.range ev).topologicalClosure
  have hMclosed : IsClosed (M : Set E) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hMclosed.completeSpace_coe
  have hadj (a : A) (e f : E) : ⟪D (ρ (star a)) e, f⟫_ℂ = ⟪e, D (ρ a) f⟫_ℂ :=
    inner_diagonalOperator (fun y z ↦ by
      rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left])
      e f
  -- The closure of the orbit and its orthogonal complement are invariant.
  have hinv (a : A) (e : E) (he : e ∈ M) : D (ρ a) e ∈ M := by
    have h1 : MapsTo (D (ρ a)) (LinearMap.range ev : Set E) (LinearMap.range ev : Set E) := by
      rintro _ ⟨b, rfl⟩
      exact ⟨a * b, by ext i; exact DFunLike.congr_fun (map_mul ρ a b) (v i)⟩
    exact h1.closure (D (ρ a)).continuous he
  have hinv' (a : A) (e : E) (he : e ∈ Mᗮ) : D (ρ a) e ∈ Mᗮ := by
    rw [Submodule.mem_orthogonal] at he ⊢
    intro m hm
    rw [← hadj]
    exact he _ (hinv _ m hm)
  let P : E →L[ℂ] E := M.starProjection
  have hP (a : A) (e : E) : P (D (ρ a) e) = D (ρ a) (P e) := by
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hinv a _ ?_) ?_)
    · exact M.starProjection_apply_mem e
    · intro w hw
      rw [← map_sub]
      have h1 : e - M.starProjection e ∈ Mᗮ := M.sub_starProjection_mem_orthogonal e
      exact (Submodule.mem_orthogonal' _ _).mp (hinv' a _ h1) w hw
  -- By Schur's lemma the matrix entries of the projection are scalars.
  let inc (j : ι) : H →L[ℂ] E :=
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm : (ι → H) →L[ℂ] _).comp
      (ContinuousLinearMap.single ℂ (fun _ : ι ↦ H) j)
  have hinc (j : ι) (T : H →L[ℂ] H) (y : H) : D T (inc j y) = inc j (T y) := by
    ext i
    change T ((Pi.single j y : ι → H) i) = (Pi.single j (T y) : ι → H) i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hsum (e : E) : e = ∑ j, inc j (e j) := by
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    change e i = ∑ j, (Pi.single j (e j) : ι → H) i
    simp [Pi.single_apply]
  have hentry (i j : ι) : ∃ c : ℂ, ∀ y, P (inc j y) i = c • y := by
    obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute (fun a ↦ ρ a) hρ.2
      (fun a ↦ ⟨star a, (map_star ρ a).symm⟩)
      ((PiLp.proj 2 (fun _ : ι ↦ H) i).comp (P.comp (inc j))) (fun a ↦ by
        ext y
        change P (inc j (ρ a y)) i = ρ a (P (inc j y) i)
        rw [← hinc, hP]
        rfl)
    exact ⟨c, fun y ↦ DFunLike.congr_fun hc y⟩
  choose c hc using hentry
  have hPS (e : E) : P (D S e) = D S (P e) := by
    have h1 (f : E) (i : ι) : P f i = ∑ j, c i j • f j := by
      conv_lhs => rw [hsum f, map_sum]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ hc i j (f j)
    ext i
    rw [h1]
    change _ = S (P e i)
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (map_smul S (c i j) (e j)).symm
  -- The orbit vector itself lies in the closure of the orbit.
  have hx : P x = x := by
    have h1 : x - P x = 0 := by
      ext i
      refine hρ.eq_zero fun a ↦ ?_
      have h2 : D (ρ a) (x - P x) = 0 := by
        have h3 : D (ρ a) x ∈ M := Submodule.le_topologicalClosure _ ⟨a, rfl⟩
        rw [map_sub, ← hP, sub_eq_zero]
        exact (M.starProjection_eq_self_iff.mpr h3).symm
      exact congrArg (fun e : E ↦ e i) h2
    exact (sub_eq_zero.mp h1).symm
  have hmem : D S x ∈ M := by
    rw [← hx, ← hPS]
    exact M.starProjection_apply_mem _
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨a, fun i ↦ ?_⟩
  rw [dist_comm, dist_eq_norm] at ha
  exact (PiLp.norm_apply_le (ev a - D S x) i).trans_lt ha

/-- [For an irreducible representation ρ](hyp:hρ), [a self-adjoint bounded operator S](hyp:hS) and
[a finite family of vectors](hyp:v), [some ρ(a) with a self-adjoint is as close to S as desired on
these vectors](goal). -/
theorem IsIrreducibleAction.exists_isSelfAdjoint_norm_sub_lt [Finite ι]
    (hρ : IsIrreducibleAction ρ) {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (v : ι → H)
    {ε : ℝ} (hε : 0 < ε) : ∃ a, IsSelfAdjoint a ∧ ∀ i, ‖ρ a (v i) - S (v i)‖ < ε := by
  classical
  have := Fintype.ofFinite ι
  let E := PiLp 2 (fun _ : ι ↦ H)
  let ev (T : H →L[ℂ] H) : E := WithLp.toLp 2 fun i ↦ T (v i)
  let K : Set E := (fun a ↦ ev (ρ a)) '' {a | IsSelfAdjoint a}
  have hevadd (T T' : H →L[ℂ] H) : ev (T + T') = ev T + ev T' := rfl
  have hevsmul (r : ℝ) (T : H →L[ℂ] H) : ev ((r : ℂ) • T) = r • ev T := by
    ext i
    exact Complex.coe_smul r (T (v i))
  have hKconv : Convex ℝ K := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ r s hr hs hrs
    refine ⟨(r : ℂ) • a + (s : ℂ) • b, ?_, ?_⟩
    · have h1 (t : ℝ) {c : A} (hc : IsSelfAdjoint c) : IsSelfAdjoint ((t : ℂ) • c) :=
        IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) hc
      exact (h1 r ha).add (h1 s hb)
    · simp only [map_add, map_smul, hevadd, hevsmul]
  suffices h : ev S ∈ closure K by
    obtain ⟨_, ⟨a, ha, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp h ε hε
    refine ⟨a, ha, fun i ↦ ?_⟩
    rw [dist_comm, dist_eq_norm] at hd
    exact (PiLp.norm_apply_le (ev (ρ a) - ev S) i).trans_lt hd
  by_contra hcon
  obtain ⟨f, t, h1, h2⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    hKconv.closure isClosed_closure hcon
  obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℂ E).surjective f
  have hy (T : H →L[ℂ] H) :
      (InnerProductSpace.toDual ℂ E y) (ev T) = ∑ i, ⟪y i, T (v i)⟫_ℂ := by
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  -- The real part of the functional vanishes on the self-adjoint elements.
  have h3 (a : A) (ha : IsSelfAdjoint a) : (∑ i, ⟪y i, ρ a (v i)⟫_ℂ).re = 0 := by
    have h4 (r : ℝ) : r * (∑ i, ⟪y i, ρ a (v i)⟫_ℂ).re < t := by
      have h5 := h1 (ev (ρ ((r : ℂ) • a))) (subset_closure
        ⟨_, IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) ha, rfl⟩)
      have h6 : ∑ i, ⟪y i, ρ ((r : ℂ) • a) (v i)⟫_ℂ = r * ∑ i, ⟪y i, ρ a (v i)⟫_ℂ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_apply, inner_smul_right]
      rw [hy, h6] at h5
      exact (Complex.re_ofReal_mul r _).symm.trans_lt h5
    by_contra hne
    have h5 := h4 (t / (∑ i, ⟪y i, ρ a (v i)⟫_ℂ).re)
    rw [div_mul_cancel₀ _ hne] at h5
    exact lt_irrefl _ h5
  have ht : 0 < t := by simpa [hy] using h1 (ev (ρ 0)) (subset_closure ⟨0, .zero A, rfl⟩)
  have h4 : 0 < (∑ i, ⟪y i, S (v i)⟫_ℂ).re := ht.trans (by simpa [hy] using h2)
  -- Approximate S on the vectors v and y together.
  set R : ℝ := (∑ i, ⟪y i, S (v i)⟫_ℂ).re with hR
  let C : ℝ := ∑ i, (‖y i‖ + ‖v i‖) + 1
  have hC : 0 < C := by positivity
  obtain ⟨a, ha⟩ := hρ.exists_norm_sub_lt S (Sum.elim v fun i ↦ y i) (div_pos h4 hC)
  have hsymm (i : ι) : (⟪v i, S (y i)⟫_ℂ).re = (⟪y i, S (v i)⟫_ℂ).re := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hS.star_eq,
      ← inner_conj_symm, Complex.conj_re]
  have hstar (i : ι) : (⟪y i, ρ (a + star a) (v i)⟫_ℂ).re =
      (⟪y i, ρ a (v i)⟫_ℂ).re + (⟪v i, ρ a (y i)⟫_ℂ).re := by
    rw [map_add, add_apply, inner_add_right, Complex.add_re, map_star,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm (ρ a (y i)), Complex.conj_re]
  have h5 : ∑ i, ((⟪y i, ρ a (v i)⟫_ℂ).re + (⟪v i, ρ a (y i)⟫_ℂ).re) = 0 := by
    have h6 := h3 (a + star a) (.add_star_self a)
    rwa [Complex.re_sum, Finset.sum_congr rfl fun i _ ↦ hstar i] at h6
  have h6 (p q : H) (z : H) (hz : ‖p - q‖ < R / C) :
      (⟪z, q⟫_ℂ).re - ‖z‖ * (R / C) ≤ (⟪z, p⟫_ℂ).re := by
    have h7 : ‖⟪z, p - q⟫_ℂ‖ ≤ ‖z‖ * (R / C) :=
      (norm_inner_le_norm z (p - q)).trans (mul_le_mul_of_nonneg_left hz.le (norm_nonneg z))
    have h8 := (abs_le.mp ((Complex.abs_re_le_norm _).trans h7)).1
    rw [inner_sub_right, Complex.sub_re] at h8
    linarith
  have h7 : 2 * R - (C - 1) * (R / C) ≤ 0 := by
    rw [← h5]
    have h8 : 2 * R - (C - 1) * (R / C) =
        ∑ i, (((⟪y i, S (v i)⟫_ℂ).re - ‖y i‖ * (R / C)) +
          ((⟪v i, S (y i)⟫_ℂ).re - ‖v i‖ * (R / C))) := by
      simp only [hsymm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, C,
        add_sub_cancel_right, hR, Complex.re_sum]
      ring
    rw [h8]
    exact Finset.sum_le_sum fun i _ ↦ add_le_add (h6 _ _ _ (ha (.inl i))) (h6 _ _ _ (ha (.inr i)))
  have h8 : (C - 1) * (R / C) ≤ R := by
    rw [mul_div_assoc', div_le_iff₀ hC]
    nlinarith
  linarith

end Density

end Toolkit.Foundations.Operator
