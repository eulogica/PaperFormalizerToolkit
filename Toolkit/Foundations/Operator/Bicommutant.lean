module

public import Toolkit.Foundations.Operator.IrreducibleDensity

/-!
# Von Neumann's bicommutant theorem

Let ρ be a representation of a C*-algebra A on a Hilbert space H such that no nonzero vector is
annihilated by all ρ(a). If a bounded operator S commutes with every operator that commutes with
all ρ(a), then on finitely many vectors S is approximated by operators ρ(a) (J. von Neumann, *Zur
Algebra der Funktionaloperationen und Theorie der normalen Operatoren*, Math. Ann. 102 (1930),
370–427).

The proof projects a finite power of H onto the closure of an orbit; the matrix entries of the
projection commute with all ρ(a), so they commute with S.
-/

@[expose] public section

universe u v w

namespace Toolkit.Foundations.Operator

open Set
open scoped InnerProductSpace ComplexOrder

variable {A : Type u} [NonUnitalCStarAlgebra A] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- **Von Neumann's bicommutant theorem**: let ρ be [a representation that annihilates no nonzero
vector](hyp:hρ) and S [a bounded operator that commutes with everything commuting with ρ](hyp:hS).
For [a finite family of vectors](hyp:v) and [ε > 0](hyp:hε), [some ρ(a) is within ε of S on these
vectors](goal). -/
theorem exists_norm_sub_lt_of_bicommutant {ι : Type w} [Finite ι]
    (hρ : ∀ ξ : H, (∀ a, ρ a ξ = 0) → ξ = 0) {S : H →L[ℂ] H}
    (hS : ∀ T : H →L[ℂ] H, (∀ a y, T (ρ a y) = ρ a (T y)) → ∀ y, T (S y) = S (T y))
    (v : ι → H) {ε : ℝ} (hε : 0 < ε) : ∃ a, ∀ i, ‖ρ a (v i) - S (v i)‖ < ε := by
  classical
  have := Fintype.ofFinite ι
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
  -- The matrix entries of the projection lie in the commutant.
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
  let c (i j : ι) : H →L[ℂ] H := (PiLp.proj 2 (fun _ : ι ↦ H) i).comp (P.comp (inc j))
  have hcS (i j : ι) (y : H) : c i j (S y) = S (c i j y) := by
    refine hS (c i j) (fun a z ↦ ?_) y
    change P (inc j (ρ a z)) i = ρ a (P (inc j z) i)
    rw [← hinc, hP]
    rfl
  have hPS (e : E) : P (D S e) = D S (P e) := by
    have h1 (f : E) (i : ι) : P f i = ∑ j, c i j (f j) := by
      conv_lhs => rw [hsum f, map_sum]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rfl
    ext i
    rw [h1]
    change _ = S (P e i)
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hcS i j (e j)
  -- The orbit vector itself lies in the closure of the orbit.
  have hx : P x = x := by
    have h1 : x - P x = 0 := by
      ext i
      refine hρ _ fun a ↦ ?_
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

end Toolkit.Foundations.Operator
