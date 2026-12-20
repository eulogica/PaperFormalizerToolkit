module

public import Papers.LiminaryCharacterization20261113.Helpers.AFUnitization

/-! # AF approximation of countable direct sums

A common finite set of coordinates controls the tails of finitely many c₀ sections.
Approximate their remaining coordinates in finite-dimensional algebras.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Filter Helpers
open scoped Topology ENNReal

-- @node: afC0Subalgebra
/-- For [a sequence of unital complex C*-algebras](hyp:D), [a finite set of indices](hyp:s),
and [a star subalgebra in each coordinate](hyp:B), the [finite-support subalgebra](goal)
consists of sections that [belong to the chosen subalgebra at every coordinate](step:1)
and [are zero outside the finite set](step:2). -/
noncomputable def afC0Subalgebra (D : ℕ → BundledUnitalCStar) (s : Finset ℕ)
    (B : ∀ n, NonUnitalStarSubalgebra ℂ (D n).1) :
    NonUnitalStarSubalgebra ℂ (c0Sum (fun n ↦ (D n).1)) where
  carrier := {x | (∀ n, x.1 n ∈ B n) ∧ ∀ n, n ∉ s → x.1 n = 0}
  zero_mem' := ⟨fun n ↦ (B n).zero_mem, fun _ _ ↦ rfl⟩
  add_mem' {x y} hx hy := by
    constructor
    · intro n
      change c0SumCoordinate D n (x + y) ∈ B n
      rw [map_add]
      exact (B n).add_mem (hx.1 n) (hy.1 n)
    · intro n hn
      change c0SumCoordinate D n (x + y) = 0
      rw [map_add, show c0SumCoordinate D n x = 0 from hx.2 n hn,
        show c0SumCoordinate D n y = 0 from hy.2 n hn, add_zero]
  mul_mem' {x y} hx hy := by
    constructor
    · intro n
      change c0SumCoordinate D n (x * y) ∈ B n
      rw [map_mul]
      exact (B n).mul_mem (hx.1 n) (hy.1 n)
    · intro n hn
      change c0SumCoordinate D n (x * y) = 0
      rw [map_mul, show c0SumCoordinate D n x = 0 from hx.2 n hn, zero_mul]
  smul_mem' c x hx := by
    constructor
    · intro n
      change c0SumCoordinate D n (c • x) ∈ B n
      rw [map_smul]
      exact (B n).smul_mem c (hx.1 n)
    · intro n hn
      change c0SumCoordinate D n (c • x) = 0
      rw [map_smul, show c0SumCoordinate D n x = 0 from hx.2 n hn, smul_zero]
  star_mem' {x} hx := by
    constructor
    · intro n
      change c0SumCoordinate D n (star x) ∈ B n
      rw [map_star]
      exact (B n).star_mem' (hx.1 n)
    · intro n hn
      change c0SumCoordinate D n (star x) = 0
      rw [map_star, show c0SumCoordinate D n x = 0 from hx.2 n hn, star_zero]

-- @node: afC0Subalgebra_finiteDimensional
/-- For [a sequence of unital complex C*-algebras](hyp:D), [a finite set of indices](hyp:s),
and [finite-dimensional coordinate star subalgebras](hyp:B),
[the subalgebra supported on those indices is finite-dimensional over the complex numbers](goal). -/
lemma afC0Subalgebra_finiteDimensional (D : ℕ → BundledUnitalCStar) (s : Finset ℕ)
    (B : ∀ n, NonUnitalStarSubalgebra ℂ (D n).1)
    [∀ n, FiniteDimensional ℂ (B n)] : FiniteDimensional ℂ (afC0Subalgebra D s B) := by
  let f : afC0Subalgebra D s B →ₗ[ℂ] (∀ n : s, B n.1) :=
    { toFun := fun x n ↦ ⟨x.1.1 n.1, x.2.1 n.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply FiniteDimensional.of_injective f
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  apply lp.ext
  funext n
  by_cases hn : n ∈ s
  · exact congrArg (fun z : ∀ n : s, B n.1 ↦ (z ⟨n, hn⟩ : (D n).1)) h
  · exact (x.2.2 n hn).trans (y.2.2 n hn).symm

-- @node: afC0_sum_single_apply
/-- For [a sequence of unital complex C*-algebras](hyp:D), [a finite set of indices](hyp:s),
[one element in each coordinate algebra](hyp:a), and [an index at which to evaluate](hyp:m),
[the sum of the single-coordinate sections over the finite set has the chosen value at that
index if the index belongs to the set, and zero otherwise](goal). -/
lemma afC0_sum_single_apply (D : ℕ → BundledUnitalCStar) (s : Finset ℕ)
    (a : ∀ n, (D n).1) (m : ℕ) :
    (∑ n ∈ s, c0SumSingle D n (a n)).1 m = if m ∈ s then a m else 0 := by
  classical
  have hcoe : (∑ n ∈ s, c0SumSingle D n (a n)).1 =
      ∑ n ∈ s, lp.single ∞ n (a n) :=
    map_sum (c0Sum (fun n ↦ (D n).1)).subtype _ _
  rw [hcoe]
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Finset.sum_pi_single]

-- @node: c0Sum_isAF
/-- For [a sequence of unital complex C*-algebras](hyp:D), if [each coordinate algebra admits
arbitrarily accurate simultaneous approximation of finite sets by finite-dimensional star
subalgebras](hyp:hD), then [their c₀ direct sum has the same approximation property](goal). -/
lemma c0Sum_isAF (D : ℕ → BundledUnitalCStar) (hD : ∀ n, IsAF (D n).1) :
    IsAF (c0Sum (fun n ↦ (D n).1)) := by
  classical
  intro F ε hε
  have htail (x : c0Sum (fun n ↦ (D n).1)) :
      {n | ¬ ‖x.1 n‖ < ε / 2}.Finite :=
    eventually_cofinite.mp ((tendsto_order.mp x.2).2 _ (half_pos hε))
  let s := F.biUnion fun x ↦ (htail x).toFinset
  have hsmall (x) (hx : x ∈ F) (n) (hn : n ∉ s) : ‖x.1 n‖ < ε / 2 := by
    by_contra h
    apply hn
    exact Finset.mem_biUnion.mpr ⟨x, hx, by simpa using h⟩
  have happ (n : ℕ) := hD n (F.image fun x ↦ x.1 n) (ε / 2) (half_pos hε)
  choose B hB hb using happ
  have : ∀ n, FiniteDimensional ℂ (B n) := hB
  refine ⟨afC0Subalgebra D s B, afC0Subalgebra_finiteDimensional D s B, ?_⟩
  intro x hx
  have hex (n : ℕ) : ∃ b : B n, ‖x.1 n - (b : (D n).1)‖ < ε / 2 :=
    hb n (x.1 n) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  choose b hb' using hex
  let y := ∑ n ∈ s, c0SumSingle D n (b n : (D n).1)
  have hy : y ∈ afC0Subalgebra D s B := by
    constructor
    · intro n
      change y.1 n ∈ B n
      dsimp only [y]
      rw [afC0_sum_single_apply]
      split_ifs
      · exact (b n).2
      · exact (B n).zero_mem
    · intro n hn
      dsimp only [y]
      rw [afC0_sum_single_apply, if_neg hn]
  refine ⟨⟨y, hy⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  change ‖x.1 - y.1‖ ≤ ε / 2
  apply lp.norm_le_of_forall_le (half_pos hε).le
  intro n
  change ‖x.1 n - y.1 n‖ ≤ ε / 2
  dsimp only [y]
  rw [afC0_sum_single_apply]
  by_cases hn : n ∈ s
  · rw [if_pos hn]
    exact (hb' n).le
  · rw [if_neg hn, sub_zero]
    exact (hsmall x hx n hn).le

end Papers.LiminaryCharacterization20261113

