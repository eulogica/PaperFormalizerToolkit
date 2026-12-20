module

public import Papers.LiminaryCharacterization20261113.Helpers.RankOneCornerFollowupScratch

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open scoped CStarAlgebra ComplexStarModule ZeroAtInfty

variable {X : Type} [TopologicalSpace X]

/-- [Acting on a vector by a scalar function through the scalar corner is the same as
applying the represented operator of that function's corner embedding](goal). -/
lemma scalarCornerHilbertAction_apply [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (f : ScalarFunctions X) (z : π.H) :
    scalarCornerHilbertAction π f z = π.ρ (scalarCornerEmbedding f) z := by
  rfl

/-- If [a scalar function is one on the closed support of another scalar function](hyp:hone),
then [their product equals the second function](goal). -/
lemma scalarCorner_mul_eq_right_of_one_on_tsupport [T2Space X]
    [LocallyCompactSpace X] {f g : ScalarFunctions X}
    (hone : ∀ x ∈ tsupport g, f x = 1) :
    f * g = g := by
  ext x
  by_cases hx : x ∈ tsupport g
  · change f x * g x = g x
    rw [hone x hx]
    simp
  · have hzero : g x = 0 := by
      by_contra hne
      apply hx
      exact subset_closure (by simpa only [Function.mem_support] using hne)
    simp [hzero]

/-- [The operator norm of the scalar-corner action of a function is at most the supremum
norm of that function](goal). -/
lemma scalarCornerHilbertAction_contractive [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (f : ScalarFunctions X) :
    ‖scalarCornerHilbertAction π f‖ ≤ ‖f‖ := by
  exact (NonUnitalStarAlgHom.norm_apply_le π.ρ _).trans
    (NonUnitalStarAlgHom.norm_apply_le (scalarCornerEmbedding (X := X)) f)

/-- If [a scalar function has absolute value at most one at every point](hyp:hf), then
[its scalar-corner action has operator norm at most one](goal). -/
lemma scalarCornerHilbertAction_norm_le_one_of_pointwise [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (f : ScalarFunctions X) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖scalarCornerHilbertAction π f‖ ≤ 1 := by
  have hfnorm : ‖f‖ ≤ 1 := by
    change ‖f.toBCF‖ ≤ 1
    exact (BoundedContinuousFunction.norm_le zero_le_one).mpr hf
  exact (scalarCornerHilbertAction_contractive π f).trans hfnorm

/-- If [multiplying a scalar function χ by η leaves χ unchanged](hyp:hmul), then
[the scalar-corner action of η fixes every vector obtained by acting with χ](goal). -/
lemma scalarCornerHilbertAction_fixes_of_mul_eq [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    {η χ : ScalarFunctions X} (hmul : η * χ = χ) (z : π.H) :
    scalarCornerHilbertAction π η (scalarCornerHilbertAction π χ z) =
      scalarCornerHilbertAction π χ z := by
  have hcontract : ∀ f : ScalarFunctions X,
      ‖scalarCornerHilbertAction π f‖ ≤ ‖f‖ :=
    scalarCornerHilbertAction_contractive π
  have herr := nonUnitalStarAlgHom_action_error_norm_le
    (scalarCornerHilbertAction π) hcontract η χ z
  have hle :
      ‖scalarCornerHilbertAction π η (scalarCornerHilbertAction π χ z) -
        scalarCornerHilbertAction π χ z‖ ≤ 0 := by
    simpa only [hmul, sub_self, norm_zero, zero_mul] using herr
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

set_option maxHeartbeats 1000000 in
/-- Suppose [χ has compact support](hyp:hχ) and [ψ has compact support](hyp:hψ), and their scalar-corner
actions [fix z](hyp:hχfix) and [fix w](hyp:hψfix), respectively. Then [there is a
compactly supported scalar function whose action has norm at most one and fixes
the sum of z and w](goal). -/
lemma scalarCornerFixedCutoff_exists_for_sum [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    {χ ψ : ScalarFunctions X} (hχ : HasCompactSupport χ)
    (hψ : HasCompactSupport ψ) (z w : π.H)
    (hχfix : scalarCornerHilbertAction π χ z = z)
    (hψfix : scalarCornerHilbertAction π ψ w = w) :
    ∃ η : ScalarFunctions X, HasCompactSupport η ∧
      ‖scalarCornerHilbertAction π η‖ ≤ 1 ∧
      scalarCornerHilbertAction π η (z + w) = z + w := by
  let K : Set X := tsupport χ ∪ tsupport ψ
  have hK : IsCompact K := hχ.union hψ
  obtain ⟨η, hη, hηpoint, hηone⟩ :=
    scalarC0_compact_cutoff_one_on (X := X) K hK
  have hηnorm : ‖scalarCornerHilbertAction π η‖ ≤ 1 :=
    scalarCornerHilbertAction_norm_le_one_of_pointwise π η hηpoint
  have hmulχ : η * χ = χ :=
    scalarCorner_mul_eq_right_of_one_on_tsupport
      (fun x hx ↦ hηone x (Set.mem_union_left (tsupport ψ) hx))
  have hmulψ : η * ψ = ψ :=
    scalarCorner_mul_eq_right_of_one_on_tsupport
      (fun x hx ↦ hηone x (Set.mem_union_right (tsupport χ) hx))
  have hηχ : scalarCornerHilbertAction π η
      (scalarCornerHilbertAction π χ z) = scalarCornerHilbertAction π χ z :=
    scalarCornerHilbertAction_fixes_of_mul_eq π hmulχ z
  have hηψ : scalarCornerHilbertAction π η
      (scalarCornerHilbertAction π ψ w) = scalarCornerHilbertAction π ψ w :=
    scalarCornerHilbertAction_fixes_of_mul_eq π hmulψ w
  have hz : scalarCornerHilbertAction π η z = z := by
    rw [← hχfix]
    exact hηχ
  have hw : scalarCornerHilbertAction π η w = w := by
    rw [← hψfix]
    exact hηψ
  refine ⟨η, hη, hηnorm, ?_⟩
  rw [map_add, hz, hw]

set_option maxHeartbeats 1000000 in
/-- For [an irreducible Hilbert-space representation π](hyp:π) of compact-operator fields
over [the space X](hyp:X), the [subspace of vectors fixed by compact cutoffs](goal)
consists of vectors fixed by some compactly supported scalar function whose
scalar-corner action has operator norm at most one. -/
noncomputable def scalarCornerFixedCutoffsSubmodule [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    Submodule ℂ π.H where
  carrier := {z | ∃ χ : ScalarFunctions X, HasCompactSupport χ ∧
    ‖scalarCornerHilbertAction π χ‖ ≤ 1 ∧
    scalarCornerHilbertAction π χ z = z}
  zero_mem' := by
    obtain ⟨χ, hχ, hχpoint, _⟩ :=
      scalarC0_compact_cutoff_one_on (X := X) ∅ isCompact_empty
    refine ⟨χ, hχ, scalarCornerHilbertAction_norm_le_one_of_pointwise π χ hχpoint, ?_⟩
    simp
  add_mem' := by
    intro z w hz hw
    rcases hz with ⟨χ, hχ, hχnorm, hχfix⟩
    rcases hw with ⟨ψ, hψ, hψnorm, hψfix⟩
    obtain ⟨η, hη, hηnorm, hηfix⟩ :=
      scalarCornerFixedCutoff_exists_for_sum π hχ hψ z w hχfix hψfix
    exact ⟨η, hη, hηnorm, hηfix⟩
  smul_mem' := by
    intro c z hz
    rcases hz with ⟨χ, hχ, hχnorm, hχfix⟩
    refine ⟨χ, hχ, hχnorm, ?_⟩
    rw [map_smul, hχfix]

/-- If [a scalar function g has compact support](hyp:hg), then [applying its scalar-corner
action to any vector gives a vector fixed by a compactly supported scalar cutoff
whose action has operator norm at most one](goal). -/
lemma scalarCorner_fixedCutoff_mem_of_compact_generator [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (g : ScalarFunctions X) (hg : HasCompactSupport g) (ξ : π.H) :
    scalarCornerHilbertAction π g ξ ∈ scalarCornerFixedCutoffsSubmodule π := by
  obtain ⟨η, hη, hηpoint, hone⟩ :=
    scalarC0_compact_cutoff_one_on (X := X) (tsupport g) hg
  have hηnorm : ‖scalarCornerHilbertAction π η‖ ≤ 1 :=
    scalarCornerHilbertAction_norm_le_one_of_pointwise π η hηpoint
  have hmul : η * g = g :=
    scalarCorner_mul_eq_right_of_one_on_tsupport hone
  refine ⟨η, hη, hηnorm, ?_⟩
  exact scalarCornerHilbertAction_fixes_of_mul_eq π hmul ξ

set_option maxHeartbeats 1000000 in
/-- [Every vector obtained by a scalar-corner action lies in the closure of the subspace
of vectors fixed by compactly supported scalar cutoffs with action norm at most one](goal). -/
lemma scalarCorner_range_vector_mem_closure_fixedCutoffs [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (g : ScalarFunctions X) (ξ : π.H) :
    scalarCornerHilbertAction π g ξ ∈
      closure (scalarCornerFixedCutoffsSubmodule π : Set π.H) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ : ℝ := ε / (‖ξ‖ + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨χ, hχ, _, hclose⟩ := scalarC0_compact_cutoff_approximation g δ hδ
  have hcompact_fun : HasCompactSupport ((χ : X → ℂ) * (g : X → ℂ)) :=
    HasCompactSupport.mul_right (f := (χ : X → ℂ)) (f' := (g : X → ℂ)) hχ
  have hcompact : HasCompactSupport (χ * g) := by
    change HasCompactSupport ((χ : X → ℂ) * (g : X → ℂ))
    exact hcompact_fun
  have hmem := scalarCorner_fixedCutoff_mem_of_compact_generator π (χ * g) hcompact ξ
  have hcontract : ∀ f : ScalarFunctions X,
      ‖scalarCornerHilbertAction π f‖ ≤ ‖f‖ :=
    scalarCornerHilbertAction_contractive π
  have haction : scalarCornerHilbertAction π g ξ -
      scalarCornerHilbertAction π (χ * g) ξ =
      scalarCornerHilbertAction π (g - χ * g) ξ := by
    rw [map_sub, ContinuousLinearMap.sub_apply]
  refine ⟨scalarCornerHilbertAction π (χ * g) ξ, hmem, ?_⟩
  rw [dist_eq_norm, haction]
  calc
    ‖scalarCornerHilbertAction π (g - χ * g) ξ‖ ≤
        ‖scalarCornerHilbertAction π (g - χ * g)‖ * ‖ξ‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖g - χ * g‖ * ‖ξ‖ :=
      mul_le_mul_of_nonneg_right (hcontract _) (norm_nonneg _)
    _ < ε := by
      calc
        _ ≤ δ * ‖ξ‖ := mul_le_mul_of_nonneg_right hclose.le (norm_nonneg _)
        _ < ε := by
          dsimp [δ]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [mul_pos hε (show 0 < ‖ξ‖ + 1 by positivity)]

set_option maxHeartbeats 1000000 in
/-- [The essential subspace of the scalar corner is contained in the closure of the
subspace of vectors fixed by compactly supported scalar cutoffs with action norm
at most one](goal). -/
lemma scalarCornerEssentialSpace_le_closure_fixedCutoffs [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    Helpers.hereditaryEssentialSpace (scalarCornerEmbedding (X := X)) π ≤
      (scalarCornerFixedCutoffsSubmodule π).topologicalClosure := by
  change (⨆ f : ScalarFunctions X,
      LinearMap.range (π.ρ (scalarCornerEmbedding f)).toLinearMap).topologicalClosure ≤ _
  apply Submodule.topologicalClosure_minimal
  · apply iSup_le
    intro f
    rintro y ⟨ξ, rfl⟩
    exact scalarCorner_range_vector_mem_closure_fixedCutoffs π f ξ
  · exact Submodule.isClosed_topologicalClosure _

/-- If [a continuous linear operator has norm at most one](hyp:hS) and [fixes y](hyp:hy),
then [its displacement of any vector z has norm at most twice the distance from z to y](goal). -/
lemma continuousLinearMap_error_bound_of_fixed_vector {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : H →L[ℂ] H) (y z : H) (hS : ‖S‖ ≤ 1) (hy : S y = y) :
    ‖S z - z‖ ≤ 2 * ‖z - y‖ := by
  have hid : S z - z = S (z - y) + (y - z) := by
    rw [map_sub, hy]
    abel
  rw [hid]
  calc
    ‖S (z - y) + (y - z)‖ ≤ ‖S (z - y)‖ + ‖y - z‖ := norm_add_le _ _
    _ ≤ ‖S‖ * ‖z - y‖ + ‖z - y‖ := by
      gcongr
      · exact ContinuousLinearMap.le_opNorm _ _
      · rw [norm_sub_rev]
    _ ≤ 2 * ‖z - y‖ := by
      have hmul := mul_le_mul_of_nonneg_right hS (norm_nonneg (z - y))
      calc
        _ ≤ 1 * ‖z - y‖ + ‖z - y‖ := add_le_add_left hmul _
        _ = 2 * ‖z - y‖ := by ring

/-- If [every represented algebra element sends a vector z to zero](hyp:h), then
[z is zero](goal). -/
lemma hilbertRepresentation_eq_zero_of_all_apply_eq_zero
    {A : Type} [NonUnitalCStarAlgebra A]
    (π : Helpers.HilbertRepresentation A) {z : π.H}
    (h : ∀ a : A, π.ρ a z = 0) : z = 0 := by
  let R := ⨆ a : A, LinearMap.range (π.ρ a).toLinearMap
  have hzorthR : z ∈ Rᗮ := by
    change z ∈ (⨆ a : A, LinearMap.range (π.ρ a).toLinearMap)ᗮ
    rw [← Submodule.iInf_orthogonal]
    change z ∈ ⨅ a : A, (LinearMap.range (π.ρ a).toLinearMap)ᗮ
    rw [Submodule.mem_iInf]
    intro a
    rw [ContinuousLinearMap.orthogonal_range]
    apply LinearMap.mem_ker.mpr
    have hstar : π.ρ (star a) z = 0 := h (star a)
    rw [map_star, ContinuousLinearMap.star_eq_adjoint] at hstar
    change (π.ρ a).adjoint.toLinearMap z = 0 at hstar
    exact hstar
  have hzorth : z ∈ R.topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure]
    exact hzorthR
  rw [Helpers.HilbertRepresentation.nondegenerate_operatorRanges π,
    Submodule.top_orthogonal_eq_bot] at hzorth
  simpa using hzorth

/-- For [a nonnegative real number a](hyp:ha) and [a positive real number ε](hyp:hε),
[the product of a and ε divided by a plus one is strictly less than ε](goal). -/
lemma nonneg_mul_div_add_one_lt {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    a * (ε / (a + 1)) < ε := by
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos hε (show 0 < a + 1 by linarith)]

set_option maxHeartbeats 1000000 in
/-- Suppose [scalar-corner actions approximate each vector in the corner's essential
subspace arbitrarily closely](hyp:happrox), and a subspace V [is closed](hyp:hV) and
[is invariant under all scalar-corner actions](hyp:hinv). If [z belongs to V](hyp:hzV)
and [to that essential subspace](hyp:hzE), then [applying any represented algebra
element to z and then any scalar-corner action produces a vector in V](goal). -/
lemma scalarCorner_closed_invariant_on_orbit_generators [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (happrox : ∀ z : π.H,
      z ∈ Helpers.hereditaryEssentialSpace (scalarCornerEmbedding (X := X)) π →
      ∀ ε : ℝ, 0 < ε → ∃ e : ScalarFunctions X,
        ‖scalarCornerHilbertAction π e z - z‖ < ε)
    (V : Submodule ℂ π.H) (hV : IsClosed (V : Set π.H))
    (hinv : ∀ f : ScalarFunctions X, ∀ z ∈ V,
      π.ρ (scalarCornerEmbedding f) z ∈ V)
    (z : π.H)
    (hzV : z ∈ V)
    (hzE : z ∈ Helpers.hereditaryEssentialSpace (scalarCornerEmbedding (X := X)) π) :
    ∀ f : ScalarFunctions X, ∀ a : CompactOperatorFields X,
      π.ρ (scalarCornerEmbedding f) (π.ρ a z) ∈ V := by
  intro f a
  let T : π.H →L[ℂ] π.H := π.ρ (scalarCornerEmbedding f * a)
  have htarget :
      π.ρ (scalarCornerEmbedding f) (π.ρ a z) = T z := by
    simp only [T, map_mul, mul_apply_eq_comp]
  have hcloseV : T z ∈ closure (V : Set π.H) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let δ : ℝ := ε / (‖T‖ + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨e, heclose⟩ := happrox z hzE δ hδ
    have hinput : dist z (π.ρ (scalarCornerEmbedding e) z) < δ := by
      rw [← scalarCornerHilbertAction_apply]
      simpa only [dist_eq_norm, norm_sub_rev] using heclose
    have hact : T (π.ρ (scalarCornerEmbedding e) z) =
        π.ρ (scalarCornerEmbedding f * a * scalarCornerEmbedding e) z := by
      simp only [T, map_mul, mul_apply_eq_comp]
    have htotal : π.ρ (scalarCornerEmbedding f * a * scalarCornerEmbedding e) z =
        π.ρ (scalarCornerEmbedding (f * scalarCornerCoefficient a * e)) z :=
      congrArg (fun c : CompactOperatorFields X ↦ π.ρ c z)
        (scalarCornerEmbedding_sandwich f e a)
    have hmember : T (π.ρ (scalarCornerEmbedding e) z) ∈ V := by
      have hEq : T (π.ρ (scalarCornerEmbedding e) z) =
          π.ρ (scalarCornerEmbedding (f * scalarCornerCoefficient a * e)) z := by
        calc
          _ = π.ρ (scalarCornerEmbedding f * a * scalarCornerEmbedding e) z := hact
          _ = π.ρ (scalarCornerEmbedding (f * scalarCornerCoefficient a * e)) z := htotal
      rw [hEq]
      exact hinv (f * scalarCornerCoefficient a * e) z hzV
    refine ⟨T (π.ρ (scalarCornerEmbedding e) z), hmember, ?_⟩
    calc
      dist (T z) (T (π.ρ (scalarCornerEmbedding e) z)) ≤
          ‖T‖ * dist z (π.ρ (scalarCornerEmbedding e) z) := T.dist_le_opNorm _ _
      _ ≤ ‖T‖ * δ := mul_le_mul_of_nonneg_left hinput.le (norm_nonneg _)
      _ < ε := by
        have hlt := nonneg_mul_div_add_one_lt (norm_nonneg T) hε
        simpa [δ] using hlt
  have hclosedSubset : closure (V : Set π.H) ⊆ V :=
    closure_minimal (Set.Subset.rfl) hV
  rw [htarget]
  exact hclosedSubset hcloseV

set_option maxHeartbeats 1000000 in
/-- For [a vector z in the scalar corner's essential subspace](hyp:hz) and
[a positive tolerance ε](hyp:hε), [there is a compactly supported scalar function
whose action has norm at most one and moves z by less than ε](goal). -/
lemma scalarCornerEssentialSpace_cutoff_approximation [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (z : π.H)
    (hz : z ∈ Helpers.hereditaryEssentialSpace (scalarCornerEmbedding (X := X)) π)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ χ : ScalarFunctions X, HasCompactSupport χ ∧
      ‖scalarCornerHilbertAction π χ‖ ≤ 1 ∧
      ‖scalarCornerHilbertAction π χ z - z‖ < ε := by
  have hzclosure : z ∈ closure (scalarCornerFixedCutoffsSubmodule π : Set π.H) :=
    scalarCornerEssentialSpace_le_closure_fixedCutoffs π hz
  obtain ⟨y, hy, hclose⟩ :=
    Metric.mem_closure_iff.mp hzclosure (ε / 3) (by positivity)
  rcases hy with ⟨χ, hχ, hχnorm, hχfix⟩
  have herror := continuousLinearMap_error_bound_of_fixed_vector
    (scalarCornerHilbertAction π χ) y z hχnorm hχfix
  have hclose' : ‖z - y‖ < ε / 3 := by
    simpa [dist_eq_norm] using hclose
  refine ⟨χ, hχ, hχnorm, ?_⟩
  calc
    ‖scalarCornerHilbertAction π χ z - z‖ ≤ 2 * ‖z - y‖ := herror
    _ < ε := by nlinarith

set_option maxHeartbeats 1000000 in
/-- If [a subspace V is closed](hyp:hV), [is contained in the scalar corner's essential
subspace](hyp:hVE), and [is invariant under every scalar-corner action](hyp:hinv), then
[V is either zero or the entire essential subspace of the scalar corner](goal). -/
lemma scalarCornerEssentialSpace_invariant_irreducible_from_c0_cutoffs
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (V : Submodule ℂ π.H) (hV : IsClosed (V : Set π.H))
    (hVE : V ≤ Helpers.hereditaryEssentialSpace (scalarCornerEmbedding (X := X)) π)
    (hinv : ∀ f : ScalarFunctions X, ∀ z ∈ V,
      π.ρ (scalarCornerEmbedding f) z ∈ V) :
    V = ⊥ ∨ V = Helpers.hereditaryEssentialSpace (scalarCornerEmbedding (X := X)) π := by
  classical
  let E := Helpers.hereditaryEssentialSpace (scalarCornerEmbedding (X := X)) π
  by_cases hbot : V = ⊥
  · exact Or.inl hbot
  right
  have hex : ∃ z : π.H, z ∈ V ∧ z ≠ 0 := by
    by_contra hn
    apply hbot
    apply le_antisymm _ bot_le
    intro z hz
    by_contra hzne
    exact hn ⟨z, hz, hzne⟩
  obtain ⟨z, hzV, hzne⟩ := hex
  let S : Submodule ℂ π.H := Submodule.span ℂ
    (Set.range fun a : CompactOperatorFields X ↦ π.ρ a z)
  let W := S.topologicalClosure
  have hWclosed : IsClosed (W : Set π.H) := Submodule.isClosed_topologicalClosure S
  have hWinv : ∀ a : CompactOperatorFields X, ∀ y ∈ W, π.ρ a y ∈ W := by
    intro a y hy
    have hle : S ≤ W.comap (π.ρ a).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b, rfl⟩
      change π.ρ a (π.ρ b z) ∈ W
      have hmul : π.ρ (a * b) z = π.ρ a (π.ρ b z) := by
        rw [map_mul, mul_apply_eq_comp]
      rw [← hmul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a * b, rfl⟩)
    have hclosed : IsClosed ((W.comap (π.ρ a).toLinearMap : Submodule ℂ π.H) : Set π.H) :=
      hWclosed.preimage (π.ρ a).continuous
    have hclosure := Submodule.topologicalClosure_minimal _ hle hclosed
    exact hclosure hy
  have hWtop : W = ⊤ := by
    rcases π.irreducible W hWclosed hWinv with hbot' | htop
    · have hforall : ∀ a : CompactOperatorFields X, π.ρ a z = 0 := by
        intro a
        have hzW : π.ρ a z ∈ W := Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨a, rfl⟩)
        rw [hbot'] at hzW
        simpa using hzW
      have hzero := hilbertRepresentation_eq_zero_of_all_apply_eq_zero π hforall
      exact False.elim (hzne hzero)
    · exact htop
  have hgenerator : ∀ f : ScalarFunctions X, ∀ a : CompactOperatorFields X,
      π.ρ (scalarCornerEmbedding f) (π.ρ a z) ∈ V :=
    scalarCorner_closed_invariant_on_orbit_generators π
      (fun y hy ε hε => by
        obtain ⟨χ, hχcompact, hχnorm, hχclose⟩ :=
          scalarCornerEssentialSpace_cutoff_approximation π y hy ε hε
        exact ⟨χ, hχclose⟩)
      V hV hinv z hzV (hVE hzV)
  have hall : ∀ f : ScalarFunctions X, ∀ y : π.H,
      π.ρ (scalarCornerEmbedding f) y ∈ V := by
    intro f y
    let T := π.ρ (scalarCornerEmbedding f)
    have hspan : S ≤ V.comap T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro v ⟨a, rfl⟩
      exact hgenerator f a
    have hclosed : IsClosed ((V.comap T.toLinearMap : Submodule ℂ π.H) : Set π.H) :=
      hV.preimage T.continuous
    have hclosure : S.topologicalClosure ≤ V.comap T.toLinearMap :=
      Submodule.topologicalClosure_minimal S hspan hclosed
    change W ≤ V.comap T.toLinearMap at hclosure
    rw [hWtop] at hclosure
    exact hclosure (by simp)
  have hE : E ≤ V := by
    change (⨆ f : ScalarFunctions X,
      LinearMap.range (π.ρ (scalarCornerEmbedding f)).toLinearMap).topologicalClosure ≤ V
    apply Submodule.topologicalClosure_minimal
    · apply iSup_le
      intro f
      rintro y ⟨u, rfl⟩
      exact hall f u
    · exact hV
  exact le_antisymm hVE hE

end Papers.LiminaryCharacterization20261113
