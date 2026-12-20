module

public import Papers.LiminaryCharacterization20261113.T7

/-! # Direct-sum realization properties and prescribed Pedersen lengths

The open coordinate spectra assemble into a disjoint union. This preserves the
countability and Hausdorff properties required for the cofinal length construction.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped ENNReal

-- @node: c0SpectrumComponent_index_eq
/-- If [two irreducible representation classes from coordinate algebras give the
same class in the direct sum](hyp:h), then [their coordinate indices are equal](goal). -/
lemma c0SpectrumComponent_index_eq {ι : Type} (D : ι → Type)
    [∀ i, NonUnitalCStarAlgebra (D i)] {i j : ι}
    (s : Spectrum (D i)) (t : Spectrum (D j))
    (h : c0SpectrumComponent D i s = c0SpectrumComponent D j t) : i = j := by
  classical
  by_contra hij
  obtain ⟨π, rfl⟩ := Quotient.exists_rep s
  obtain ⟨a, ha⟩ := π.exists_nonzero_action
  have hi : c0SpectrumComponent D i (Quotient.mk _ π) ∈
      kernelOpen (c0NonunitalSingle D i a) := by
    change (Quotient.mk _ π : Spectrum (D i)) ∈
      c0SpectrumComponent D i ⁻¹' kernelOpen (c0NonunitalSingle D i a)
    rw [c0SpectrumComponent_preimage_kernelOpen]
    change π.ρ ((c0NonunitalSingle D i a).1 i) ≠ 0
    simpa only [c0NonunitalSingle, lp.single_apply_self] using ha
  rw [h] at hi
  rw [← Set.mem_preimage, c0SpectrumComponent_preimage_kernelOpen] at hi
  have hz : (c0NonunitalSingle D i a).1 j = 0 := lp.single_apply_ne ∞ i a (Ne.symm hij)
  rw [hz] at hi
  obtain ⟨σ, rfl⟩ := Quotient.exists_rep t
  exact hi (map_zero σ.ρ)

-- @node: c0SpectrumSigmaHomeomorph
/-- For [a family of C*-algebras](hyp:D), this defines [a homeomorphism from the
disjoint union of their spectra onto the spectrum of their direct sum](goal),
[sending each coordinate class to its induced class in the sum](step:1). -/
noncomputable def c0SpectrumSigmaHomeomorph {ι : Type} (D : ι → Type)
    [∀ i, NonUnitalCStarAlgebra (D i)] :
    (Σ i, Spectrum (D i)) ≃ₜ Spectrum (c0Sum D) := by
  let f : (Σ i, Spectrum (D i)) → Spectrum (c0Sum D) :=
    fun s ↦ c0SpectrumComponent D s.1 s.2
  have hinj : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    have hij := c0SpectrumComponent_index_eq D s t h
    subst j
    have hst := c0SpectrumComponent_injective D i h
    change s = t at hst
    subst t
    rfl
  have hsurj : Function.Surjective f := by
    intro t
    obtain ⟨i, s, hs⟩ := c0SpectrumComponent_cover D t
    exact ⟨⟨i, s⟩, hs⟩
  exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    (continuous_sigma fun i ↦ (c0SpectrumComponent_isOpenEmbedding D i).continuous)
    (isOpenMap_sigma.mpr fun i ↦ (c0SpectrumComponent_isOpenEmbedding D i).isOpenMap)

-- @node: c0Sum_goodRealization
/-- If [each algebra in a sequence is nonzero, separable, type I with finite-dimensional
irreducible representations, approximately finite-dimensional, and has countable Hausdorff
spectrum](hyp:hD), then [their direct sum has all these properties](goal). -/
lemma c0Sum_goodRealization (D : ℕ → BundledUnitalCStar)
    (hD : ∀ n, GoodRealization (D n).1) :
    GoodRealization (c0Sum (fun n ↦ (D n).1)) := by
  have : Nontrivial (D 0).1 := (hD 0).1
  have : ∀ n, Countable (Spectrum (D n).1) := fun n ↦ (hD n).2.2.2.2.1
  have : ∀ n, T2Space (Spectrum (D n).1) := fun n ↦ (hD n).2.2.2.2.2
  let e := c0SpectrumSigmaHomeomorph (fun n ↦ (D n).1)
  exact ⟨(c0NonunitalEvaluation_surjective (fun n ↦ (D n).1) 0).nontrivial,
    c0Sum_separability D (fun n ↦ (hD n).2.1),
    c0Nonunital_isPreliminary _ (fun n ↦ (hD n).2.2.1),
    c0Sum_isAF D (fun n ↦ (hD n).2.2.2.1), e.surjective.countable, e.t2Space⟩

-- @node: successor_pedersen_length_realization
/-- Assume [the chosen ordinal sequences are nondecreasing, lie below their stages,
and have successor heights cofinal in each positive countable stage](hyp:hβ),
[the Archbold–Somerset trace estimate holds](hyp:htrace), and [the Hida–Koszmider
criterion equating scatteredness with countable self-adjoint spectra holds for the recursive
family](hyp:hscattered). For [a nonzero countable successor ordinal](hyp:hη),
[there is a nonzero separable unital approximately finite-dimensional type I algebra
with finite-dimensional irreducible representations and countable compact Hausdorff spectrum
whose Pedersen length is that ordinal](goal). -/
lemma successor_pedersen_length_realization
    (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)
    (htrace : ArchboldSomersetTraceEstimate.{0, 1})
    (hscattered : HidaKoszmiderScatteredCriterion β hβ)
    (η : Ordinal.{1}) (hη : η ∈ nonzeroCountableSuccessors) :
    ∃ B : BundledUnitalCStar, GoodUnitalRealization B ∧ pedersenLength B.1 = η := by
  obtain ⟨_, hcount, α, rfl⟩ := hη
  have hα : α < omegaOne := lt_trans (lt_add_one α) hcount
  obtain ⟨hg, hlen, _⟩ := successor_realization β hβ htrace hscattered α hα
  exact ⟨realizationAlgebra β hβ α, hg, hlen⟩

-- @node: limit_pedersen_length_realization
/-- Assume [the chosen ordinal sequences are nondecreasing, lie below their stages,
and have successor heights cofinal in each positive countable stage](hyp:hβ),
[the Archbold–Somerset trace estimate holds](hyp:htrace), and [the Hida–Koszmider
scatteredness criterion holds for the recursive family](hyp:hscattered). If the target ordinal
is [positive](hyp:hpos), [countable](hyp:hcount), and [a limit ordinal](hyp:_hlimit),
[there is a sequence of countable ordinals below it whose successor heights have that
supremum, such that the direct sum of the corresponding recursive algebras is nonzero,
separable, approximately finite-dimensional and type I with finite-dimensional irreducible
representations, has countable Hausdorff spectrum, and has the target Pedersen length](goal). -/
lemma limit_pedersen_length_realization
    (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)
    (htrace : ArchboldSomersetTraceEstimate.{0, 1})
    (hscattered : HidaKoszmiderScatteredCriterion β hβ)
    (η : Ordinal.{1}) (hpos : 0 < η) (hcount : η < omegaOne)
    (_hlimit : Order.IsSuccLimit η) :
    ∃ a : ℕ → Ordinal.{1}, (∀ n, a n < η ∧ a n < omegaOne) ∧
      (⨆ n, a n + 1) = η ∧
      GoodRealization (c0Sum (fun n ↦ (realizationAlgebra β hβ (a n)).1)) ∧
      pedersenLength (c0Sum (fun n ↦ (realizationAlgebra β hβ (a n)).1)) = η := by
  have hcof := hβ η hpos hcount
  have hstage (n : ℕ) := successor_realization β hβ htrace hscattered (β η n)
    (lt_trans (hcof.2.1 n) hcount)
  refine ⟨β η, fun n ↦ ⟨hcof.2.1 n, lt_trans (hcof.2.1 n) hcount⟩,
    hcof.2.2, c0Sum_goodRealization _ (fun n ↦ (hstage n).choose.1), ?_⟩
  have hex (n : ℕ) : ∃ α : Ordinal.{1},
      weightDerivative (dimensionWeight (realizationAlgebra β hβ (β η n)).1) α = ∅ := by
    obtain ⟨_, _, _, _, hlast, _⟩ := hstage n
    exact ⟨β η n + 1, weightDerivative_succ_eq_empty_of_singleton _ _ _ hlast⟩
  rw [c0Nonunital_pedersenLength _ hex]
  calc
    (⨆ n, pedersenLength (realizationAlgebra β hβ (β η n)).1) =
        ⨆ n, β η n + 1 := by
      congr 1
      funext n
      exact (hstage n).choose_spec.1
    _ = η := hcof.2.2

end Papers.LiminaryCharacterization20261113
