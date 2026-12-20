module

public import Papers.LiminaryCharacterization20261113.Helpers.PedersenRealizationLengths

/-! # Finite matrix remainders and cofinal Pedersen rank realizations

Division by omega writes a successor as an omega multiple plus a positive finite
remainder. Matrix amplification realizes this remainder, and direct sums realize
the supremum of a cofinal sequence of successors.
-/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

-- @node: matrixUnital_goodRealization
/-- If [a unital algebra is nonzero, separable, approximately finite-dimensional and type I
with finite-dimensional irreducible representations and countable compact Hausdorff
spectrum](hyp:hB), and [the matrix size is positive](hyp:hd), then [its matrix algebra
has all these properties](goal). -/
lemma matrixUnital_goodRealization (B : BundledUnitalCStar)
    (hB : GoodUnitalRealization B) (d : ℕ) (hd : 0 < d) :
    GoodUnitalRealization (matrixUnitalAlgebra B d) := by
  have : Nontrivial B.1 := hB.1.1
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Countable (Spectrum B.1) := hB.1.2.2.2.2.1
  have : T2Space (Spectrum B.1) := hB.1.2.2.2.2.2
  have : CompactSpace (Spectrum B.1) := hB.2
  obtain ⟨e, _⟩ := matrixUnital_spectrum_correspondence hB.1.2.2.1 ⟨0, hd⟩
  exact ⟨⟨by
      change Nontrivial (CStarMatrix (Fin d) (Fin d) B.1)
      infer_instance,
    matrixAlgebra_separability hB.1.2.1 d,
    matrixUnital_isPreliminary hB.1.2.2.1 hd,
    matrixAlgebra_isAF hB.1.2.2.2.1 d, e.injective.countable, e.symm.t2Space⟩,
    e.symm.compactSpace⟩

-- @node: amplified_recursive_pedersen_rank
/-- Assume [the chosen ordinal sequences are nondecreasing, lie below their stages,
and have successor heights cofinal in each positive countable stage](hyp:hβ),
[the Archbold–Somerset trace estimate holds](hyp:htrace), and [the Hida–Koszmider
scatteredness criterion holds for the recursive family](hyp:hscattered). At [a countable
ordinal stage](hyp:hα) and [a positive matrix size](hyp:hd), [the Pedersen rank of the
matrix amplification of the recursive algebra equals omega times the stage plus the matrix
size](goal). -/
lemma amplified_recursive_pedersen_rank
    (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)
    (htrace : ArchboldSomersetTraceEstimate.{0, 1})
    (hscattered : HidaKoszmiderScatteredCriterion β hβ)
    (α : Ordinal.{1}) (hα : α < omegaOne) (d : ℕ) (hd : 0 < d) :
    pedersenRank (matrixUnitalAlgebra (realizationAlgebra β hβ α) d).1 =
      omegaMul α + (d : Ordinal.{1}) := by
  obtain ⟨hg, _, _, _, hlast, _⟩ := successor_realization β hβ htrace hscattered α hα
  have hne := matrixUnital_weightDerivative_nonempty hg.1.2.2.1 ⟨0, hd⟩ α
    (hlast ▸ Set.singleton_nonempty _)
  obtain ⟨q, hq, hcorner⟩ := matrixUnital_weightDerivative_singleton_of_nonempty
    hg.1.2.2.1 ⟨0, hd⟩ α (distinguishedPoint hβ α) hlast hne
  have hdim : dimensionWeight (matrixUnitalAlgebra
      (⟨(realizationAlgebra β hβ α).1, inferInstance⟩ : BundledUnitalCStar) d).1 q =
      (d : ℕ∞) := by
    rw [amplificationCornerSpectrum_dimension hg.1.2.2.1.1 ⟨0, hd⟩,
      hcorner, distinguishedPoint_dimensionWeight, mul_one]
  change spaceRank (dimensionWeight (matrixUnitalAlgebra
    (⟨(realizationAlgebra β hβ α).1, inferInstance⟩ : BundledUnitalCStar) d).1) = _
  rw [spaceRank_eq_of_singleton_derivative _ dimensionWeight_pos α q hq,
    hdim, ENat.toNat_natCast]

-- @node: countable_successor_omega_decomposition
/-- For [a nonzero countable successor ordinal](hyp:hη), [there are a countable
ordinal and a positive natural number such that the original ordinal equals omega
times that countable ordinal plus that natural number](goal). -/
lemma countable_successor_omega_decomposition (η : Ordinal.{1})
    (hη : η ∈ nonzeroCountableSuccessors) :
    ∃ α < omegaOne, ∃ d : ℕ, 0 < d ∧ η = omegaMul α + (d : Ordinal.{1}) := by
  obtain ⟨_, hcount, δ, rfl⟩ := hη
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt δ Ordinal.omega0_ne_zero)
  have hdiv : δ / Ordinal.omega0 ≤ δ :=
    Ordinal.div_le_of_le_mul (Ordinal.le_mul_right δ Ordinal.omega0_pos)
  refine ⟨δ / Ordinal.omega0, lt_of_le_of_lt hdiv
    (lt_trans (lt_add_one δ) hcount), n + 1, Nat.succ_pos n, ?_⟩
  have hdecomp := Ordinal.div_add_mod δ Ordinal.omega0
  rw [hn] at hdecomp
  change δ + 1 = Ordinal.omega0 * (δ / Ordinal.omega0) + ((n + 1 : ℕ) : Ordinal.{1})
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hdecomp]

-- @node: successor_pedersen_rank_realization
/-- Assume [the chosen ordinal sequences are nondecreasing, lie below their stages,
and have successor heights cofinal in each positive countable stage](hyp:hβ),
[the Archbold–Somerset trace estimate holds](hyp:htrace), and [the Hida–Koszmider
scatteredness criterion holds for the recursive family](hyp:hscattered). For [a nonzero
countable successor ordinal](hyp:hη), [there is a nonzero separable unital approximately
finite-dimensional type I algebra with finite-dimensional irreducible representations and
countable compact Hausdorff spectrum whose Pedersen rank is that ordinal](goal). -/
lemma successor_pedersen_rank_realization
    (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)
    (htrace : ArchboldSomersetTraceEstimate.{0, 1})
    (hscattered : HidaKoszmiderScatteredCriterion β hβ)
    (η : Ordinal.{1}) (hη : η ∈ nonzeroCountableSuccessors) :
    ∃ B : BundledUnitalCStar, GoodUnitalRealization B ∧ pedersenRank B.1 = η := by
  obtain ⟨α, hα, d, hd, rfl⟩ := countable_successor_omega_decomposition η hη
  obtain ⟨hg, _⟩ := successor_realization β hβ htrace hscattered α hα
  exact ⟨matrixUnitalAlgebra (realizationAlgebra β hβ α) d,
    matrixUnital_goodRealization _ hg d hd,
    amplified_recursive_pedersen_rank β hβ htrace hscattered α hα d hd⟩

-- @node: countable_pedersen_rank_realization
/-- Assume [the chosen ordinal sequences are nondecreasing, lie below their stages,
and have successor heights cofinal in each positive countable stage](hyp:hβ),
[the Archbold–Somerset trace estimate holds](hyp:htrace), and [the Hida–Koszmider
scatteredness criterion holds for the recursive family](hyp:hscattered). For an ordinal
that is [positive](hyp:hpos) and [countable](hyp:hcount), [there is a nonzero separable
approximately finite-dimensional type I C*-algebra with finite-dimensional irreducible
representations and countable Hausdorff spectrum whose Pedersen rank is that ordinal](goal). -/
lemma countable_pedersen_rank_realization
    (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)
    (htrace : ArchboldSomersetTraceEstimate.{0, 1})
    (hscattered : HidaKoszmiderScatteredCriterion β hβ)
    (η : Ordinal.{1}) (hpos : 0 < η) (hcount : η < omegaOne) :
    ∃ B : BundledCStar.{0}, GoodRealization B.1 ∧ pedersenRank B.1 = η := by
  have hcof := hβ η hpos hcount
  have hsuccessor (n : ℕ) : β η n + 1 ∈ nonzeroCountableSuccessors := by
    refine ⟨lt_of_le_of_lt (show (0 : Ordinal.{1}) ≤ β η n from zero_le)
      (lt_add_one _), ?_, β η n, rfl⟩
    exact lt_of_le_of_lt (Order.add_one_le_of_lt (hcof.2.1 n)) hcount
  have hex (n : ℕ) := successor_pedersen_rank_realization β hβ htrace hscattered
    (β η n + 1) (hsuccessor n)
  choose D hD hrank using hex
  refine ⟨⟨c0Sum (fun n ↦ (D n).1), inferInstance⟩,
    c0Sum_goodRealization D (fun n ↦ (hD n).1), ?_⟩
  rw [c0Nonunital_pedersenRank]
  calc
    (⨆ n, pedersenRank (D n).1) = ⨆ n, β η n + 1 := by
      congr 1
      funext n
      exact hrank n
    _ = η := hcof.2.2

end Papers.LiminaryCharacterization20261113
