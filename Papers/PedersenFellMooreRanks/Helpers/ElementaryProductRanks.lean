module
public import Papers.PedersenFellMooreRanks.Helpers.WithDihedralFactors
public import Papers.PedersenFellMooreRanks.Helpers.ClassificationProducts
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryGammaRanks
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryCompactRanks

/-! # Ranks of compact groups and of products with infinite dihedral factors
The Pedersen rank of a compact group is the supremum of the dimensions of its irreducible
unitary representations. Products of infinite dihedral groups with SU(2) or with a signed
cyclic group have Fell rank one, and their Pedersen ranks are computed.
-/

@[expose] public section
noncomputable section

namespace Papers.PedersenFellMooreRanks
open Ordinal

universe u

/-- [The Pedersen rank of a compact Hausdorff topological group is the supremum of the
dimensions of its irreducible unitary representations](goal), which are finite. -/
theorem compactGroup_pedersenRank_eq_iSup (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [CompactSpace G] :
    groupPedersenRank G =
      ⨆ q : UnitaryDual G, (groupNaturalWeight G q : Ordinal.{u + 1}) := by
  have : DiscreteTopology (UnitaryDual G) := compactDual_discrete G
  exact discrete_spaceRank_eq_iSup_weight (groupNaturalWeight G)

/-- [Every irreducible unitary representation of the trivial group has dimension
one](goal). -/
lemma trivialGroup_irreducible_finrank (π : GroupIrreducibleRepresentation Unit) :
    Module.finrank ℂ π.1.H = 1 := by
  obtain ⟨hne, hirr⟩ := π.2
  obtain ⟨v, hv⟩ := exists_ne (0 : π.1.H)
  have hW := hirr (ℂ ∙ v) (Submodule.closed_of_finiteDimensional _) (by
    intro g x hx
    have hg : g = 1 := rfl
    rw [hg, π.1.map_one]
    exact hx)
  have htop : (ℂ ∙ v) = ⊤ := hW.resolve_left (by simpa using hv)
  rw [← finrank_top ℂ π.1.H, ← htop]
  exact finrank_span_singleton hv

/-- [The Pedersen rank of the trivial group equals one](goal). -/
theorem trivialGroup_pedersenRank : groupPedersenRank Unit = 1 := by
  rw [compactGroup_pedersenRank_eq_iSup]
  have hw (q : UnitaryDual Unit) : groupNaturalWeight Unit q = 1 := by
    induction q using Quotient.inductionOn with
    | h π =>
      have : FiniteDimensional ℂ π.1.H :=
        Module.finite_of_finrank_pos (by rw [trivialGroup_irreducible_finrank π]; exact one_pos)
      exact (groupNaturalWeight_mk Unit π).trans (trivialGroup_irreducible_finrank π)
  have : Nonempty (UnitaryDual Unit) := unitaryDual_nonempty Unit
  simp only [hw, Nat.cast_one, ciSup_const]

/-- If [the full group algebra of the product of m infinite dihedral groups and SU(2) is
separable and of Type I](hyp:hA), [this product has Fell rank one and Pedersen rank
ω·(m + 1)](goal). -/
theorem dihedral_times_su2_ranks (m : ℕ)
    (hA : Assumptions.pin_26
      (GroupAlgebra (WithDihedralFactors Unit m × SpecialUnitaryTwo))) :
    groupFellRank (WithDihedralFactors Unit m × SpecialUnitaryTwo) hA = 1 ∧
    groupPedersenRank (WithDihedralFactors Unit m × SpecialUnitaryTwo) =
      omega0 * ((m + 1 : ℕ) : Ordinal.{1}) := by
  have hU : IsMooreGroup Unit := compactGroup_isMoore Unit
  have hGL : Assumptions.product_f_groups (WithDihedralFactors Unit m) SpecialUnitaryTwo :=
    ⟨⟨inferInstance, withDihedralFactors_moore Unit hU m⟩,
      ⟨inferInstance, compactGroup_isMoore _⟩⟩
  have hF := (withDihedralFactors_fellRank Unit hU (compactGroup_rankDomain Unit) m).trans
    (compactGroup_fellRank Unit (compactGroup_rankDomain Unit))
  have hP := withDihedralFactors_pedersenRank Unit hU 0 1 Nat.one_pos
    (by simpa using trivialGroup_pedersenRank) m
  refine ⟨((fellRank_product _ SpecialUnitaryTwo hGL).2 su2_fellRank).trans hF, ?_⟩
  simpa only [Nat.zero_add, Nat.add_zero] using
    groupPedersenRank_product_unbounded_tail (WithDihedralFactors Unit m) SpecialUnitaryTwo
      hGL (0 + m) 0 1 Nat.one_pos hP su2_unboundedNaturalRankProfile

/-- Suppose [k is positive](hyp:hk). If [the full group algebra of the product of m infinite
dihedral groups and the finite group Γ indexed by k is separable and of Type I](hyp:hA),
[this product has Fell rank one and Pedersen rank ω·m + k](goal). -/
theorem dihedral_times_gamma_ranks (m k : ℕ) (hk : 0 < k)
    (hA : Assumptions.pin_26
      (GroupAlgebra (WithDihedralFactors Unit m × gammaGroup k hk))) :
    groupFellRank (WithDihedralFactors Unit m × gammaGroup k hk) hA = 1 ∧
    groupPedersenRank (WithDihedralFactors Unit m × gammaGroup k hk) =
      omega0 * (m : Ordinal.{1}) + (k : Ordinal.{1}) := by
  have hU : IsMooreGroup Unit := compactGroup_isMoore Unit
  have hGL : Assumptions.product_f_groups (WithDihedralFactors Unit m) (gammaGroup k hk) :=
    ⟨⟨inferInstance, withDihedralFactors_moore Unit hU m⟩, ⟨inferInstance, finiteGroup_isMoore⟩⟩
  have hF := (withDihedralFactors_fellRank Unit hU (compactGroup_rankDomain Unit) m).trans
    (compactGroup_fellRank Unit (compactGroup_rankDomain Unit))
  have hP := withDihedralFactors_pedersenRank Unit hU 0 1 Nat.one_pos
    (by simpa using trivialGroup_pedersenRank) m
  refine ⟨((fellRank_product _ (gammaGroup k hk) hGL).2 (gamma_fellRank k hk)).trans hF, ?_⟩
  simpa only [Nat.zero_add, Nat.add_zero, Nat.one_mul] using
    groupPedersenRank_product_finite_tails (WithDihedralFactors Unit m) (gammaGroup k hk) hGL
      (0 + m) 0 1 k Nat.one_pos hk hP
      (by simpa only [Nat.cast_zero, mul_zero, zero_add] using gamma_pedersenRank k hk)

end Papers.PedersenFellMooreRanks
