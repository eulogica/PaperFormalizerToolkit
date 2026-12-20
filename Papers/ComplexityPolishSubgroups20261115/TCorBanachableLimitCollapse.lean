module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachableLemmas

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Order TopologicalSpace BorelHierarchy FractionalOrdinal CanonicalModels LimitDifference
open scoped Ordinal Uniformity

/-- Corollary 11.4. A positive limit multiplicative bound on a Banach subspace
already has a strictly smaller multiplicative bound. -/
-- @node: thm:cor-banachable-limit-collapse
theorem cor_banachable_limit_collapse {F : Type*} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [BanachTree.FrechetSpace F] [SeparableSpace F] {S : Set F}
    (hBanach : Nonempty (BanachRangePresentation F S)) (a : CountableOrdinal)
    (ha : IsSuccLimit a.val) (hPi : IsPi F a.val S) :
    ∃ b : CountableOrdinal, b.val < a.val ∧ IsPi F b.val S := by
  obtain ⟨P⟩ := hBanach
  let : NormedAddCommGroup P.Carrier := P.instNormedAddCommGroup
  let : NormedSpace ℝ P.Carrier := P.instNormedSpace
  let : CompleteSpace P.Carrier := P.instCompleteSpace
  let : SeparableSpace P.Carrier := P.instSeparableSpace
  let : (𝓤 F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PolishSpace F := inferInstance
  let : PolishSpace (Multiplicative F) := inferInstanceAs (PolishSpace F)
  let : IsTopologicalGroup (Multiplicative F) := inferInstance
  let H := operatorPolishRange P.embed P.injective
  have hRange : (H.subgroup : Set (Multiplicative F)) = S := P.range_eq
  have hFr : H.IsIntrinsicFrechet := PolishSubgroup.ofContinuousInjectiveLinearMap_isIntrinsicFrechet
    P.embed.toLinearMap P.embed.continuous P.injective
  have hAdd : (1 : Ordinal.{0}) + a.val = a.val :=
    Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit ha)
  have hNotSucc : ¬ ∃ b : Ordinal.{0}, a.val = b + 1 := by
    rintro ⟨b, hb⟩
    have hh := ha.succ_lt (hb ▸ lt_add_one b)
    rw [succ_eq_add_one, ← hb] at hh
    exact (lt_irrefl _) hh
  have hCum : Cumulative (Multiplicative F) (whole a) (H.subgroup : Set (Multiplicative F)) := by
    apply (cumulative_whole_of_not_successor (Multiplicative F) a hNotSucc _).mpr
    rw [hRange, hAdd]
    exact hPi
  have hStage : soleckiStage H a = H := PolishSubgroup.eq_of_subgroup_eq _ _
    (le_antisymm ((theorem_characterize_solecki H a).1.2 ⟨le_rfl, hCum⟩)
      (soleckiStage_contains H a))
  have hBanachStage : Nonempty (BanachRangePresentation F
      ((soleckiStage H a).subgroup : Set (Multiplicative F))) := by
    rw [hStage, hRange]
    exact ⟨P⟩
  have hRank := banachable_limit H hFr a ha hBanachStage
  obtain ⟨b, hb, hB⟩ := exists_soleckiRank_stage_eq H
  have hbLt : b.val < a.val := hb.symm ▸ hRank
  have hSucc : b.val + 1 < a.val := by
    simpa only [succ_eq_add_one] using ha.succ_lt hbLt
  have hLevel : 1 + b.val + 1 < a.val := by
    rw [add_assoc, ← hAdd]
    exact (add_lt_add_iff_left (1 : Ordinal.{0})).mpr hSucc
  have hBorel := (theorem_characterize_solecki H b).2.1.2
  rw [hB, hRange] at hBorel
  exact ⟨⟨1 + b.val + 1, hLevel.trans a.property⟩, hLevel, hBorel⟩

end Papers.ComplexityPolishSubgroups20261115
