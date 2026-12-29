module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchActionClassificationCosets
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchAdditiveCollapse
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiExactAmbientPointclass
public import Papers.ComplexityPolishSubgroups20261115.Literature.CountableStructurePublishedInputs

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order BorelHierarchy CosetComplexity CountableStructures
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- At a zero or limit cut, a relative additive collapse in the stage returns an ambient
additive bound for the same subgroup. -/
theorem isSigma_succ_of_relative_collapse_at_limit (H : PolishSubgroup G) (a : CountableOrdinal)
    (ha : a.val = 0 ∨ IsSuccLimit a.val)
    (hCollapse : let S := soleckiStage H a
      let R := ((PolishSubgroup.inclusion (soleckiStage_contains H a)).range : Set S.subgroup)
      @IsSigma S.subgroup S.topology 3 R → @IsSigma S.subgroup S.topology 2 R)
    (hLarge : IsSigma G (1 + a.val + 2) (H.subgroup : Set G)) :
    IsSigma G (1 + a.val + 1) (H.subgroup : Set G) := by
  let S := soleckiStage H a
  have hHS : H.subgroup ≤ S.subgroup := soleckiStage_contains H a
  let two := CountableOrdinal.one.succ
  have hTwo : two.val = 2 := one_add_one_eq_two
  have hThree := (corollary_relativize H a two H.subgroup le_rfl H.borel_carrier).1
    (by simpa only [hTwo] using hLarge)
  have hRange : ((PolishSubgroup.inclusion hHS).range : Set S.subgroup) =
      S.subgroup.subtype ⁻¹' (H.subgroup : Set G) := Set.ext (mem_inclusion_range_iff hHS)
  have hThree' : @IsSigma S.subgroup S.topology 3 ((PolishSubgroup.inclusion hHS).range : Set S.subgroup) := by
    rw [hRange]
    simpa only [hTwo, show (1 : Ordinal.{0}) + 2 = 3 by norm_num] using hThree
  have hSmall := hCollapse hThree'
  rw [hRange] at hSmall
  have hBound := (unrelativize_subgroup H a (soleckiSourceSlice H a)).2.2 ha hSmall
  rwa [soleckiSourceSlice_image H a] at hBound

/-- At a zero or limit cut, the relative additive collapse for coset relations classifiable by
countable structures returns an ambient additive bound for the same subgroup. -/
theorem isSigma_succ_of_classifiable_at_limit (H : PolishSubgroup G) (a : CountableOrdinal)
    (ha : a.val = 0 ∨ IsSuccLimit a.val)
    (hClass : @CountableStructuresClassifiability G (borel G)
      (fun x y ↦ (x, y) ∈ relation H.subgroup))
    (hLarge : IsSigma G (1 + a.val + 2) (H.subgroup : Set G)) :
    IsSigma G (1 + a.val + 1) (H.subgroup : Set G) :=
  isSigma_succ_of_relative_collapse_at_limit H a ha
    (fun h ↦ (relativeCountableStructureCollapse (soleckiStage_contains H a) hClass h).1) hLarge

/-- The Hjorth–Kechris–Louveau collapse for an intrinsically non-Archimedean
Polish subgroup at zero or a countable limit. The proof is direct and does not use countable
structures. -/
-- @node: prop:proposition-hkl2
lemma proposition_hkl2 (H : PolishSubgroup G)
    (hNA : @NonarchimedeanGroup H.subgroup _ H.topology) (a : CountableOrdinal)
    (ha : a.val = 0 ∨ IsSuccLimit a.val)
    (hLarge : IsSigma G (1 + a.val + 2) (H.subgroup : Set G)) :
    IsSigma G (1 + a.val + 1) (H.subgroup : Set G) :=
  isSigma_succ_of_relative_collapse_at_limit H a ha
    (relative_isSigma_two_of_nonarchimedean (soleckiStage_contains H a) hNA) hLarge

end Papers.ComplexityPolishSubgroups20261115
