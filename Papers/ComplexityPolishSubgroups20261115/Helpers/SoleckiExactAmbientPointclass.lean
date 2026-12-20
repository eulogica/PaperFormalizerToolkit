module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiConsequences
public import Papers.ComplexityPolishSubgroups20261115.TCorollaryRelativize

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology BorelHierarchy Order
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The original source as an actual subgroup of the intrinsic stage. -/
noncomputable def soleckiSourceSlice (H : PolishSubgroup G) (a : CountableOrdinal) :
    Subgroup (soleckiStage H a).subgroup :=
  H.subgroup.comap (soleckiStage H a).subgroup.subtype

theorem soleckiSourceSlice_image (H : PolishSubgroup G) (a : CountableOrdinal) :
    (soleckiStage H a).subgroup.subtype '' (soleckiSourceSlice H a : Set (soleckiStage H a).subgroup) =
      (H.subgroup : Set G) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    let y : (soleckiStage H a).subgroup := ⟨x, soleckiStage_contains H a hx⟩
    exact ⟨y, hx, rfl⟩

/-- Exact relative class Pi₃ transfers to the exact ambient multiplicative
class at the shifted rank. Both positive and negative statements are local
consequences of the checked subgroup trace theorems. -/
theorem isPi_and_not_isSigma_ambient_of_relative_exactPiThree
    (H : PolishSubgroup G) (a : CountableOrdinal)
    (hPi : let S := soleckiStage H a
      @IsPi S.subgroup S.topology 3 (soleckiSourceSlice H a : Set S.subgroup))
    (hNot : let S := soleckiStage H a
      ¬ @IsSigma S.subgroup S.topology 3 (soleckiSourceSlice H a : Set S.subgroup)) :
    IsPi G (1 + a.val + 2) (H.subgroup : Set G) ∧
      ¬ IsSigma G (1 + a.val + 2) (H.subgroup : Set G) := by
  constructor
  · have hu := (unrelativize_subgroup H a (soleckiSourceSlice H a)).1 hPi
    rwa [soleckiSourceSlice_image H a] at hu
  · intro ha
    let b := CountableOrdinal.succ CountableOrdinal.one
    have hb : b.val = 2 := by simp [b, CountableOrdinal.one, one_add_one_eq_two]
    have h13 : (1 : Ordinal.{0}) + 2 = 3 := by norm_num
    have hA : IsSigma G (1 + a.val + b.val) (H.subgroup : Set G) := by rwa [hb]
    apply hNot
    have hr := (corollary_relativize H a b H.subgroup le_rfl H.borel_carrier).1 hA
    simpa only [hb, h13, soleckiSourceSlice, Subgroup.coe_comap] using hr

/-- If the original source has not reached its predecessor stage, its
ambient multiplicative class at that stage's rank is excluded. -/
theorem not_isPi_ambient_of_stage_ne (H : PolishSubgroup G) (a : CountableOrdinal)
    (hNe : soleckiStage H a ≠ H) :
    ¬ IsPi G (1 + a.val + 1) (H.subgroup : Set G) := by
  intro h
  apply hNe
  exact PolishSubgroup.eq_of_subgroup_eq _ _
    (le_antisymm (soleckiStage_le_of_isPi H a H.subgroup le_rfl h) (soleckiStage_contains H a))

/-- At a zero or limit predecessor, exact relative second additive
complexity gives the ambient additive bound, with its dual excluded by
strictness of the predecessor stage. -/
theorem isSigma_and_not_isPi_ambient_of_relative_sigmaTwo
    (H : PolishSubgroup G) (a : CountableOrdinal) (ha : a.val = 0 ∨ IsSuccLimit a.val)
    (hSi : let S := soleckiStage H a
      @IsSigma S.subgroup S.topology 2 (soleckiSourceSlice H a : Set S.subgroup))
    (hNe : soleckiStage H a ≠ H) :
    IsSigma G (1 + a.val + 1) (H.subgroup : Set G) ∧
      ¬ IsPi G (1 + a.val + 1) (H.subgroup : Set G) := by
  refine ⟨?_, not_isPi_ambient_of_stage_ne H a hNe⟩
  have hu := (unrelativize_subgroup H a (soleckiSourceSlice H a)).2.2 ha hSi
  rwa [soleckiSourceSlice_image H a] at hu

end Papers.ComplexityPolishSubgroups20261115
