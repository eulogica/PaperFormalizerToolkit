module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BorelSubgroupMultiplicative
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRelativeStabilization
public import Papers.ComplexityPolishSubgroups20261115.TTheoremCharacterizeSolecki
public import Mathlib.GroupTheory.Coset.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set BorelHierarchy CosetComplexity
open scoped Ordinal Pointwise

namespace CosetLift

variable {G H : Type*} [Group G] [Group H]

/-- Compatibility of a lift with the two left-coset spaces. -/
def Compatible (N : Subgroup G) (M : Subgroup H) (f : G → H) : Prop :=
  (∀ x ∈ N, f x ∈ M) ∧
  ∀ x y : G, (QuotientGroup.mk (s := M) (f (x * y))) = QuotientGroup.mk (f x * f y)

variable {N : Subgroup G} {M : Subgroup H} {f : G → H}

theorem Compatible.difference_mem {L : Subgroup H} (hf : Compatible N M f)
    (hML : M ≤ L) (x y : G) : f (x⁻¹ * y) ∈ L ↔ (f x)⁻¹ * f y ∈ L := by
  have hq := (hf.2 x (x⁻¹ * y)).symm
  rw [mul_inv_cancel_left] at hq
  have h := hML (QuotientGroup.eq.mp hq)
  rw [mul_inv_rev, mul_assoc] at h
  constructor
  · intro hx
    simpa only [mul_inv_cancel_left] using L.mul_mem hx h
  · intro hy
    simpa only [mul_inv_cancel_right, inv_inv] using L.inv_mem (L.mul_mem h (L.inv_mem hy))

/-- The well-defined map of left cosets induced by a compatible lift. -/
def Compatible.quotientMap (hf : Compatible N M f) : G ⧸ N → H ⧸ M :=
  Quotient.lift (QuotientGroup.mk ∘ f) fun x y hxy ↦ QuotientGroup.eq.mpr
    ((hf.difference_mem le_rfl x y).mp (hf.1 _ ((QuotientGroup.leftRel_apply).mp hxy)))

@[simp]
theorem Compatible.quotientMap_mk (hf : Compatible N M f) (x : G) :
    hf.quotientMap (QuotientGroup.mk x) = QuotientGroup.mk (f x) := rfl

theorem Compatible.quotientMap_pointed (hf : Compatible N M f) :
    hf.quotientMap (QuotientGroup.mk 1) = QuotientGroup.mk 1 := by
  exact (QuotientGroup.eq.mpr (by simpa only [inv_one, one_mul] using hf.1 1 N.one_mem)).symm

theorem Compatible.quotientMap_injective_iff (hf : Compatible N M f) :
    Function.Injective hf.quotientMap ↔ f ⁻¹' (M : Set H) = (N : Set G) := by
  constructor
  · intro hInj
    ext x
    constructor
    · intro hx
      change f x ∈ M at hx
      have hFx : QuotientGroup.mk (s := M) (f x) = QuotientGroup.mk 1 :=
        (QuotientGroup.eq.mpr (by simpa only [inv_one, one_mul] using hx)).symm
      have h := hInj ((hf.quotientMap_mk x).trans (hFx.trans hf.quotientMap_pointed.symm))
      change x ∈ N
      simpa only [inv_one, one_mul] using QuotientGroup.eq.mp h.symm
    · exact fun hx ↦ hf.1 _ hx
  · intro hKernel a b hab
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    apply QuotientGroup.eq.mpr
    change x⁻¹ * y ∈ (N : Set G)
    rw [← hKernel]
    exact (hf.difference_mem le_rfl x y).mpr (QuotientGroup.eq.mp hab)

private def Compatible.preimageSubgroup (hf : Compatible N M f) {L : Subgroup H}
    (hML : M ≤ L) : Subgroup G where
  carrier := f ⁻¹' (L : Set H)
  one_mem' := hML (hf.1 _ N.one_mem)
  mul_mem' := by
    intro x y hx hy
    have h := hML (QuotientGroup.eq.mp (hf.2 x y).symm)
    change f (x * y) ∈ L
    simpa only [mul_inv_cancel_left] using L.mul_mem (L.mul_mem hx hy) h
  inv_mem' := by
    intro x hx
    change f x⁻¹ ∈ L
    simpa only [mul_one] using
      (hf.difference_mem hML x 1).mpr (L.mul_mem (L.inv_mem hx) (hML (hf.1 _ N.one_mem)))

section Stages

variable [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [tH : TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H]

/-- The actual cosets represented by elements of a canonical stage. -/
def stageCosets (N : PolishSubgroup G) (a : CountableOrdinal) : Set (G ⧸ N.subgroup) :=
  QuotientGroup.mk '' ((soleckiStage N a).subgroup : Set G)

theorem Compatible.mapsTo_stage {N : PolishSubgroup G} {M : PolishSubgroup H}
    (hf : Compatible N.subgroup M.subgroup f)
    (hBorel : @Measurable G H (@borel G tG) (@borel H tH) f) (a : CountableOrdinal) :
    MapsTo f ((soleckiStage N a).subgroup : Set G) ((soleckiStage M a).subgroup : Set H) := by
  let T := soleckiStage M a
  have hMT : M.subgroup ≤ T.subgroup := (theorem_characterize_solecki M a).2.1.1
  let K := hf.preimageSubgroup hMT
  let b := (CountableOrdinal.one.add a).succ
  have hb : b.val = 1 + a.val + 1 := rfl
  have hb1 : 1 ≤ b.val := by rw [hb]; exact le_self_add.trans le_self_add
  have hClass : IsPi (H × H) b.val (relation T.subgroup) := by
    rw [hb]
    exact (isPi_relation_iff T.subgroup _).mpr (theorem_characterize_solecki M a).2.1.2
  have hK : IsPi G (1 + a.val + 1) (K : Set G) := by
    rw [← hb]
    exact isPi_of_measurable_coset_reduction K b hb1 _ hClass f hBorel (hf.difference_mem hMT)
  have hSub : N.subgroup ≤ K := fun x hx ↦ hMT (hf.1 x hx)
  exact (theorem_characterize_solecki N a).2.2 ⟨hSub, hK⟩

theorem Compatible.mapsTo_stageCosets {N : PolishSubgroup G} {M : PolishSubgroup H}
    (hf : Compatible N.subgroup M.subgroup f)
    (hBorel : @Measurable G H (@borel G tG) (@borel H tH) f) (a : CountableOrdinal) :
    MapsTo hf.quotientMap (stageCosets N a) (stageCosets M a) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨f x, hf.mapsTo_stage hBorel a hx, rfl⟩

theorem Compatible.rank_le {N : PolishSubgroup G} {M : PolishSubgroup H}
    (hf : Compatible N.subgroup M.subgroup f)
    (hBorel : @Measurable G H (@borel G tG) (@borel H tH) f)
    (hInj : Function.Injective hf.quotientMap) : soleckiRank N ≤ soleckiRank M := by
  obtain ⟨a, hRank, hStage⟩ := exists_soleckiRank_stage_eq M
  have hKernel := hf.quotientMap_injective_iff.mp hInj
  have hLe : (soleckiStage N a).subgroup ≤ N.subgroup := by
    intro x hx
    have hFx := hf.mapsTo_stage hBorel a hx
    rw [hStage] at hFx
    change x ∈ (N.subgroup : Set G)
    rw [← hKernel]
    exact hFx
  have hEq : soleckiStage N a = N := PolishSubgroup.eq_of_subgroup_eq _ _
    (le_antisymm hLe (soleckiStage_contains N a))
  exact (soleckiRank_le_of_stage_eq N a hEq).trans_eq hRank

theorem Compatible.stage_equalities {N : PolishSubgroup G} {M : PolishSubgroup H}
    (hf : Compatible N.subgroup M.subgroup f)
    (hBorel : @Measurable G H (@borel G tG) (@borel H tH) f) {g : H → G}
    (hg : Compatible M.subgroup N.subgroup g)
    (hgBorel : @Measurable H G (@borel H tH) (@borel G tG) g)
    (hLeft : Function.LeftInverse hg.quotientMap hf.quotientMap)
    (hRight : Function.RightInverse hg.quotientMap hf.quotientMap) (a : CountableOrdinal) :
    hf.quotientMap '' stageCosets N a = stageCosets M a ∧
      f ⁻¹' ((soleckiStage M a).subgroup : Set H) = ((soleckiStage N a).subgroup : Set G) ∧
      (f '' ((soleckiStage N a).subgroup : Set G)) * (M.subgroup : Set H) =
        ((soleckiStage M a).subgroup : Set H) ∧
      (Function.Surjective f → f '' ((soleckiStage N a).subgroup : Set G) =
        ((soleckiStage M a).subgroup : Set H)) := by
  have hfStage := hf.mapsTo_stage hBorel a
  have hgStage := hg.mapsTo_stage hgBorel a
  have hPre : f ⁻¹' ((soleckiStage M a).subgroup : Set H) = ((soleckiStage N a).subgroup : Set G) := by
    ext x
    refine ⟨?_, @hfStage x⟩
    intro hx
    have hCos : (QuotientGroup.mk (s := N.subgroup) (g (f x))) = QuotientGroup.mk x :=
      hLeft (QuotientGroup.mk x)
    have hN := soleckiStage_contains N a (QuotientGroup.eq.mp hCos)
    change x ∈ (soleckiStage N a).subgroup
    simpa only [mul_inv_cancel_left] using (soleckiStage N a).subgroup.mul_mem (hgStage hx) hN
  refine ⟨?_, hPre, ?_, ?_⟩
  · refine Subset.antisymm ((hf.mapsTo_stageCosets hBorel a).image_subset) ?_
    intro y hy
    exact ⟨hg.quotientMap y, hg.mapsTo_stageCosets hgBorel a hy, hRight y⟩
  · apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, m, hm, rfl⟩
      exact (soleckiStage M a).subgroup.mul_mem (hfStage hx) (soleckiStage_contains M a hm)
    · intro y hy
      have hCos : (QuotientGroup.mk (s := M.subgroup) (f (g y))) = QuotientGroup.mk y :=
        hRight (QuotientGroup.mk y)
      exact ⟨f (g y), ⟨g y, hgStage hy, rfl⟩, (f (g y))⁻¹ * y, QuotientGroup.eq.mp hCos,
        mul_inv_cancel_left _ _⟩
  · intro hSurj
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hfStage hx
    · intro y hy
      obtain ⟨x, rfl⟩ := hSurj y
      exact ⟨x, hPre ▸ hy, rfl⟩

end Stages
end CosetLift

open CosetLift

/-- Corollary 7.5 for actual left cosets, with no normality assumption. -/
-- @node: thm:cor-solecki-nonnormal
theorem cor_solecki_nonnormal {G H : Type*} [Group G] [Group H]
    [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [tH : TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H]
    (N : PolishSubgroup G) (M : PolishSubgroup H) (f : G → H)
    (hBorel : @Measurable G H (@borel G tG) (@borel H tH) f)
    (hf : Compatible N.subgroup M.subgroup f) :
    hf.quotientMap (QuotientGroup.mk 1) = QuotientGroup.mk 1 ∧
    (∀ a : CountableOrdinal, MapsTo f ((soleckiStage N a).subgroup : Set G)
      ((soleckiStage M a).subgroup : Set H) ∧ MapsTo hf.quotientMap (stageCosets N a) (stageCosets M a)) ∧
    (Function.Injective hf.quotientMap ↔ f ⁻¹' (M.subgroup : Set H) = (N.subgroup : Set G)) ∧
    (Function.Injective hf.quotientMap → soleckiRank N ≤ soleckiRank M ∧
      ∀ a : CountableOrdinal, Set.InjOn hf.quotientMap (stageCosets N a)) ∧
    ∀ (g : H → G) (_ : @Measurable H G (@borel H tH) (@borel G tG) g)
      (hg : Compatible M.subgroup N.subgroup g),
      Function.LeftInverse hg.quotientMap hf.quotientMap →
      Function.RightInverse hg.quotientMap hf.quotientMap → ∀ a : CountableOrdinal,
        hf.quotientMap '' stageCosets N a = stageCosets M a ∧
        f ⁻¹' ((soleckiStage M a).subgroup : Set H) = ((soleckiStage N a).subgroup : Set G) ∧
        (f '' ((soleckiStage N a).subgroup : Set G)) * (M.subgroup : Set H) =
          ((soleckiStage M a).subgroup : Set H) ∧
        (Function.Surjective f → f '' ((soleckiStage N a).subgroup : Set G) =
          ((soleckiStage M a).subgroup : Set H)) := by
  exact ⟨hf.quotientMap_pointed, fun a ↦ ⟨hf.mapsTo_stage hBorel a, hf.mapsTo_stageCosets hBorel a⟩,
    hf.quotientMap_injective_iff, fun h ↦ ⟨hf.rank_le hBorel h, fun _ ↦ h.injOn⟩,
    fun _ hgB hg hL hR a ↦ hf.stage_equalities hBorel hg hgB hL hR a⟩

end Papers.ComplexityPolishSubgroups20261115
