module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.AddCosetSwap
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiIrrationalGraphExample
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRangeHomeomorph
public import Mathlib.Data.ZMod.Basic

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.SoleckiCosetSwapExample

open Function Set Topology TopologicalSpace AddCosetSwap
open scoped Pointwise

scoped instance twoTopology : TopologicalSpace (ZMod 2) := ⊥
scoped instance twoDiscrete : DiscreteTopology (ZMod 2) := discreteTopology_bot _
scoped instance twoTopologicalAddGroup : IsTopologicalAddGroup (ZMod 2) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology
scoped instance twoPolish : PolishSpace (ZMod 2) := by
  let : Countable (Multiplicative (ZMod 2)) := inferInstanceAs (Countable (ZMod 2))
  exact SoleckiIrrationalGraphExample.countableDiscrete_polish (Multiplicative (ZMod 2))

abbrev G := ℝ × ZMod 2
abbrev RationalGroup := Multiplicative ℚ

theorem locallyCompact_G : LocallyCompactSpace G := inferInstance
theorem polish_G : PolishSpace G := inferInstance
scoped instance polishMultiplicative_G : PolishSpace (Multiplicative G) := polish_G

/-- The literal inclusion `r ↦ (r, 0)` with the rational coordinate understood as real. -/
def rationalAxisHom : RationalGroup →* Multiplicative G :=
  (show ℚ →+ G from
    { toFun := fun r ↦ (r, 0)
      map_zero' := by simp
      map_add' := fun x y ↦ by ext <;> simp }).toMultiplicative

theorem injective_rationalAxisHom : Injective rationalAxisHom := fun _ _ h ↦
  Rat.cast_injective (congrArg (fun x : Multiplicative G ↦ x.toAdd.1) h)

/-- The rational axis with its intrinsic countable discrete Polish group topology. -/
noncomputable def rationalPolish : PolishSubgroup (Multiplicative G) := by
  let : TopologicalSpace RationalGroup := ⊥
  let : DiscreteTopology RationalGroup := discreteTopology_bot _
  let : Countable RationalGroup := inferInstanceAs (Countable ℚ)
  let : IsTopologicalGroup RationalGroup :=
    SoleckiIrrationalGraphExample.discrete_topologicalGroup RationalGroup
  let : PolishSpace RationalGroup := SoleckiIrrationalGraphExample.countableDiscrete_polish RationalGroup
  exact PolishSubgroup.ofContinuousInjectiveHom rationalAxisHom continuous_of_discreteTopology
    injective_rationalAxisHom

theorem rationalPolish_discrete : @DiscreteTopology rationalPolish.subgroup rationalPolish.topology := by
  let : TopologicalSpace RationalGroup := ⊥
  let : DiscreteTopology RationalGroup := discreteTopology_bot _
  let : Countable RationalGroup := inferInstanceAs (Countable ℚ)
  let : IsTopologicalGroup RationalGroup :=
    SoleckiIrrationalGraphExample.discrete_topologicalGroup RationalGroup
  let : PolishSpace RationalGroup := SoleckiIrrationalGraphExample.countableDiscrete_polish RationalGroup
  let : TopologicalSpace rationalPolish.subgroup := rationalPolish.topology
  let e : RationalGroup ≃ₜ rationalPolish.subgroup :=
    PolishSubgroup.rangeHomeomorph rationalAxisHom continuous_of_discreteTopology injective_rationalAxisHom
  exact e.discreteTopology

noncomputable abbrev N : AddSubgroup G := rationalPolish.subgroup.toAddSubgroup

theorem mem_N (x : G) : x ∈ N ↔ (∃ q : ℚ, (q : ℝ) = x.1) ∧ x.2 = 0 := by
  change (∃ q : ℚ, ((q : ℝ), 0) = x) ↔ _
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q, rfl⟩, rfl⟩
  · rintro ⟨⟨q, hq⟩, h2⟩
    exact ⟨q, Prod.ext hq h2.symm⟩

def axis : Set G := {x | x.2 = 0}

def zeroStage : Set G :=
  {x | Multiplicative.ofAdd x ∈
    (soleckiStage rationalPolish SoleckiIrrationalGraphExample.zeroIndex).subgroup}

theorem zeroStage_eq_axis : zeroStage = axis := by
  have hN : (N : Set G) = Set.range ((↑) : ℚ → ℝ) ×ˢ ({0} : Set (ZMod 2)) := by
    ext x
    exact mem_N x
  change {x : G | Multiplicative.ofAdd x ∈ (soleckiStage rationalPolish _).subgroup} = axis
  rw [soleckiStage_zero_subgroup]
  change closure (N : Set G) = axis
  rw [hN, closure_prod_eq, Rat.denseRange_cast.closure_eq, isClosed_singleton.closure_eq]
  ext x
  simp [axis]

noncomputable def a : G := (Real.sqrt 2, 0)
def b : G := (0, 1)
def C : Set G := {x | x - a ∈ N}
def D : Set G := {x | x - b ∈ N}
noncomputable def f : G → G := swap N a b

theorem a_not_mem_N : a ∉ N := fun ha ↦ irrational_sqrt_two ((mem_N a).mp ha).1
theorem b_not_mem_N : b ∉ N := fun hb ↦ one_ne_zero ((mem_N b).mp hb).2
theorem b_sub_a_not_mem_N : b - a ∉ N := fun h ↦ by
  have h2 := ((mem_N (b - a)).mp h).2
  change (1 : ZMod 2) - 0 = 0 at h2
  rw [sub_zero] at h2
  exact one_ne_zero h2

theorem C_subset_axis : C ⊆ axis := fun x hx ↦ by
  have h2 := ((mem_N (x - a)).mp hx).2
  change x.2 = 0
  simpa [a] using h2

theorem mem_D_second_eq_one (x : G) (hx : x ∈ D) : x.2 = 1 := by
  have h2 := ((mem_N (x - b)).mp hx).2
  simpa [b, sub_eq_zero] using h2

theorem D_disjoint_axis : Disjoint D axis := Set.disjoint_left.mpr fun x hD hS ↦
  one_ne_zero ((mem_D_second_eq_one x hD).symm.trans hS)

theorem C_disjoint_D : Disjoint C D := Set.disjoint_left.mpr fun _ hx hy ↦
  Set.disjoint_left.mp D_disjoint_axis hy (C_subset_axis hx)

theorem C_ne_N : C ≠ (N : Set G) := by
  intro h
  have ha : a ∈ C := by
    change a - a ∈ N
    rw [sub_self]
    exact N.zero_mem
  apply a_not_mem_N
  change a ∈ (N : Set G)
  exact h ▸ ha

theorem D_ne_N : D ≠ (N : Set G) := by
  intro h
  have hb : b ∈ D := by
    change b - b ∈ N
    rw [sub_self]
    exact N.zero_mem
  apply b_not_mem_N
  change b ∈ (N : Set G)
  exact h ▸ hb

theorem C_borel : @MeasurableSet G (borel G) C := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact (show MeasurableSet (N : Set G) from rationalPolish.borel_carrier).preimage
    ((continuous_id.sub continuous_const).measurable)

theorem D_borel : @MeasurableSet G (borel G) D := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact (show MeasurableSet (N : Set G) from rationalPolish.borel_carrier).preimage
    ((continuous_id.sub continuous_const).measurable)

theorem measurable_f : @Measurable G G (borel G) (borel G) f := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact measurable_swap N a b rationalPolish.borel_carrier

theorem f_involutive : Involutive f := swap_involutive b_sub_a_not_mem_N
theorem f_fixes (x : G) (hx : x ∈ N) : f x = x := swap_fixes a_not_mem_N b_not_mem_N hx

theorem f_on_C (x : G) (hx : x ∈ C) : f x = x + b - a := by
  rw [f, swap_left hx]
  abel

theorem f_on_D (x : G) (hx : x ∈ D) : f x = x + a - b := by
  rw [f, swap_right b_sub_a_not_mem_N hx]
  abel

theorem f_outside_C_D (x : G) (hC : x ∉ C) (hD : x ∉ D) : f x = x :=
  swap_of_outside hC hD

theorem f_coset_iff (x y : G) : f y - f x ∈ N ↔ y - x ∈ N :=
  swap_coset_iff b_sub_a_not_mem_N x y

/-- The induced map is an actual bijection of the quotient coset space. -/
noncomputable def cosetMap : G ⧸ N → G ⧸ N :=
  Quotient.lift (QuotientAddGroup.mk ∘ f) fun x y hxy ↦ QuotientAddGroup.eq.mpr (by
    have h := (QuotientAddGroup.leftRel_apply).mp hxy
    simpa [sub_eq_add_neg, add_comm] using (f_coset_iff x y).mpr (by simpa [sub_eq_add_neg, add_comm] using h))

@[simp] theorem cosetMap_apply (x : G) : cosetMap (QuotientAddGroup.mk x) = QuotientAddGroup.mk (f x) := rfl

theorem cosetMap_involutive : Involutive cosetMap := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [cosetMap_apply, cosetMap_apply, f_involutive]

noncomputable def cosetBijection : G ⧸ N ≃ G ⧸ N :=
  Function.Involutive.toPerm cosetMap cosetMap_involutive

theorem image_axis : f '' axis = (axis \ C) ∪ D := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hC : x ∈ C
    · apply Or.inr
      change swap N a b x - b ∈ N
      rw [swap_left hC, add_sub_cancel_right]
      exact hC
    · have hD : x ∉ D := fun h ↦ Set.disjoint_left.mp D_disjoint_axis h hx
      rw [show f x = x from swap_of_outside hC hD]
      exact Or.inl ⟨hx, hC⟩
  · intro y hy
    rcases hy with hS | hD
    · have hD : y ∉ D := fun h ↦ Set.disjoint_left.mp D_disjoint_axis h hS.1
      exact ⟨y, hS.1, swap_of_outside hS.2 hD⟩
    · refine ⟨f y, C_subset_axis ?_, f_involutive y⟩
      change swap N a b y - a ∈ N
      rw [swap_right b_sub_a_not_mem_N hD, add_sub_cancel_right]
      exact hD

theorem image_zeroStage : f '' zeroStage = (zeroStage \ C) ∪ D := by rw [zeroStage_eq_axis, image_axis]

theorem b_mem_image_axis : b ∈ f '' axis := by
  rw [image_axis]
  exact Or.inr (by change b - b ∈ N; rw [sub_self]; exact N.zero_mem)

theorem image_zeroStage_ne : f '' zeroStage ≠ zeroStage := by
  rw [zeroStage_eq_axis]
  exact fun h ↦ one_ne_zero (show b ∈ axis from h ▸ b_mem_image_axis)

theorem image_axis_saturated : (f '' axis) + (N : Set G) = f '' axis := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, n, hn, rfl⟩
    have hn2 := ((mem_N n).mp hn).2
    refine ⟨x + n, ?_, swap_add_subgroup N a b x hn⟩
    change x.2 + n.2 = 0
    rw [show x.2 = 0 from hx, hn2, add_zero]
  · intro y hy
    exact ⟨y, hy, 0, N.zero_mem, add_zero y⟩

theorem saturated_image_zeroStage_ne : (f '' zeroStage) + (N : Set G) ≠ zeroStage := by
  simpa only [zeroStage_eq_axis, image_axis_saturated] using image_zeroStage_ne

theorem quotient_image_zeroStage_ne :
    cosetBijection '' (QuotientAddGroup.mk '' zeroStage) ≠ QuotientAddGroup.mk '' zeroStage := by
  rw [zeroStage_eq_axis]
  have hb : QuotientAddGroup.mk (s := N) b ∈ cosetBijection '' (QuotientAddGroup.mk '' axis) := by
    obtain ⟨x, hx, he⟩ := b_mem_image_axis
    exact ⟨QuotientAddGroup.mk x, ⟨x, hx, rfl⟩, congrArg QuotientAddGroup.mk he⟩
  intro hEq
  obtain ⟨x, hx, he⟩ := hEq ▸ hb
  have hN := (mem_N (-x + b)).mp (QuotientAddGroup.eq.mp he)
  have h10 : (1 : ZMod 2) = 0 := by simpa [b, show x.2 = 0 from hx] using hN.2
  exact one_ne_zero h10

theorem f_sub_N (x : G) (n : N) : f (x - n.val) = f x - n.val := by
  simpa only [f, sub_eq_add_neg] using swap_add_subgroup N a b x (N.neg_mem n.property)

theorem action_cocycle_value (x : G) (n : N) : f x - f (x - n.val) = n.val := by
  rw [f_sub_N, sub_sub_cancel]

/-- The action is `n • x = x - n`. The literal difference defining its cocycle
lands in the rational subgroup, and is the projection onto its first argument. -/
noncomputable def actionCocycle (p : N × G) : N :=
  ⟨f p.2 - f (p.2 - p.1.val), by rw [action_cocycle_value]; exact p.1.property⟩

theorem actionCocycle_eq_fst : actionCocycle = Prod.fst :=
  funext fun p ↦ Subtype.ext (action_cocycle_value p.2 p.1)

theorem continuous_actionCocycle :
    let : TopologicalSpace N := rationalPolish.topology
    Continuous actionCocycle := by
  let : TopologicalSpace N := rationalPolish.topology
  rw [actionCocycle_eq_fst]
  exact continuous_fst

/-- The concrete example, on the actual locally compact Polish group and with
the original subgroup's intrinsic topology on the action cocycle. -/
theorem coset_swap_counterexample :
    LocallyCompactSpace G ∧ PolishSpace G ∧ @DiscreteTopology rationalPolish.subgroup rationalPolish.topology ∧
    @Measurable G G (borel G) (borel G) f ∧ Involutive f ∧ (∀ x ∈ N, f x = x) ∧
    (∀ x, cosetBijection (QuotientAddGroup.mk x) = QuotientAddGroup.mk (f x)) ∧
    f '' zeroStage = (zeroStage \ C) ∪ D ∧ f '' zeroStage ≠ zeroStage ∧
    (f '' zeroStage) + (N : Set G) ≠ zeroStage ∧
    cosetBijection '' (QuotientAddGroup.mk '' zeroStage) ≠ QuotientAddGroup.mk '' zeroStage ∧
    (let : TopologicalSpace N := rationalPolish.topology; Continuous actionCocycle) :=
  ⟨locallyCompact_G, polish_G, rationalPolish_discrete, measurable_f, f_involutive, f_fixes,
    cosetMap_apply, image_zeroStage, image_zeroStage_ne, saturated_image_zeroStage_ne,
    quotient_image_zeroStage_ne, continuous_actionCocycle⟩

end Papers.ComplexityPolishSubgroups20261115.SoleckiCosetSwapExample
